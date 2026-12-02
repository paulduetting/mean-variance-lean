import MV.Representation
import MV.ComparativeStatics
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Attainment of the Model A objective

Two independent cutoffs `b,t` are both above the buyer's report with probability `min b t`.
This expresses the unconditional second moment as the integral of a continuous function
against the product of the cutoff law with itself. Weak compactness then gives an optimum.
-/

noncomputable section

open Set MeasureTheory

namespace MV

private def jointPayment (D : Demand) (t : Quantile × Quantile) : ℝ := D.value t.1 * D.value t.2

private theorem continuous_jointPayment (D : Demand) : Continuous (jointPayment D) :=
  (D.continuousOn.restrict.comp continuous_fst).mul (D.continuousOn.restrict.comp continuous_snd)

theorem mixture_unconditional_second (D : Demand) (ν : CutoffLaw) :
    ((mixture D ν).moments .unconditional).second =
      ∫ t : Quantile × Quantile, min t.1.1 t.2.1 * (D.value t.1 * D.value t.2) ∂(ν.prod ν : Measure _) := by
  let P : Measure (Quantile × Quantile) := (ν : Measure Quantile).prod ν
  let kernel (q : ℝ) (t : Quantile × Quantile) := if q < min t.1.1 t.2.1 then jointPayment D t else 0
  have hmin : Continuous (fun t : Quantile × Quantile => min t.1.1 t.2.1) :=
    (continuous_subtype_val.comp continuous_fst).min (continuous_subtype_val.comp continuous_snd)
  have hw : Integrable (jointPayment D) P :=
    (continuous_jointPayment D).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun z : ℝ × (Quantile × Quantile) => kernel z.1 z.2) (quantileMeasure.prod P) :=
    (hw.comp_snd quantileMeasure).indicator (measurableSet_lt measurable_fst (hmin.measurable.comp measurable_snd))
  have hfactor (q : ℝ) (t : Quantile × Quantile) : kernel q t =
      (posted D t.1).payment q * (posted D t.2).payment q := by
    by_cases hb : q < t.1.1 <;> by_cases ht : q < t.2.1 <;> simp [kernel, jointPayment, posted, hb, ht]
  calc
    _ = ∫ q, ∫ t, kernel q t ∂P ∂quantileMeasure := by
      apply integral_congr_ae (.of_forall _)
      intro q
      simp only [hfactor, P, mixture, PayRule.secondAt, pow_two]
      exact (integral_prod_mul (fun t : Quantile => (posted D t).payment q)
        (fun t : Quantile => (posted D t).payment q)).symm
    _ = ∫ t, ∫ q, kernel q t ∂quantileMeasure ∂P := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae (.of_forall _)
      intro t
      exact integral_on_sale (min t.1 t.2) (jointPayment D t)

theorem continuous_modelA_payoff (D : Demand) (lam : ℝ) :
    Continuous (fun ν : CutoffLaw => ((mixture D ν).moments .unconditional).payoff lam) := by
  let R : C(Quantile, ℝ) := ⟨fun t => D.revenue t, D.continuousOn_revenue.restrict⟩
  let cost : C(Quantile × Quantile, ℝ) := ⟨fun t => min t.1.1 t.2.1 * jointPayment D t,
    ((continuous_subtype_val.comp continuous_fst).min (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_jointPayment D)⟩
  have hmean : Continuous (fun ν : CutoffLaw => ((mixture D ν).moments .unconditional).mean) := by
    simp only [mixture_mean]
    exact ProbabilityMeasure.continuous_integral_continuousMap R
  have hS : Continuous (fun ν : CutoffLaw => ((mixture D ν).moments .unconditional).second) := by
    simp only [mixture_unconditional_second]
    exact (ProbabilityMeasure.continuous_integral_continuousMap cost).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  exact hmean.sub (continuous_const.mul (hS.sub (hmean.pow 2)))

/-- A Model A optimizer exists on the original feasible domain for each risk weight. -/
theorem modelA_optimizer_exists (D : Demand) (lam : ℝ) :
    ∃ m : Schedule, OptimalAt {n | Feasible D n} (fun n => n.moments .unconditional) lam m := by
  obtain ⟨ν, _, hmax⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set CutoffLaw).Nonempty from
    ⟨diracCutoff ⊥, mem_univ _⟩)
    (continuous_modelA_payoff D lam).continuousOn
  refine ⟨mixture D ν, mixture_feasible D ν, fun m (hm : Feasible D m) => ?_⟩
  have hh : ((mixture D hm.cutoffLaw).moments .unconditional).payoff lam ≤
      ((mixture D ν).moments .unconditional).payoff lam := hmax (mem_univ hm.cutoffLaw)
  simpa only [← hm.cutoffLaw_represents.moments .unconditional] using hh

end MV
