import MV.Posted
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Probability measures over cutoffs

This is the forward construction in equation (3). Pointwise feasibility is
proved before taking expectations. The two integrations below are over
different laws: the buyer is uniform, the seller's cutoff law is arbitrary.
-/

noncomputable section

open Set MeasureTheory

namespace MV

abbrev CutoffLaw := ProbabilityMeasure Quantile

def mixture (D : Demand) (ν : CutoffLaw) : Schedule where
  allocation q := ∫ t, (posted D t).allocation q ∂(ν : Measure Quantile)
  payment q := ∫ t, (posted D t).payment q ∂(ν : Measure Quantile)

def Schedule.tradeProbability (m : Schedule) : ℝ := ∫ q, m.allocation q ∂quantileMeasure

def diracCutoff (t : Quantile) : CutoffLaw := ⟨Measure.dirac t, inferInstance⟩

theorem mixture_dirac (D : Demand) (t : Quantile) : mixture D (diracCutoff t) = posted D t := by
  unfold mixture posted
  congr 1 <;> funext q <;> simp [diracCutoff]

private theorem integrable_slice (ν : CutoffLaw) {w : Quantile → ℝ} (hw : Continuous w)
    (q : ℝ) : Integrable (fun t : Quantile => if q < t.1 then w t else 0) (ν : Measure Quantile) := by
  have hi : Integrable w (ν : Measure Quantile) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hi.indicator (measurableSet_lt measurable_const measurable_subtype_coe)

/-- Mixtures of cutoff schedules are IC and interim IR for all reports. -/
theorem mixture_feasible (D : Demand) (ν : CutoffLaw) : Feasible D (mixture D ν) := by
  have hintX (q : ℝ) : Integrable (fun t => (posted D t).allocation q) (ν : Measure Quantile) :=
    integrable_slice ν continuous_const q
  have hintP (q : ℝ) : Integrable (fun t => (posted D t).payment q) (ν : Measure Quantile) :=
    integrable_slice ν D.continuousOn.restrict q
  have hintU (q r : Quantile) :
      Integrable (fun t => (posted D t).utility D q r) (ν : Measure Quantile) :=
    ((hintX r).const_mul (D.value q)).sub (hintP r)
  have hu (q r : Quantile) : (mixture D ν).utility D q r =
      ∫ t, (posted D t).utility D q r ∂(ν : Measure Quantile) := by
    simp only [Schedule.utility, mixture, integral_sub ((hintX r).const_mul _) (hintP r),
      integral_const_mul]
  constructor
  · intro q
    constructor
    · exact integral_nonneg fun t => ((posted_feasible D t).allocation_mem q).1
    · have h := integral_mono (hintX q) (integrable_const (μ := (ν : Measure Quantile)) (1 : ℝ))
          fun t => ((posted_feasible D t).allocation_mem q).2
      simpa [mixture] using h
  · intro q
    exact integral_nonneg fun t => (posted_feasible D t).payment_nonneg q
  · intro q r
    rw [hu, hu]
    exact integral_mono (hintU q r) (hintU q q) fun t => (posted_feasible D t).ic q r
  · intro q
    rw [hu]
    exact integral_nonneg fun t => (posted_feasible D t).ir q

private theorem integrable_sale_kernel (ν : CutoffLaw) {w : Quantile → ℝ} (hw : Continuous w) :
    Integrable (fun z : ℝ × Quantile => if z.1 < z.2.1 then w z.2 else 0)
      (quantileMeasure.prod (ν : Measure Quantile)) := by
  have hi : Integrable w (ν : Measure Quantile) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (hi.comp_snd quantileMeasure).indicator
    (measurableSet_lt measurable_fst (measurable_subtype_coe.comp measurable_snd))

theorem mixture_allocation_integrable (D : Demand) (ν : CutoffLaw) :
    Integrable (mixture D ν).allocation quantileMeasure :=
  (integrable_sale_kernel ν (w := fun _ => (1 : ℝ)) continuous_const).integral_prod_left

theorem mixture_payment_integrable (D : Demand) (ν : CutoffLaw) :
    Integrable (mixture D ν).payment quantileMeasure :=
  (integrable_sale_kernel ν D.continuousOn.restrict).integral_prod_left

private theorem integral_mixture_on_sale (ν : CutoffLaw) {w : Quantile → ℝ} (hw : Continuous w) :
    (∫ q, ∫ t : Quantile, (if q < t.1 then w t else 0) ∂(ν : Measure Quantile) ∂quantileMeasure) =
      ∫ t : Quantile, t.1 * w t ∂(ν : Measure Quantile) := by
  rw [integral_integral_swap (integrable_sale_kernel ν hw)]
  exact integral_congr_ae (.of_forall fun t => integral_on_sale t (w t))

theorem mixture_tradeProbability (D : Demand) (ν : CutoffLaw) :
    (mixture D ν).tradeProbability = ∫ t : Quantile, t.1 ∂(ν : Measure Quantile) := by
  simpa [Schedule.tradeProbability, mixture, posted] using
    (integral_mixture_on_sale ν (w := fun _ => (1 : ℝ)) continuous_const)

theorem mixture_mean (D : Demand) (ν : CutoffLaw) (rule : PayRule) :
    ((mixture D ν).moments rule).mean = ∫ t : Quantile, D.revenue t ∂(ν : Measure Quantile) :=
  integral_mixture_on_sale ν D.continuousOn.restrict

theorem Demand.continuousOn_revenue (D : Demand) : ContinuousOn D.revenue (Icc 0 1) :=
  continuousOn_id.mul D.continuousOn

/-- Myerson regularity in Section 2, expressed on the open interval of buyer quantiles. -/
def Demand.Regular (D : Demand) : Prop := AntitoneOn (deriv D.revenue) (Ioo (0 : ℝ) 1)

theorem Demand.concaveOn_revenue_of_regular (D : Demand) (h : D.Regular) :
    ConcaveOn ℝ (Icc 0 1) D.revenue := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) D.continuousOn_revenue
  · rw [interior_Icc]
    exact differentiableOn_id.mul (D.smoothOn.differentiableOn (by norm_num))
  · simpa only [interior_Icc] using h

/-- The revenue bound used in Lemma 2 for every cutoff law, including nonatomic laws. -/
theorem mixture_mean_le_revenue (D : Demand) (ν : CutoffLaw)
    (hR : ConcaveOn ℝ (Icc 0 1) D.revenue) (rule : PayRule) :
    ((mixture D ν).moments rule).mean ≤ D.revenue (mixture D ν).tradeProbability := by
  rw [mixture_mean, mixture_tradeProbability]
  apply hR.le_map_integral D.continuousOn_revenue isClosed_Icc (.of_forall Subtype.property)
  · exact continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact D.continuousOn_revenue.restrict.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- At a given trade probability, a mean below the revenue curve is attainable by a
posted price with weakly higher trade probability. This is the IVT step in Theorem 4. -/
theorem exists_posted_matching_mean (D : Demand) (a : Quantile) {μ : ℝ}
    (hμ : 0 ≤ μ) (hb : μ ≤ D.revenue a) :
    ∃ b : Quantile, a ≤ b ∧ D.revenue b = μ := by
  have hc := D.continuousOn_revenue.mono (Icc_subset_Icc_left a.property.1 : Icc a.1 1 ⊆ Icc 0 1)
  have h0 : D.revenue 1 = 0 := by simp [Demand.revenue, D.bottom]
  obtain ⟨b, hbt, hbμ⟩ := intermediate_value_Icc' a.property.2 hc
    (show μ ∈ Icc (D.revenue 1) (D.revenue a) from ⟨h0 ▸ hμ, hb⟩)
  exact ⟨⟨b, a.property.1.trans hbt.1, hbt.2⟩, hbt.1, hbμ⟩

/-- To use only tail concavity, move each cutoff to at least `r`, then apply Jensen.
The left-hand revenue condition holds at a monopoly cutoff, and trivially at zero. -/
theorem mixture_matching_cutoff (D : Demand) (ν : CutoffLaw) (r : Quantile)
    (hleft : ∀ t : Quantile, t ≤ r → D.revenue t ≤ D.revenue r)
    (htail : ConcaveOn ℝ (Icc r.1 1) D.revenue) :
    ∃ b : Quantile, (mixture D ν).tradeProbability ≤ b.1 ∧
      D.revenue b = ((mixture D ν).moments .onAllocation).mean := by
  let f (t : Quantile) := max r.1 t.1
  have hf : Continuous f := continuous_const.max continuous_subtype_val
  have hmem (t : Quantile) : f t ∈ Icc r.1 1 := ⟨le_max_left _ _, max_le r.property.2 t.property.2⟩
  have hsub : Icc r.1 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left r.property.1
  have hi : Integrable f (ν : Measure Quantile) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRi : Integrable (D.revenue ∘ f) (ν : Measure Quantile) :=
    (D.continuousOn_revenue.comp_continuous hf (fun t => hsub (hmem t))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono (t : Quantile) : D.revenue t ≤ D.revenue (f t) := by
    rcases le_total t.1 r.1 with h | h
    · simpa [f, max_eq_left h] using hleft t h
    · simp [f, max_eq_right h]
  let a := ∫ t, f t ∂(ν : Measure Quantile)
  have ha : a ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact integral_nonneg fun t => r.property.1.trans (hmem t).1
    · simpa [a] using integral_mono hi (integrable_const (μ := (ν : Measure Quantile)) (1 : ℝ))
        (fun t => (hmem t).2)
  have hA : (mixture D ν).tradeProbability ≤ a := by
    rw [mixture_tradeProbability]
    exact integral_mono (continuous_subtype_val.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hi fun t => le_max_right _ _
  have hμ : 0 ≤ ((mixture D ν).moments .onAllocation).mean := by
    rw [mixture_mean]
    exact integral_nonneg fun t => mul_nonneg t.property.1 (D.value_nonneg t)
  have hbound : ((mixture D ν).moments .onAllocation).mean ≤ D.revenue a := by
    rw [mixture_mean]
    refine (integral_mono (D.continuousOn_revenue.restrict.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hRi hmono).trans ?_
    exact htail.le_map_integral (D.continuousOn_revenue.mono hsub) isClosed_Icc
      (.of_forall hmem) hi hRi
  obtain ⟨b, hab, heq⟩ := exists_posted_matching_mean D ⟨a, ha⟩ hμ hbound
  exact ⟨b, hA.trans hab, heq⟩

end MV
