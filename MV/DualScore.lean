import MV.AuxiliaryVariation
import MV.PaymentIdentity

/-! # The two bounds in the Model B dual (Lemma 5)

The linear functional averages the cutoff scores. Its excess over the primal
objective is a nonnegative integral, including at zero allocation.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {m n : Schedule} {z : ℝ → ℝ}

/-- The cutoff score for a specified conditional-price function. -/
def cutoffScore (D : Demand) (s : ℝ) (r : ℝ → ℝ) (t : Quantile) : ℝ :=
  ∫ q in Iio t.1, 2*(s-r q)*D.value t+(r q)^2 ∂quantileMeasure

/-- A measurable price in a bounded box and its square are integrable. -/
theorem bounded_price_integrable {r : ℝ → ℝ} (hr : AEMeasurable r quantileMeasure) {V : ℝ}
    (hb : ∀ q : Quantile, r q ∈ Icc 0 V) :
    Integrable r quantileMeasure ∧ Integrable (fun q => (r q)^2) quantileMeasure := by
  have hq := ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc (s := Icc (0:ℝ) 1)
  refine ⟨(integrable_const V).mono' hr.aestronglyMeasurable (hq.mono fun q h => ?_),
    (integrable_const (V^2)).mono' (hr.pow_const 2).aestronglyMeasurable (hq.mono fun q h => ?_)⟩
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (hb ⟨q,h⟩).1] using (hb ⟨q,h⟩).2
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (r q))] using
      pow_le_pow_left₀ (hb ⟨q,h⟩).1 (hb ⟨q,h⟩).2 2

/-- The two primitive integrals A and B in the manuscript's score. -/
theorem cutoffScore_eq_primitives (D : Demand) (s : ℝ) {r : ℝ → ℝ}
    (hr : Integrable r quantileMeasure) (h₂ : Integrable (fun q => (r q)^2) quantileMeasure) (t : Quantile) :
    cutoffScore D s r t =
      (∫ q in Iio t.1, 2*(s-r q) ∂quantileMeasure)*D.value t +
        ∫ q in Iio t.1, (r q)^2 ∂quantileMeasure := by
  have ha : Integrable (fun q => 2*(s-r q)) quantileMeasure := ((integrable_const s).sub hr).const_mul _
  rw [cutoffScore, integral_add (ha.integrableOn.mul_const _) h₂.integrableOn, integral_mul_const]

theorem continuous_cutoff_primitive {g : ℝ → ℝ} (hg : Integrable g quantileMeasure) :
    Continuous fun t : Quantile => ∫ q in Iio t.1, g q ∂quantileMeasure := by
  haveI : NoAtoms quantileMeasure := inferInstanceAs (NoAtoms (volume.restrict (Icc (0 : ℝ) 1)))
  exact (hg.integrableOn (s := Iio (1:ℝ))).continuousOn_Iic_primitive_Iio.comp_continuous
    continuous_subtype_val (fun t : Quantile => t.property.2)

/-- The price box on buyer reports. Integrals also allow completed-measurable representatives. -/
structure DualPrice (D : Demand) (z : ℝ → ℝ) : Prop where
  measurable_ae : AEMeasurable z quantileMeasure
  bounds : ∀ q : Quantile, z q ∈ Icc 0 (D.value 0)

theorem Feasible.dualPrice (hm : Feasible D m) : DualPrice D m.conditionalPrice :=
  ⟨hm.aemeasurable_conditionalPrice, hm.conditionalPrice_mem⟩

theorem DualPrice.integrable (hz : DualPrice D z) :
    Integrable z quantileMeasure ∧ Integrable (fun q => (z q)^2) quantileMeasure :=
  bounded_price_integrable hz.measurable_ae hz.bounds

theorem DualPrice.continuous_score (hz : DualPrice D z) (s : ℝ) :
    Continuous (cutoffScore D s z) := by
  obtain ⟨hi, h₂⟩ := hz.integrable
  have ha : Integrable (fun q => 2*(s-z q)) quantileMeasure := ((integrable_const s).sub hi).const_mul _
  exact ((continuous_cutoff_primitive ha).mul D.continuousOn.restrict |>.add (continuous_cutoff_primitive h₂)).congr
    fun t => (cutoffScore_eq_primitives D s hi h₂ t).symm

theorem cutoffScore_congr_ae {u : ℝ → ℝ} (h : z =ᵐ[quantileMeasure] u) (D : Demand) (s : ℝ)
    (t : Quantile) : cutoffScore D s z t = cutoffScore D s u t := by
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [h] with q hq _
  simp only [hq]

/-- The largest cutoff score bounds the value of every feasible schedule. -/
def dualBound (D : Demand) (s : ℝ) (z : ℝ → ℝ) : ℝ := ⨆ t, cutoffScore D s z t

theorem DualPrice.maximum (hz : DualPrice D z) (s : ℝ) :
    IsGreatest (range (cutoffScore D s z)) (dualBound D s z) := by
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Quantile).Nonempty from ⟨⊥, mem_univ _⟩) (hz.continuous_score s).continuousOn
  have hall (u : Quantile) : cutoffScore D s z u ≤ cutoffScore D s z t := ht (mem_univ u)
  have he : dualBound D s z = cutoffScore D s z t := le_antisymm (ciSup_le hall)
    (le_ciSup ⟨_, forall_mem_range.mpr hall⟩ t)
  exact he ▸ ⟨mem_range_self t, forall_mem_range.mpr hall⟩

theorem DualPrice.score_le (hz : DualPrice D z) (s : ℝ) (t : Quantile) :
    cutoffScore D s z t ≤ dualBound D s z := (hz.maximum s).2 (mem_range_self t)

def dualIntegrand (m : Schedule) (s : ℝ) (z : ℝ → ℝ) (q : ℝ) : ℝ :=
  2*(s-z q)*m.payment q + (z q)^2*m.allocation q

def dualFunctional (m : Schedule) (s : ℝ) (z : ℝ → ℝ) : ℝ :=
  ∫ q, dualIntegrand m s z q ∂quantileMeasure

private theorem weighted_payment {g : ℝ → ℝ} (hg : Integrable g quantileMeasure) (hm : Feasible D m) :
    Integrable (fun q => g q*m.payment q) quantileMeasure := by
  apply (hg.bdd_mul hm.payment_integrable.aestronglyMeasurable (c := D.value 0) ?_).congr
    (.of_forall fun _ => mul_comm _ _)
  filter_upwards [ae_quantile_interior] with q hq
  let t : Quantile := ⟨q,hq.1.le,hq.2.le⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hm.payment_nonneg t)]
  exact (hm.payment_le t).trans ((mul_le_mul_of_nonneg_left (hm.allocation_mem t).2 (D.value_nonneg t)).trans
    (by simpa using D.strictAntiOn.antitoneOn (left_mem_Icc.mpr zero_le_one) t.property t.property.1))

private theorem dual_terms (hm : Feasible D m) (hz : DualPrice D z) (s : ℝ) :
    Integrable (fun q => 2*(s-z q)*m.payment q) quantileMeasure ∧
    Integrable (fun q => (z q)^2*m.allocation q) quantileMeasure := by
  obtain ⟨hi,h₂⟩ := hz.integrable
  exact ⟨weighted_payment (((integrable_const s).sub hi).const_mul 2) hm,
    (integrable_allocation_mul h₂ hm.allocation_integrable.aestronglyMeasurable hm.allocation_mem).congr
      (.of_forall fun _ => mul_comm _ _)⟩

theorem integrable_dualIntegrand (hm : Feasible D m) (hz : DualPrice D z) (s : ℝ) :
    Integrable (dualIntegrand m s z) quantileMeasure :=
  (dual_terms hm hz s).1.add (dual_terms hm hz s).2

theorem dualIntegrand_gap (hm : Feasible D m) (s : ℝ) (z : ℝ → ℝ) (q : Quantile) :
    dualIntegrand m s z q - auxiliaryAt s m q = m.allocation q*(z q-m.conditionalPrice q)^2 := by
  rw [dualIntegrand, auxiliaryAt, hm.secondAt_eq_allocation_mul_sq q, ← hm.conditionalPrice_mul_allocation q]
  ring

theorem dualFunctional_gap (hm : Feasible D m) (hz : DualPrice D z) (s : ℝ) :
    dualFunctional m s z - (m.moments .onAllocation).auxiliary s =
      ∫ q, m.allocation q*(z q-m.conditionalPrice q)^2 ∂quantileMeasure := by
  rw [dualFunctional, ← integral_auxiliaryAt hm, ← integral_sub (integrable_dualIntegrand hm hz s)
    (integrable_auxiliaryAt hm s)]
  exact integral_congr_ae ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono
    fun q hq => dualIntegrand_gap hm s z ⟨q,hq⟩)

theorem Feasible.auxiliary_le_dualFunctional (hm : Feasible D m) (hz : DualPrice D z) (s : ℝ) :
    (m.moments .onAllocation).auxiliary s ≤ dualFunctional m s z := by
  apply sub_nonneg.mp
  rw [dualFunctional_gap hm hz]
  exact integral_nonneg_of_ae (ae_quantile_interior.mono fun q hq =>
    mul_nonneg (hm.allocation_mem ⟨q,hq.1.le,hq.2.le⟩).1 (sq_nonneg _))

theorem dualFunctional_conditionalPrice (hm : Feasible D m) (s : ℝ) :
    dualFunctional m s m.conditionalPrice = (m.moments .onAllocation).auxiliary s :=
  sub_eq_zero.mp (by simpa using dualFunctional_gap hm hm.dualPrice s)

theorem dualFunctional_mixture (hz : DualPrice D z) (s : ℝ) (ν : CutoffLaw) :
    dualFunctional (mixture D ν) s z = ∫ t, cutoffScore D s z t ∂(ν : Measure Quantile) := by
  obtain ⟨hi,h₂⟩ := hz.integrable
  let g q := 2*(s-z q)
  have hg : Integrable g quantileMeasure := ((integrable_const s).sub hi).const_mul _
  have h₁ : Continuous (fun t : Quantile => (∫ q in Iio t.1, g q ∂quantileMeasure)*D.value t) :=
    (continuous_cutoff_primitive hg).mul D.continuousOn.restrict
  have hi₁ := h₁.integrable_of_hasCompactSupport (μ := (ν : Measure Quantile)) (HasCompactSupport.of_compactSpace _)
  have hi₂ := (continuous_cutoff_primitive h₂).integrable_of_hasCompactSupport (μ := (ν : Measure Quantile))
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨ha,hb⟩ := dual_terms (mixture_feasible D ν) hz s
  simp_rw [cutoffScore_eq_primitives D s hi h₂]
  rw [integral_add hi₁ hi₂, ← integral_weighted_payment D ν hg, ← integral_weighted_allocation D ν h₂]
  exact integral_add ha hb

theorem dualFunctional_posted (hz : DualPrice D z) (s : ℝ) (t : Quantile) :
    dualFunctional (posted D t) s z = cutoffScore D s z t := by
  rw [← mixture_dirac, dualFunctional_mixture hz]
  simp [diracCutoff, (hz.continuous_score s).measurable.stronglyMeasurable]

theorem continuous_dualFunctional_law (hz : DualPrice D z) (s : ℝ) :
    Continuous (fun ν : CutoffLaw => dualFunctional (mixture D ν) s z) := by
  simp_rw [dualFunctional_mixture hz]
  exact ProbabilityMeasure.continuous_integral_continuousMap (⟨_, hz.continuous_score s⟩ : C(Quantile,ℝ))

theorem dualFunctional_mix (hm : Feasible D m) (hn : Feasible D n) (hz : DualPrice D z) (s w : ℝ) :
    dualFunctional (m.mix n w) s z = (1-w)*dualFunctional m s z + w*dualFunctional n s z := by
  have he (q : ℝ) : dualIntegrand (m.mix n w) s z q =
      (1-w)*dualIntegrand m s z q + w*dualIntegrand n s z q := by unfold dualIntegrand Schedule.mix; ring
  simp only [dualFunctional, he, integral_add ((integrable_dualIntegrand hm hz s).const_mul _)
    ((integrable_dualIntegrand hn hz s).const_mul _), integral_const_mul]

theorem dualFunctional_mixture_le (hz : DualPrice D z) (s : ℝ) (ν : CutoffLaw) :
    dualFunctional (mixture D ν) s z ≤ dualBound D s z := by
  rw [dualFunctional_mixture hz]
  have hi := (hz.continuous_score s).integrable_of_hasCompactSupport (μ := (ν : Measure Quantile))
    (HasCompactSupport.of_compactSpace _)
  simpa using integral_mono hi (integrable_const (dualBound D s z)) (hz.score_le s)

/-- Weak duality applies to every admissible price, independently of how it was constructed. -/
theorem auxiliaryValue_le_dualBound (hz : DualPrice D z) (s : ℝ) : auxiliaryValue D s ≤ dualBound D s z := by
  obtain ⟨m, hm⟩ := auxiliary_optimizer_exists D s
  rw [hm.value_eq, hm.1.cutoffLaw_represents.moments]
  exact ((mixture_feasible D _).auxiliary_le_dualFunctional hz s).trans (dualFunctional_mixture_le hz s _)

end MV
