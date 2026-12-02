import MV.MomentBound
import MV.ExpectedUtility
import MV.ModelAExistence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic

/-! # Model B attainment on the full feasible domain

For any bounded measurable test price `z(q)`, the integral of `2zp - z²x`
depends continuously on the probability law over cutoffs. This gives a lower
support for the contingent second moment, exact at the schedule whose
conditional price is `z`. Compactness gives attainment for both the
mean–variance and the auxiliary objectives.
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace MV

private def weightedSaleIntegral (g : ℝ → ℝ) (v : Quantile → ℝ) (ν : CutoffLaw) : ℝ :=
  ∫ q, g q * (∫ t : Quantile, if q < t.1 then v t else 0 ∂(ν : Measure Quantile)) ∂quantileMeasure

private theorem weightedSaleIntegral_eq {g : ℝ → ℝ} (hg : Integrable g quantileMeasure)
    {v : Quantile → ℝ} (hv : Continuous v) (ν : CutoffLaw) :
    weightedSaleIntegral g v ν = ∫ t, (∫ q in Iio t.1, g q ∂quantileMeasure)*v t ∂(ν : Measure Quantile) := by
  let ker (q : ℝ) (t : Quantile) := if q < t.1 then g q * v t else 0
  have hj := hg.mul_prod (hv.integrable_of_hasCompactSupport (μ := (ν : Measure Quantile)) (HasCompactSupport.of_compactSpace _))
  have hi : Integrable (Function.uncurry ker) (quantileMeasure.prod (ν : Measure Quantile)) :=
    hj.indicator (measurableSet_lt measurable_fst (measurable_subtype_coe.comp measurable_snd))
  calc
    _ = ∫ q, ∫ t, ker q t ∂(ν : Measure Quantile) ∂quantileMeasure := by
      apply integral_congr_ae (.of_forall fun q => ?_)
      rw [← integral_const_mul]
      apply integral_congr_ae (.of_forall fun t => ?_)
      by_cases h : q < t.1 <;> simp [ker, h]
    _ = ∫ t, ∫ q, ker q t ∂quantileMeasure ∂(ν : Measure Quantile) := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae (.of_forall fun t => ?_)
      change (∫ q, (Iio t.1).indicator (fun q => g q * v t) q ∂quantileMeasure) = _
      rw [integral_indicator measurableSet_Iio, integral_mul_const]

/-- Integrate an arbitrary integrable weight against a mixture allocation by integrating its cutoff primitives. -/
theorem integral_weighted_allocation (D : Demand) (ν : CutoffLaw) {g : ℝ → ℝ} (hg : Integrable g quantileMeasure) :
    (∫ q, g q*(mixture D ν).allocation q ∂quantileMeasure) =
      ∫ t : Quantile, (∫ q in Iio t.1, g q ∂quantileMeasure) ∂(ν : Measure Quantile) := by
  simpa only [mul_one] using weightedSaleIntegral_eq hg (v := fun _ => 1) continuous_const ν

/-- Fubini's identity for the payment of a cutoff mixture against an integrable weight. -/
theorem integral_weighted_payment (D : Demand) (ν : CutoffLaw) {g : ℝ → ℝ} (hg : Integrable g quantileMeasure) :
    (∫ q, g q*(mixture D ν).payment q ∂quantileMeasure) =
      ∫ t : Quantile, (∫ q in Iio t.1, g q ∂quantileMeasure)*D.value t ∂(ν : Measure Quantile) :=
  weightedSaleIntegral_eq hg D.continuousOn.restrict ν

private theorem continuous_weightedSaleIntegral {g : ℝ → ℝ} (hg : Integrable g quantileMeasure)
    {v : Quantile → ℝ} (hv : Continuous v) : Continuous (weightedSaleIntegral g v) := by
  let cost (t : Quantile) := (∫ q in Iio t.1, g q ∂quantileMeasure) * v t
  haveI : NoAtoms quantileMeasure := inferInstanceAs (NoAtoms (volume.restrict (Icc (0 : ℝ) 1)))
  have hp := (hg.integrableOn (s := Iio (1 : ℝ))).continuousOn_Iic_primitive_Iio
  have hc : Continuous cost := (hp.comp_continuous continuous_subtype_val (fun t : Quantile => t.property.2)).mul hv
  exact (ProbabilityMeasure.continuous_integral_continuousMap (⟨cost,hc⟩ : C(Quantile,ℝ))).congr
    (fun ν => (weightedSaleIntegral_eq hg hv ν).symm)

/-- A continuous affine lower support at every cutoff law for the contingent second moment. -/
theorem exists_continuous_second_support (D : Demand) (ν : CutoffLaw) :
    ∃ f : CutoffLaw → ℝ, Continuous f ∧ f ν = ((mixture D ν).moments .onAllocation).second ∧
      ∀ ρ, f ρ ≤ ((mixture D ρ).moments .onAllocation).second := by
  let z := (mixture D ν).conditionalPrice
  let hm := mixture_feasible D ν
  let V := D.value 0
  have hz : AEMeasurable z quantileMeasure := hm.payment_integrable.aemeasurable.div hm.allocation_integrable.aemeasurable
  have hb : ∀ᵐ q ∂quantileMeasure, z q ∈ Icc 0 V :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq => hm.conditionalPrice_mem ⟨q,hq⟩
  have h2m : AEStronglyMeasurable (fun q => 2*z q) quantileMeasure := (aemeasurable_const.mul hz).aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun q => (z q)^2) quantileMeasure := (hz.pow_const 2).aestronglyMeasurable
  have h2b : ∀ᵐ q ∂quantileMeasure, ‖2*z q‖ ≤ 2*V := hb.mono fun q h => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) h.1)]
    exact mul_le_mul_of_nonneg_left h.2 (by norm_num)
  have hsb : ∀ᵐ q ∂quantileMeasure, ‖(z q)^2‖ ≤ V^2 := hb.mono fun q h => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h.1 h.2 2
  let f (ρ : CutoffLaw) := weightedSaleIntegral (fun q => 2*z q) (fun t => D.value t) ρ -
    weightedSaleIntegral (fun q => (z q)^2) (fun _ => 1) ρ
  have hf : Continuous f :=
    (continuous_weightedSaleIntegral ((integrable_const (2*V)).mono' h2m h2b) D.continuousOn.restrict).sub
      (continuous_weightedSaleIntegral ((integrable_const (V^2)).mono' hsm hsb) continuous_const)
  have gap (ρ : CutoffLaw) :
      ((mixture D ρ).moments .onAllocation).second - f ρ =
        ∫ q, (mixture D ρ).allocation q * ((mixture D ρ).conditionalPrice q-z q)^2 ∂quantileMeasure := by
    have hρ := mixture_feasible D ρ
    have h2 := hρ.payment_integrable.bdd_mul h2m h2b
    have hs := hρ.allocation_integrable.bdd_mul hsm hsb
    change (∫ q, PayRule.onAllocation.secondAt (mixture D ρ) q ∂quantileMeasure) -
      ((∫ q, 2*z q*(mixture D ρ).payment q ∂quantileMeasure) -
       ∫ q, (z q)^2*(mixture D ρ).allocation q ∂quantileMeasure) = _
    have hdiff : Integrable (fun q => 2*z q*(mixture D ρ).payment q - (z q)^2*(mixture D ρ).allocation q) quantileMeasure :=
      h2.sub hs
    rw [← integral_sub h2 hs, ← integral_sub (hρ.contingent_second_integrable hρ.allocation_integrable hρ.payment_integrable) hdiff]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
    exact hρ.secondAt_support_gap ⟨q,hq⟩ (z q)
  refine ⟨f, hf, ?_, fun ρ => sub_nonneg.mp ((gap ρ).ge.trans' ?_)⟩
  · have h := gap ν
    exact (sub_eq_zero.mp (h.trans (by simp [z]))).symm
  · apply integral_nonneg_of_ae
    exact (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
      mul_nonneg ((mixture_feasible D ρ).allocation_mem ⟨q,hq⟩).1 (sq_nonneg _)

theorem lowerSemicontinuous_contingent_second (D : Demand) :
    LowerSemicontinuous (fun ν : CutoffLaw => ((mixture D ν).moments .onAllocation).second) := by
  intro ν y hy
  obtain ⟨f, hf, he, hall⟩ := exists_continuous_second_support D ν
  change y < ((mixture D ν).moments .onAllocation).second at hy
  rw [← he] at hy
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hy)] with ρ hρ
  exact hρ.trans_le (hall ρ)

/-- Attainment for a continuous function of mean revenue minus a nonnegative weight on the second moment. -/
theorem contingent_optimizer_exists (D : Demand) (g : ℝ → ℝ) (hg : Continuous g) (k : ℝ) (hk : 0 ≤ k) :
    ∃ m : Schedule, Feasible D m ∧ ∀ n : Schedule, Feasible D n →
      g (n.moments .onAllocation).mean - k*(n.moments .onAllocation).second ≤
        g (m.moments .onAllocation).mean - k*(m.moments .onAllocation).second := by
  let reward (ν : CutoffLaw) := g ((mixture D ν).moments .onAllocation).mean
  let score (ν : CutoffLaw) := reward ν - k*((mixture D ν).moments .onAllocation).second
  have hr : Continuous reward := by
    let R : C(Quantile,ℝ) := ⟨fun q => D.revenue q, D.continuousOn_revenue.restrict⟩
    simpa only [reward, mixture_mean] using hg.comp (ProbabilityMeasure.continuous_integral_continuousMap R)
  have hs : UpperSemicontinuous score := by
    intro ν y hy
    obtain ⟨f, hf, he, hall⟩ := exists_continuous_second_support D ν
    have h' : reward ν - k*f ν < y := he ▸ hy
    have hc : Continuous (fun t => reward t - k*f t) := hr.sub (continuous_const.mul hf)
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h')] with ρ hρ
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hall ρ) hk) _).trans_lt hρ
  obtain ⟨ν, _, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show (univ : Set CutoffLaw).Nonempty from ⟨diracCutoff ⊥, mem_univ _⟩) isCompact_univ (hs.upperSemicontinuousOn univ)
  refine ⟨mixture D ν, mixture_feasible D ν, fun n hn => ?_⟩
  have h : score hn.cutoffLaw ≤ score ν := hmax (mem_univ hn.cutoffLaw)
  simpa only [score, reward, ← hn.cutoffLaw_represents.moments .onAllocation] using h

/-- Existence of a globally optimal Model B mechanism for every nonnegative risk weight. -/
theorem modelB_optimizer_exists (D : Demand) {lam : ℝ} (hl : 0 ≤ lam) :
    ∃ m : Schedule, OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m := by
  obtain ⟨m, hm, hall⟩ := contingent_optimizer_exists D (fun x => x + lam*x^2)
    (continuous_id.add (continuous_const.mul (continuous_id.pow 2))) lam hl
  refine ⟨m, hm, fun n hn => ?_⟩
  change (n.moments .onAllocation).payoff lam ≤ (m.moments .onAllocation).payoff lam
  unfold Moments.payoff Moments.variance
  linarith only [hall n hn]

end MV
