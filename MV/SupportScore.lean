import MV.DualScore
import MV.CutoffSupport
import MV.VirtualSurplus

/-! # The cutoff score and contact on the support (Theorem 3)

A posted deviation may serve previously excluded buyers. Its conditional price
on that region is the deviating posted price. Below the last cutoff the score
uses only the original conditional prices.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {m : Schedule} {s : ℝ} {ν : CutoffLaw}

/-- Use the deviating price at types that previously had zero allocation. -/
def deviationPrice (m : Schedule) (P q : ℝ) : ℝ :=
  if 0 < m.allocation q then m.conditionalPrice q else P

private theorem posted_score_eq (hm : Feasible D m) (s : ℝ) (t : Quantile) :
    cutoffScore D s (deviationPrice m (D.value t)) t =
      ((posted D t).moments .onAllocation).auxiliary s +
        ∫ q, priceMixCorrection m (posted D t) 0 q ∂quantileMeasure := by
  rw [← integral_auxiliaryAt (posted_feasible D t), ← integral_add (integrable_auxiliaryAt (posted_feasible D t) s)
    (integrable_priceMixCorrection hm (posted_feasible D t) (left_mem_Icc.mpr zero_le_one))]
  unfold cutoffScore
  rw [← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
  by_cases h : q < t.val
  · rw [indicator_of_mem (show q ∈ Iio t.val from h)]
    by_cases hx : 0 < m.allocation q
    · simp [auxiliaryAt,priceMixCorrection,Schedule.mix,posted,Schedule.conditionalPrice,PayRule.secondAt,
        deviationPrice,h,hx,hx.ne']
      ring
    · have hz := le_antisymm (le_of_not_gt hx) (hm.allocation_mem ⟨q,hq⟩).1
      simp [auxiliaryAt,priceMixCorrection,Schedule.mix,posted,PayRule.secondAt,deviationPrice,h,hz]
      ring
  · rw [indicator_of_notMem (show q ∉ Iio t.val from h)]
    simp [auxiliaryAt,priceMixCorrection,posted,PayRule.secondAt,h]

/-- Right derivative for a move toward any posted cutoff, also beyond the current exclusion boundary. -/
theorem hasDerivWithinAt_posted_deviation (hm : Feasible D m) (s : ℝ) (t : Quantile) :
    HasDerivWithinAt (fun w => ((m.mix (posted D t) w).moments .onAllocation).auxiliary s)
      (cutoffScore D s (deviationPrice m (D.value t)) t - (m.moments .onAllocation).auxiliary s)
      (Ici 0) 0 := by
  rw [posted_score_eq hm]
  convert hasDerivWithinAt_auxiliary_mix hm (posted_feasible D t) s using 1
  ring

theorem IsAuxiliaryOptimal.posted_score_le (h : IsAuxiliaryOptimal D s m) (t : Quantile) :
    cutoffScore D s (deviationPrice m (D.value t)) t ≤ auxiliaryValue D s := by
  rw [posted_score_eq h.1, h.value_eq]
  linarith only [h.variation_nonpos (posted_feasible D t)]

/-- A deviation within the existing region uses only the original conditional prices. -/
theorem cutoffScore_eq_of_le_last (D : Demand) (s : ℝ) (ν : CutoffLaw) {t : Quantile} (ht : t ≤ lastCutoff ν) :
    cutoffScore D s (deviationPrice (mixture D ν) (D.value t)) t =
      cutoffScore D s (mixture D ν).conditionalPrice t := by
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq hqt
  have hn := (mixture_allocation_pos_iff D ν ⟨q,hq⟩).2 (lt_of_lt_of_le hqt ht)
  simp [deviationPrice, hn]

theorem auxiliary_cutoffScore_le (h : IsAuxiliaryOptimal D s (mixture D ν)) {t : Quantile}
    (ht : t ≤ lastCutoff ν) :
    cutoffScore D s (mixture D ν).conditionalPrice t ≤ auxiliaryValue D s :=
  (cutoffScore_eq_of_le_last D s ν ht).symm.le.trans (h.posted_score_le t)

theorem Feasible.integrable_deviationPrice (hm : Feasible D m) {P : ℝ} (hP : P ∈ Icc 0 (D.value 0)) :
    Integrable (deviationPrice m P) quantileMeasure ∧
      Integrable (fun q => (deviationPrice m P q)^2) quantileMeasure := by
  apply bounded_price_integrable (V := D.value 0)
  · have hx := hm.allocation_integrable.aemeasurable
    have hr := hm.aemeasurable_conditionalPrice
    let x := hx.mk m.allocation
    let r := hr.mk m.conditionalPrice
    have hm' : Measurable (fun q => if 0 < x q then r q else P) :=
      hr.measurable_mk.ite (measurableSet_lt measurable_const hx.measurable_mk) measurable_const
    apply hm'.aemeasurable.congr
    filter_upwards [hx.ae_eq_mk,hr.ae_eq_mk] with q hqx hqr
    simp only [deviationPrice,x,r,← hqx,← hqr]
  · intro q
    unfold deviationPrice
    split_ifs
    · exact hm.conditionalPrice_mem q
    · exact hP

theorem Feasible.integrable_prices (hm : Feasible D m) :
    Integrable m.conditionalPrice quantileMeasure ∧ Integrable (fun q => (m.conditionalPrice q)^2) quantileMeasure :=
  hm.dualPrice.integrable

theorem continuous_cutoffScore (hm : Feasible D m) (s : ℝ) :
    Continuous (cutoffScore D s m.conditionalPrice) := hm.dualPrice.continuous_score s

/-- A cutoff law averages its own score to its own auxiliary objective. -/
theorem integral_cutoffScore (D : Demand) (s : ℝ) (ν : CutoffLaw) :
    (∫ t, cutoffScore D s (mixture D ν).conditionalPrice t ∂(ν : Measure Quantile)) =
      ((mixture D ν).moments .onAllocation).auxiliary s := by
  have hm := mixture_feasible D ν
  rw [← dualFunctional_mixture hm.dualPrice, dualFunctional_conditionalPrice hm]

/-- The score attains the optimal value at every point of support, atoms and accumulation points alike. -/
theorem auxiliary_cutoffScore_contact (h : IsAuxiliaryOptimal D s (mixture D ν)) {t : Quantile}
    (ht : t ∈ (ν : Measure Quantile).support) : cutoffScore D s (mixture D ν).conditionalPrice t = auxiliaryValue D s := by
  let M := cutoffScore D s (mixture D ν).conditionalPrice
  have hc : Continuous M := continuous_cutoffScore h.1 s
  have hi := hc.integrable_of_hasCompactSupport (μ := (ν : Measure Quantile)) (HasCompactSupport.of_compactSpace _)
  have hn : ∀ᵐ z ∂(ν : Measure Quantile), 0 ≤ auxiliaryValue D s - M z := by
    filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Quantile))] with z hz
    exact sub_nonneg.mpr (auxiliary_cutoffScore_le h ((lastCutoff_isGreatest ν).2 hz))
  have hz : (∫ z, auxiliaryValue D s - M z ∂(ν : Measure Quantile)) = 0 := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      show (∫ z, M z ∂(ν : Measure Quantile)) = _ from integral_cutoffScore D s ν, h.value_eq, sub_self]
  have he := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const _).sub hi)).mp hz
  exact Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const)
    (he.mono fun _ hz' => (sub_eq_zero.mp hz').symm) ht

theorem optimal_firstCutoff_pos (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν)) :
    0 < (firstCutoff ν).val := by
  by_contra! hn
  have hz := le_antisymm hn (firstCutoff ν).property.1
  have he := auxiliary_cutoffScore_contact h (firstCutoff_isLeast ν).1
  rw [cutoffScore, show (∫ q in Iio (firstCutoff ν).val, _ ∂quantileMeasure) = _ from
    integral_before_cutoff _ (firstCutoff ν), hz, intervalIntegral.integral_same] at he
  exact (auxiliaryValue_pos D hs).ne he

end MV
