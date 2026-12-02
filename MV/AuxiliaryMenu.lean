import MV.AuxiliaryEnvelope

/-! # Normalization and the auxiliary conditional-price cap

Scaling the whole interim schedule identifies its top allocation. Offering
certain service at price s gives a feasible improvement wherever the previous
winning price exceeded s. Right continuity gives the cap at every canonical report.
-/

noncomputable section
open Set MeasureTheory Topology

namespace MV

variable {D : Demand} {m : Schedule} {s : ℝ}

theorem IsAuxiliaryOptimal.top_allocation (h : IsAuxiliaryOptimal D s m) (hs : 0 < s) :
    m.allocation 0 = 1 := by
  let x := m.allocation 0
  have hx : x ∈ Icc (0 : ℝ) 1 := h.1.allocation_mem ⊥
  apply le_antisymm hx.2
  by_contra! hsmall
  let c := 2-x
  have hc : 1 < c := by dsimp [c,x]; linarith
  let n : Schedule := ⟨fun q => c*m.allocation q,fun q => c*m.payment q⟩
  have hf : Feasible D n := by
    have hu (q t : Quantile) : n.utility D q t = c*m.utility D q t := by dsimp [n,Schedule.utility]; ring
    refine ⟨fun q => ⟨mul_nonneg (zero_le_one.trans hc.le) (h.1.allocation_mem q).1,?_⟩,
      fun q => mul_nonneg (zero_le_one.trans hc.le) (h.1.payment_nonneg q), ?_,?_⟩
    · change c*m.allocation q ≤ 1
      have hle : m.allocation q ≤ x := h.1.allocation_antitoneOn (left_mem_Icc.mpr zero_le_one) q.property q.property.1
      exact (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hc.le)).trans (by dsimp [c]; nlinarith [sq_nonneg (1-x)])
    · intro q t; rw [hu,hu]; exact mul_le_mul_of_nonneg_left (h.1.ic q t) (zero_le_one.trans hc.le)
    · intro q; rw [hu]; exact mul_nonneg (zero_le_one.trans hc.le) (h.1.ir q)
  have hscale := auxiliary_eq_of_proportional_ae n m s c (.of_forall fun _ => ⟨rfl,rfl⟩)
  have hpos := auxiliaryValue_pos D hs
  rw [h.value_eq] at hpos
  exact (mul_lt_mul_of_pos_right hc hpos).not_ge (by simpa [← hscale] using (h.2 n hf))

theorem optimal_cutoffLaw_no_null_mass (D : Demand) {s : ℝ} (hs : 0 < s) {ν : CutoffLaw}
    (h : IsAuxiliaryOptimal D s (mixture D ν)) : (ν : Measure Quantile) {⊥} = 0 := by
  have htop : (mixture D ν).allocation (⊥ : Quantile) = 1 := h.top_allocation hs
  rw [mixture_allocation_eq_tail, measureReal_def] at htop
  have hall : (ν : Measure Quantile) (Ioi ⊥) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), htop, ENNReal.ofReal_one]
  have hc := measure_compl (μ := (ν : Measure Quantile)) (s := Ioi (⊥ : Quantile)) measurableSet_Ioi (measure_ne_top _ _)
  simpa [hall] using hc

/-- Add a certain contract at price s, with the buyer retaining the original choice at indifference. -/
def Schedule.offerCertain (m : Schedule) (D : Demand) (s : ℝ) : Schedule where
  allocation q := if m.truthfulUtility D q < D.value q-s then 1 else m.allocation q
  payment q := if m.truthfulUtility D q < D.value q-s then s else m.payment q

theorem Feasible.offerCertain (hm : Feasible D m) (hs : 0 ≤ s) : Feasible D (m.offerCertain D s) := by
  let n := m.offerCertain D s
  have pay (q t : Quantile) : n.utility D q t =
      if m.truthfulUtility D t < D.value t-s then D.value q-s else m.utility D q t := by
    by_cases hh : m.truthfulUtility D t < D.value t-s <;> simp [n,Schedule.offerCertain,Schedule.utility,hh]
  have truthful (q : Quantile) : n.utility D q q = max (m.utility D q q) (D.value q-s) := by
    rw [pay]
    change (if m.utility D q q < _ then _ else _) = _
    split_ifs with hh
    · exact (max_eq_right hh.le).symm
    · exact (max_eq_left (le_of_not_gt hh)).symm
  constructor
  · intro q; change (if m.truthfulUtility D q < D.value q-s then 1 else m.allocation q) ∈ Icc (0 : ℝ) 1
    split_ifs <;> first | exact ⟨zero_le_one,le_rfl⟩ | exact hm.allocation_mem q
  · intro q; change 0 ≤ if m.truthfulUtility D q < D.value q-s then s else m.payment q
    split_ifs <;> first | exact hs | exact hm.payment_nonneg q
  · intro q t; rw [pay,truthful]
    split_ifs
    · exact le_max_right _ _
    · exact (hm.ic q t).trans (le_max_left _ _)
  · intro q; rw [truthful]; exact (hm.ir q).trans (le_max_left _ _)

/-- Pointwise contribution to the auxiliary Model B objective. -/
def auxiliaryAt (s : ℝ) (m : Schedule) (q : ℝ) : ℝ :=
  2*s*m.payment q - PayRule.onAllocation.secondAt m q

theorem integrable_auxiliaryAt (hm : Feasible D m) (s : ℝ) : Integrable (auxiliaryAt s m) quantileMeasure :=
  (hm.payment_integrable.const_mul (2*s)).sub (hm.contingent_second_integrable hm.allocation_integrable hm.payment_integrable)

theorem integral_auxiliaryAt (hm : Feasible D m) (s : ℝ) :
    (∫ q, auxiliaryAt s m q ∂quantileMeasure) = (m.moments .onAllocation).auxiliary s := by
  unfold auxiliaryAt
  rw [integral_sub (hm.payment_integrable.const_mul _) (hm.contingent_second_integrable hm.allocation_integrable hm.payment_integrable),
    integral_const_mul]; rfl

private theorem certain_gain (hm : Feasible D m) (s : ℝ) (q : Quantile) :
    auxiliaryAt s m q ≤ auxiliaryAt s (m.offerCertain D s) q ∧
    (s*m.allocation q < m.payment q → auxiliaryAt s m q < auxiliaryAt s (m.offerCertain D s) q) := by
  let x := m.allocation q
  let r := m.conditionalPrice q
  have hx := hm.allocation_mem q
  have gap : s^2-auxiliaryAt s m q = (1-x)*s^2+x*(r-s)^2 := by
    unfold auxiliaryAt
    linarith only [hm.secondAt_support_gap q s]
  have base := mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg s)
  have improve (hp : s*m.allocation q < m.payment q) : m.truthfulUtility D q < D.value q-s ∧ auxiliaryAt s m q < s^2 := by
    have hxs : 0 < m.allocation q := lt_of_le_of_ne hx.1 (fun he => by simp [← he,hm.payment_zero_of_no_allocation q he.symm] at hp)
    have hrs : s < r := (lt_div_iff₀ hxs).mpr hp
    have hv : s < D.value q := hrs.trans_le (hm.conditionalPrice_le q hxs)
    refine ⟨?_,?_⟩
    · unfold Schedule.truthfulUtility
      linarith only [hp,mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hv.le)]
    · linarith only [gap,base,mul_pos hxs (sq_pos_of_pos (sub_pos.mpr hrs))]
  by_cases hh : m.truthfulUtility D q < D.value q-s
  · have he : auxiliaryAt s (m.offerCertain D s) q = s^2 := by
      simp [auxiliaryAt, Schedule.offerCertain, PayRule.secondAt,hh]; ring
    rw [he]
    exact ⟨by linarith only [gap,base,mul_nonneg hx.1 (sq_nonneg (r-s))], fun hp => (improve hp).2⟩
  · have he : auxiliaryAt s (m.offerCertain D s) q = auxiliaryAt s m q := by
      simp [auxiliaryAt,Schedule.offerCertain,PayRule.secondAt,hh]
    exact ⟨he.ge, fun hp => False.elim (hh (improve hp).1)⟩

theorem IsAuxiliaryOptimal.payment_cap_ae (h : IsAuxiliaryOptimal D s m) (hs : 0 ≤ s) :
    ∀ᵐ q ∂quantileMeasure, m.payment q ≤ s*m.allocation q := by
  let n := m.offerCertain D s
  have hn := h.1.offerCertain hs
  have hi := (integrable_auxiliaryAt hn s).sub (integrable_auxiliaryAt h.1 s)
  have hnon : 0 ≤ᵐ[quantileMeasure] (fun q => auxiliaryAt s n q - auxiliaryAt s m q) :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
      sub_nonneg.mpr (certain_gain h.1 s ⟨q,hq⟩).1
  have hz : (∫ q, auxiliaryAt s n q - auxiliaryAt s m q ∂quantileMeasure) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnon)
    rw [integral_sub (integrable_auxiliaryAt hn s) (integrable_auxiliaryAt h.1 s), integral_auxiliaryAt hn, integral_auxiliaryAt h.1]
    exact sub_nonpos.mpr (h.2 n hn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnon hi).mp hz,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q he hq
  exact le_of_not_gt fun hp => ((certain_gain h.1 s ⟨q,hq⟩).2 hp).ne (sub_eq_zero.mp he).symm

/-- Under IC and IR the conditional price weakly decreases in the buyer's quantile. -/
theorem Feasible.conditionalPrice_antitoneOn (h : Feasible D m) :
    AntitoneOn m.conditionalPrice (Icc 0 1) := by
  intro a ha b hb hab
  let q : Quantile := ⟨a,ha⟩
  let t : Quantile := ⟨b,hb⟩
  rcases (h.allocation_mem t).1.eq_or_lt with hz | hpos
  · change m.conditionalPrice t ≤ m.conditionalPrice q
    simpa [Schedule.conditionalPrice,← hz] using div_nonneg (h.payment_nonneg q) (h.allocation_mem q).1
  have hle : m.allocation t ≤ m.allocation q := h.allocation_antitoneOn ha hb hab
  apply (le_div_iff₀ (hpos.trans_le hle)).mpr
  have hic := h.ic t q
  unfold Schedule.utility at hic
  change m.conditionalPrice t * m.allocation q ≤ m.payment q
  linarith only [hic,h.conditionalPrice_mul_allocation t,
    mul_nonneg (sub_nonneg.mpr (h.conditionalPrice_le t hpos)) (sub_nonneg.mpr hle)]

/-- The upper price bound in Theorem 3 holds at every report of the canonical optimizer. -/
theorem optimal_cutoffLaw_price_cap (D : Demand) {s : ℝ} (hs : 0 ≤ s) {ν : CutoffLaw}
    (h : IsAuxiliaryOptimal D s (mixture D ν)) (q : Quantile) :
    (mixture D ν).conditionalPrice q ≤ s := by
  let m := mixture D ν
  by_cases hx : m.allocation q = 0
  · simpa [Schedule.conditionalPrice,show (mixture D ν).allocation q = 0 from hx] using hs
  have hq : q.1 < 1 := by
    apply lt_of_le_of_ne q.property.2
    intro ht
    apply hx
    have hempty : Ioi q = ∅ := by rw [show q = ⊤ from Subtype.ext ht]; exact Ioi_top
    rw [show m.allocation q = _ from mixture_allocation_eq_tail D ν q, hempty, measureReal_empty]
  apply (div_le_iff₀ (lt_of_le_of_ne (h.1.allocation_mem q).1 (Ne.symm hx))).mpr
  have he := eq_of_ae_eq_rightContinuous (f := fun x => min (m.payment x) (s*m.allocation x)) (g := m.payment)
    ((h.payment_cap_ae hs).mono fun _ hh => min_eq_left hh) ⟨q.property.1,hq⟩
    ((mixture_payment_rightContinuous D ν q).min (continuousWithinAt_const.mul (mixture_allocation_rightContinuous D ν q)))
    (mixture_payment_rightContinuous D ν q)
  exact min_eq_left_iff.mp he

end MV
