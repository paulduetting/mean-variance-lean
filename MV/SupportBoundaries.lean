import MV.SupportScore

/-! # Strictly interior support boundaries in Theorem 3 -/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {m : Schedule} {s : ℝ} {ν : CutoffLaw}

theorem Feasible.conditionalPrice_le_value (hm : Feasible D m) (q : Quantile) :
    m.conditionalPrice q ≤ D.value q := by
  rcases (hm.allocation_mem q).1.eq_or_lt with h | h
  · simpa [Schedule.conditionalPrice,← h] using D.value_nonneg q
  · exact hm.conditionalPrice_le q h

private theorem primitive_pos_at_one (hs : 0 < s) (hm : Feasible D m) (hc : ∀ q : Quantile, m.conditionalPrice q ≤ s) :
    0 < ∫ q in (0:ℝ)..1, 2*(s-m.conditionalPrice q) := by
  let P := min (s/2) (D.value 0/2)
  have hP : 0 < P := lt_min (half_pos hs) (half_pos D.top_pos)
  have hPs : P < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc' zero_le_one D.continuousOn
    (show P ∈ Icc (D.value 1) (D.value 0) from ⟨D.bottom ▸ hP.le,
      (min_le_right _ _).trans (half_le_self D.top_pos.le)⟩)
  let t : Quantile := ⟨d,hd⟩
  have hd1 : d < 1 := lt_of_le_of_ne hd.2 fun e => hP.ne' (he.symm.trans (e ▸ D.bottom))
  let g q := 2*(s-m.conditionalPrice q)
  have hg : Integrable g quantileMeasure := ((integrable_const _).sub hm.integrable_prices.1).const_mul _
  have hleft : 0 ≤ ∫ q in (0:ℝ)..d, g q := intervalIntegral.integral_nonneg hd.1 fun q hq =>
    mul_nonneg (by norm_num) (sub_nonneg.mpr (hc ⟨q,hq.1,hq.2.trans hd.2⟩))
  have hright : (∫ _ in d..(1:ℝ), 2*(s-P)) ≤ ∫ q in d..1, g q := by
    apply intervalIntegral.integral_mono_on hd.2 intervalIntegrable_const (quantile_intervalIntegrable hg t ⊤ le_top)
    intro q hq
    have hle := (hm.conditionalPrice_le_value ⟨q,hd.1.trans hq.1,hq.2⟩).trans
      (D.strictAntiOn.antitoneOn hd ⟨hd.1.trans hq.1,hq.2⟩ hq.1)
    change 2*(s-P) ≤ 2*(s-m.conditionalPrice q)
    linarith
  rw [intervalIntegral.integral_const,smul_eq_mul] at hright
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (quantile_intervalIntegrable hg ⊥ t bot_le) (quantile_intervalIntegrable hg t ⊤ le_top)
  change (∫ q in (0:ℝ)..d, g q)+(∫ q in d..1, g q) = ∫ q in (0:ℝ)..1, g q at hadd
  change 0 < ∫ q in (0:ℝ)..1, g q
  linarith only [hadd,hleft,hright,mul_pos (sub_pos.mpr hd1) (mul_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr hPs))]

/-- Optimality forces a nonempty exclusion interval, for arbitrary Section 2 demand. -/
theorem optimal_lastCutoff_lt_one (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν)) :
    (lastCutoff ν).val < 1 := by
  by_contra! hbig
  have he : lastCutoff ν = ⊤ := Subtype.ext (le_antisymm (lastCutoff ν).property.2 hbig)
  let m := mixture D ν
  let g q := 2*(s-m.conditionalPrice q)
  let f q := (m.conditionalPrice q)^2
  let A (t : Quantile) := ∫ q in Iio t.val, g q ∂quantileMeasure
  let B (t : Quantile) := ∫ q in Iio t.val, f q ∂quantileMeasure
  have hg : Integrable g quantileMeasure := ((integrable_const _).sub h.1.integrable_prices.1).const_mul _
  have hf : Integrable f quantileMeasure := h.1.integrable_prices.2
  have score (t : Quantile) : cutoffScore D s m.conditionalPrice t = A t*D.value t+B t :=
    cutoffScore_eq_primitives D s h.1.integrable_prices.1 hf t
  have htop := auxiliary_cutoffScore_contact h (lastCutoff_isGreatest ν).1
  rw [he, score, show D.value (⊤ : Quantile) = 0 from D.bottom, mul_zero, zero_add] at htop
  have hbound (t : Quantile) (ht : t ∈ Iio (⊤ : Quantile)) : A t ≤ (1-t.val)*D.value t := by
    have hsc := auxiliary_cutoffScore_le h (t := t) (he ▸ le_top)
    rw [score,← htop] at hsc
    have hdiff : B ⊤ - B t = ∫ q in t.val..1, f q := by
      change (∫ q in Iio (⊤ : Quantile).val, f q ∂quantileMeasure) - (∫ q in Iio t.val, f q ∂quantileMeasure) = _
      rw [integral_before_cutoff f ⊤,integral_before_cutoff f t]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (quantile_intervalIntegrable hf ⊥ t bot_le) (quantile_intervalIntegrable hf t ⊤ le_top)
      exact sub_eq_iff_eq_add.mpr (hadd.symm.trans (add_comm _ _))
    have htail : (∫ q in t.val..1, f q) ≤ ∫ _ in t.val..1, (D.value t)^2 := by
      apply intervalIntegral.integral_mono_on t.property.2 (quantile_intervalIntegrable hf t ⊤ le_top) intervalIntegrable_const
      intro q hq
      let z : Quantile := ⟨q,t.property.1.trans hq.1,hq.2⟩
      exact pow_le_pow_left₀ (h.1.conditionalPrice_mem z).1
        ((h.1.conditionalPrice_le_value z).trans (D.strictAntiOn.antitoneOn t.property z.property hq.1)) 2
    rw [intervalIntegral.integral_const,smul_eq_mul] at htail
    apply (mul_le_mul_iff_left₀ (D.value_pos_of_lt_one ht)).mp
    nlinarith only [hsc,hdiff,htail]
  have hclosure : (⊤ : Quantile) ∈ closure (Iio (⊤ : Quantile)) := by
    rw [closure_Iio' (show (Iio (⊤ : Quantile)).Nonempty from ⟨⊥,show (0:ℝ)<1 from zero_lt_one⟩)]
    exact (le_rfl : (⊤ : Quantile) ≤ ⊤)
  have hlim := le_on_closure hbound (continuous_cutoff_primitive hg).continuousOn
    (((continuous_const.sub continuous_subtype_val).mul D.continuousOn.restrict).continuousOn) hclosure
  have hpos := primitive_pos_at_one hs h.1 (optimal_cutoffLaw_price_cap D hs.le h)
  change A ⊤ ≤ (1-(1:ℝ))*D.value 1 at hlim
  have ha : A ⊤ = ∫ q in (0:ℝ)..1, g q := integral_before_cutoff g ⊤
  rw [ha, sub_self, zero_mul] at hlim
  exact hpos.not_ge hlim

/-- Pointwise bounds on the entire trading region. -/
theorem optimal_trading_price_mem (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν))
    {q : Quantile} (hq : 0 < (mixture D ν).allocation q) : (mixture D ν).conditionalPrice q ∈ Ioc 0 s :=
  ⟨(D.value_pos_of_lt_one (optimal_lastCutoff_lt_one hs h)).trans_le
    (mixture_conditionalPrice_ge_last D ν ((mixture_allocation_pos_iff D ν q).1 hq)), optimal_cutoffLaw_price_cap D hs.le h q⟩

end MV
