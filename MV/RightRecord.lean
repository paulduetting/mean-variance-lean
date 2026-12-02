import MV.SupportBoundaries

/-! # Revenue right records on the support of the optimal cutoff law -/

noncomputable section
open Set MeasureTheory

namespace MV

variable {D : Demand} {ν : CutoffLaw} {s : ℝ}

private theorem score_comparison_price (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν))
    {t z : Quantile} (ht : t ∈ (ν : Measure Quantile).support) (htz : t < z) (hz : z.val < 1) :
    ∃ k ∈ Ioc 0 s, (∀ q : Quantile, q < t → k ≤ (mixture D ν).conditionalPrice q) ∧
      ∀ q : Quantile, t < q → q < z →
        let u := deviationPrice (mixture D ν) (D.value z) q
        u*(2*D.value z-u) ≤ k*(2*D.value z-k) := by
  let m := mixture D ν
  have hb := (lastCutoff_isGreatest ν).2 ht
  have hv := D.value_pos_of_lt_one hz
  by_cases hzb : z ≤ lastCutoff ν
  · have hxt := (mixture_allocation_pos_iff D ν t).2 (htz.trans_le hzb)
    have hr := optimal_trading_price_mem hs h hxt
    refine ⟨min (m.conditionalPrice t) (D.value z),⟨lt_min hr.1 hv,(min_le_left _ _).trans hr.2⟩,?_,?_⟩
    · intro q hq
      exact (min_le_left _ _).trans (h.1.conditionalPrice_antitoneOn q.property t.property hq.le)
    · intro q htq hqz
      have hxq := (mixture_allocation_pos_iff D ν q).2 (hqz.trans_le hzb)
      change deviationPrice m (D.value z) q * _ ≤ _
      rw [show deviationPrice m (D.value z) q = m.conditionalPrice q from if_pos hxq]
      rcases le_total (m.conditionalPrice t) (D.value z) with h₁ | h₁
      · rw [min_eq_left h₁]
        have h₂ : m.conditionalPrice q ≤ m.conditionalPrice t := h.1.conditionalPrice_antitoneOn t.property q.property htq.le
        nlinarith only [mul_nonneg (sub_nonneg.mpr h₂)
          (show 0 ≤ 2*D.value z-m.conditionalPrice t-m.conditionalPrice q by linarith)]
      · rw [min_eq_right h₁]
        nlinarith only [sq_nonneg (D.value z-m.conditionalPrice q)]
  · have hl : D.value z ≤ D.value (lastCutoff ν) :=
      D.strictAntiOn.antitoneOn (lastCutoff ν).property z.property (le_of_not_ge hzb)
    have hbpos : (⊥ : Quantile) < lastCutoff ν := lt_of_lt_of_le (optimal_firstCutoff_pos hs h) (firstCutoff_le_lastCutoff ν)
    refine ⟨D.value z,⟨hv,hl.trans ((mixture_conditionalPrice_ge_last D ν hbpos).trans
      (optimal_cutoffLaw_price_cap D hs.le h ⊥))⟩,?_,?_⟩
    · intro q hq; exact hl.trans (mixture_conditionalPrice_ge_last D ν (hq.trans_le hb))
    · intro q _ _
      nlinarith only [sq_nonneg (D.value z-deviationPrice m (D.value z) q)]

private theorem score_comparison (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν))
    {t z : Quantile} (ht : t ∈ (ν : Measure Quantile).support) (htz : t < z) (hz : z.val < 1) :
    ∃ k ∈ Ioc 0 s, 2*(s-k)*(D.revenue z-D.revenue t)+(z.val-t.val)*k^2 ≤
      cutoffScore D s (deviationPrice (mixture D ν) (D.value z)) z -
        cutoffScore D s (mixture D ν).conditionalPrice t := by
  let m := mixture D ν
  let r := m.conditionalPrice
  let u := deviationPrice m (D.value z)
  let early q := 2*(s-r q)*D.value t+(r q)^2
  let late q := 2*(s-u q)*D.value z+(u q)^2
  have ⟨k,hk,hbefore,hafter⟩ := score_comparison_price hs h ht htz hz
  refine ⟨k,hk,?_⟩
  obtain ⟨hr,hr₂⟩ := h.1.integrable_prices
  obtain ⟨hu,hu₂⟩ := h.1.integrable_deviationPrice (P := D.value z) ⟨D.value_nonneg z,
    D.strictAntiOn.antitoneOn (left_mem_Icc.mpr zero_le_one) z.property z.property.1⟩
  have hi : Integrable early quantileMeasure := ((((integrable_const s).sub hr).const_mul 2).mul_const _).add hr₂
  have hj : Integrable late quantileMeasure := ((((integrable_const s).sub hu).const_mul 2).mul_const _).add hu₂
  have hit : IntervalIntegrable early volume 0 t.val := quantile_intervalIntegrable hi ⊥ t bot_le
  have hjt : IntervalIntegrable late volume 0 t.val := quantile_intervalIntegrable hj ⊥ t bot_le
  have hjz := quantile_intervalIntegrable hj t z htz.le
  have he : (∫ _ in (0:ℝ)..t.val, 2*(s-k)*(D.value z-D.value t)) ≤
      ∫ q in (0:ℝ)..t.val, late q - early q := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo t.property.1 intervalIntegrable_const (hjt.sub hit)
    intro q hq
    let a : Quantile := ⟨q,hq.1.le,hq.2.le.trans t.property.2⟩
    have hqt : a < t := hq.2
    have ha := hbefore a hqt
    have hpos := (mixture_allocation_pos_iff D ν a).2 (hqt.trans_le ((lastCutoff_isGreatest ν).2 ht))
    have heu : u q = r q := if_pos hpos
    dsimp only [early,late]
    rw [heu]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (D.strictAntiOn t.property z.property htz).le)]
  have hl : (∫ _ in t.val..z.val, 2*(s-k)*D.value z+k^2) ≤ ∫ q in t.val..z.val, late q := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo htz.le intervalIntegrable_const hjz
    intro q hq
    let a : Quantile := ⟨q,t.property.1.trans hq.1.le,hq.2.le.trans z.property.2⟩
    have hf : u q*(2*D.value z-u q) ≤ k*(2*D.value z-k) := hafter a hq.1 hq.2
    dsimp only [late]
    linarith only [hf]
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,intervalIntegral.integral_sub hjt hit] at he
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl
  have hadd := intervalIntegral.integral_add_adjacent_intervals hjt hjz
  unfold cutoffScore
  rw [integral_before_cutoff _ z, integral_before_cutoff _ t]
  change 2*(s-k)*(z.val*D.value z-t.val*D.value t)+(z.val-t.val)*k^2 ≤
    (∫ q in (0:ℝ)..z.val, late q) - ∫ q in (0:ℝ)..t.val, early q
  change (∫ q in (0:ℝ)..t.val, late q)+(∫ q in t.val..z.val, late q) = ∫ q in (0:ℝ)..z.val, late q at hadd
  linarith only [he,hl,hadd]

/-- Every support point strictly dominates every larger sale probability in posted revenue. -/
theorem optimal_support_right_record (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν))
    {t : Quantile} (ht : t ∈ (ν : Measure Quantile).support) {z : Quantile} (htz : t < z) :
    D.revenue z < D.revenue t := by
  rcases z.property.2.lt_or_eq with hz | hz
  · obtain ⟨k,hk,hgain⟩ := score_comparison hs h ht htz hz
    have hup := h.posted_score_le z
    rw [auxiliary_cutoffScore_contact h ht] at hgain
    by_contra! hle
    linarith only [hgain,hup,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (sub_nonneg.mpr hk.2)) (sub_nonneg.mpr hle),
      mul_pos (sub_pos.mpr (show t.val < z.val from htz)) (sq_pos_of_pos hk.1)]
  · have htp : 0 < t.val := lt_of_lt_of_le (optimal_firstCutoff_pos hs h) ((firstCutoff_isLeast ν).2 ht)
    have ht1 : t.val < 1 := lt_of_lt_of_le (show t.val < z.val from htz) z.property.2
    simpa [Demand.revenue,hz,D.bottom] using mul_pos htp (D.value_pos_of_lt_one ht1)

theorem monopoly_le_optimal_firstCutoff (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν)) :
    D.monopolyQuantile ≤ firstCutoff ν := by
  by_contra! hlt
  exact (optimal_support_right_record hs h (firstCutoff_isLeast ν).1 hlt).not_ge (D.monopolyQuantile_spec.1 _)

end MV
