import MV.ModelARiskOrder

/-! # Endpoint and one-sided limits of the least Model A root -/

noncomputable section
open Set Filter Topology

namespace MV.Demand

variable (D : Demand)

/-- Every interior tail quantile solves the risk equation at a positive weight. -/
theorem exists_weight_of_tail {t : ℝ} (ht : t ∈ Ioo D.monopolyQuantile.val 1) :
    ∃ l : ℝ, 0 < l ∧ t ∈ D.scalarRoots l := by
  have hq : t ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans ht.1,ht.2⟩
  have hT : 0 < D.modelAScalar t := div_pos (D.scalarNumerator_pos hq) (D.slopePrimitive_pos ht)
  refine ⟨1/(2*D.modelAScalar t),by positivity,ht,?_⟩
  field_simp

theorem modelAExclusion_at_zero : Tendsto D.modelAExclusion (𝓝[>] (0:ℝ)) (𝓝 D.monopolyQuantile.val) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact hx.trans (D.modelAExclusion_mem hk).1.1
  · intro x hx
    obtain ⟨t,hat,ht⟩ := exists_between (lt_min hx D.monopolyQuantile_mem_Ioo.2)
    obtain ⟨l,hl,hroot⟩ := D.exists_weight_of_tail ⟨hat,ht.trans_le (min_le_right _ _)⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl)] with k hk hkl
    exact (D.scalarRoots_ordered hk hkl (D.modelAExclusion_mem hk) hroot).1.trans (ht.trans_le (min_le_left _ _))

theorem modelAExclusion_atTop : Tendsto D.modelAExclusion atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨t,ht,ht1⟩ := exists_between (max_lt hx D.monopolyQuantile_mem_Ioo.2)
    obtain ⟨l,hl,hroot⟩ := D.exists_weight_of_tail ⟨(le_max_right _ _).trans_lt ht,ht1⟩
    filter_upwards [eventually_gt_atTop l] with k hlk
    exact ((le_max_left _ _).trans_lt ht).trans
      (D.scalarRoots_ordered hl hlk hroot (D.modelAExclusion_mem (hl.trans hlk))).1
  · intro x hx
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact (D.modelAExclusion_mem hk).1.2.trans hx

/-- The cutoff approaches the least root from the left and the greatest root from the right. -/
theorem modelAExclusion_oneSided {l : ℝ} (hl : 0 < l) :
    Tendsto D.modelAExclusion (𝓝[<] l) (𝓝 (D.modelAExclusion l)) ∧
    Tendsto D.modelAExclusion (𝓝[>] l) (𝓝 (sSup (D.scalarRoots l))) := by
  obtain ⟨hc,hn⟩ := D.scalarRoots_compact_nonempty hl
  have hL := hc.isLeast_sInf hn
  have hR := hc.isGreatest_sSup hn
  have hleft := D.modelAExclusion_mem hl
  have hright := hR.1
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨t,ht,htL⟩ := exists_between (max_lt hx hleft.1.1)
      obtain ⟨j,hj,hjt⟩ := D.exists_weight_of_tail ⟨(le_max_right _ _).trans_lt ht,htL.trans hleft.1.2⟩
      have hjl : j < l := by
        rcases lt_trichotomy j l with h | rfl | h
        · exact h
        · exact False.elim (htL.not_ge (hL.2 hjt))
        · exact False.elim (htL.asymm (D.scalarRoots_ordered hl h hleft hjt).1)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hjl)] with k hjk
      exact ((le_max_left _ _).trans_lt ht).trans
        (D.scalarRoots_ordered hj hjk hjt (D.modelAExclusion_mem (hj.trans hjk))).1
    · intro x hx
      filter_upwards [Ioo_mem_nhdsLT hl] with k hk
      exact (D.scalarRoots_ordered hk.1 hk.2 (D.modelAExclusion_mem hk.1) hleft).1.trans hx
  · apply tendsto_order.mpr
    constructor
    · intro x hx
      filter_upwards [self_mem_nhdsWithin] with k hk
      exact hx.trans (D.scalarRoots_ordered hl hk hright (D.modelAExclusion_mem (hl.trans hk))).1
    · intro x hx
      obtain ⟨t,hRt,ht⟩ := exists_between (lt_min hx hright.1.2)
      obtain ⟨j,hj,hjt⟩ := D.exists_weight_of_tail ⟨hright.1.1.trans hRt,ht.trans_le (min_le_right _ _)⟩
      have hlj : l < j := by
        rcases lt_trichotomy l j with h | rfl | h
        · exact h
        · exact False.elim (hRt.not_ge (hR.2 hjt))
        · exact False.elim (hRt.asymm (D.scalarRoots_ordered hj h hjt hright).1)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlj)] with k hlk hkj
      exact (D.scalarRoots_ordered (hl.trans hlk) hkj (D.modelAExclusion_mem (hl.trans hlk)) hjt).1.trans
        (ht.trans_le (min_le_left _ _))

theorem modelAExclusion_continuousAt_iff {l : ℝ} (hl : 0 < l) :
    ContinuousAt D.modelAExclusion l ↔ D.modelAExclusion l = sSup (D.scalarRoots l) := by
  obtain ⟨hleft,hright⟩ := D.modelAExclusion_oneSided hl
  refine ⟨fun hc => tendsto_nhds_unique (hc.continuousWithinAt (s := Ioi l)) hright,fun he => ?_⟩
  rw [← he] at hright
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨hleft,hright⟩

end MV.Demand
