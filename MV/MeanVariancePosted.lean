import MV.TwoCutoffRisk
import MV.TailGeometry

/-! # Posted maximizers under mean–variance preferences

A tie between two distinct best posts allows a strict two-cutoff improvement.
As the risk weight varies, optimal posts must pass through every interior
post-monopoly quantile whenever a post dominates all two-cutoff deviations.
-/

noncomputable section

open Set Function

namespace MV

theorem postedObjective_factor (D : Demand) (lam x : ℝ) :
    D.postedObjective lam x = D.revenue x * (1 - lam * ((1 - x) * D.value x)) := by
  rw [postedObjective_eq]
  unfold Demand.revenue
  ring

theorem Demand.continuous_postedObjective (D : Demand) :
    Continuous (uncurry (fun k : ℝ => fun q : Quantile => D.postedObjective k q)) := by
  have hx := continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : ℝ × Quantile → Quantile))
  have hv := D.continuousOn.restrict.comp (continuous_snd : Continuous (Prod.snd : ℝ × Quantile → Quantile))
  have hr := D.continuousOn_revenue.restrict.comp (continuous_snd : Continuous (Prod.snd : ℝ × Quantile → Quantile))
  simpa only [uncurry_def, postedObjective_eq] using
    hr.sub (continuous_fst.mul ((hx.mul (continuous_const.sub hx)).mul (hv.pow 2)))

theorem continuous_postedValue (D : Demand) : Continuous (postedValue D) := by
  have hc : Continuous (fun l : ℝ => sSup ((fun t : Quantile => D.postedObjective l t) '' univ)) :=
    (isCompact_univ : IsCompact (univ : Set Quantile)).continuous_sSup D.continuous_postedObjective
  simpa only [image_univ, postedValue, iSup] using hc

/-- A sufficiently inexpensive positive price has a positive payoff at every positive risk weight. -/
theorem exists_positive_postedObjective (D : Demand) {lam : ℝ} (hl : 0 < lam) :
    ∃ q : Quantile, 0 < D.postedObjective lam q := by
  let z := lam * D.value 0
  have hz : 0 < z := mul_pos hl D.top_pos
  have hp : 0 < 1 + z := by linarith
  let s := 1 / (1 + z)
  have hs : 0 < s := one_div_pos.mpr hp
  have hs1 : s < 1 := (div_lt_one hp).mpr (by linarith)
  let q : Quantile := ⟨1-s, (sub_pos.mpr hs1).le, by linarith⟩
  have hq0 : 0 < q.1 := sub_pos.mpr hs1
  have hq1 : q.1 < 1 := sub_lt_self _ hs
  have hP := D.value_pos_of_lt_one hq1
  have htop := D.strictAntiOn.antitoneOn (left_mem_Icc.mpr zero_le_one) q.property q.property.1
  have hid : s * (1+z) = 1 := div_mul_cancel₀ _ hp.ne'
  have hsmall : lam * ((1-q.1) * D.value q) < 1 := by
    have he : 1-q.1 = s := by dsimp [q]; ring
    rw [he]
    calc lam * (s * D.value q) ≤ lam * (s * D.value 0) := by gcongr
         _ = s * z := by dsimp [z]; ring
         _ < 1 := by linarith only [hid, hs]
  exact ⟨q, (postedObjective_factor D lam q) ▸ mul_pos (mul_pos hq0 hP) (sub_pos.mpr hsmall)⟩

theorem interior_of_postedObjective_pos {D : Demand} {lam : ℝ} {q : Quantile}
    (h : 0 < D.postedObjective lam q) : q.1 ∈ Ioo (0 : ℝ) 1 := by
  rw [postedObjective_factor] at h
  constructor
  · exact lt_of_le_of_ne q.property.1 fun e => by simp [Demand.revenue, ← e] at h
  · exact lt_of_le_of_ne q.property.2 fun e => by simp [Demand.revenue, e, D.bottom] at h

/-- A shorter post with positive payoff must earn more revenue to compete with a longer post. -/
theorem revenue_order_of_shorter_post_ge {D : Demand} {lam : ℝ} (hl : 0 < lam) {a b : Quantile}
    (hab : a < b) (hpos : 0 < D.postedObjective lam a)
    (he : D.postedObjective lam b ≤ D.postedObjective lam a) : D.revenue b < D.revenue a := by
  have ha := interior_of_postedObjective_pos hpos
  have hprice := D.strictAntiOn a.property b.property (show a.1 < b.1 from hab)
  have hPa := D.value_pos_of_lt_one ha.2
  have hRa : 0 < D.revenue a := mul_pos ha.1 hPa
  have hpen : (1-b.1)*D.value b < (1-a.1)*D.value a := calc
    _ ≤ (1-b.1)*D.value a := mul_le_mul_of_nonneg_left hprice.le (sub_nonneg.mpr b.property.2)
    _ < _ := mul_lt_mul_of_pos_right (sub_lt_sub_left (show a.1 < b.1 from hab) 1) hPa
  rw [postedObjective_factor, postedObjective_factor] at he
  rw [postedObjective_factor] at hpos
  have hfactor := pos_of_mul_pos_right hpos hRa.le
  by_contra! hR
  have hlt := mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left hpen hl) 1) hRa
  exact he.not_gt (hlt.trans_le (mul_le_mul_of_nonneg_right hR (by linarith only [hfactor, mul_lt_mul_of_pos_left hpen hl])))

theorem revenue_order_of_posted_tie {D : Demand} {lam : ℝ} (hl : 0 < lam) {a b : Quantile}
    (hab : a < b) (hpos : 0 < D.postedObjective lam a)
    (he : D.postedObjective lam a = D.postedObjective lam b) : D.revenue b < D.revenue a :=
  revenue_order_of_shorter_post_ge hl hab hpos he.ge

/-- Equation (B:tieimprove) gives a strict gain for every nontrivial mixing weight. -/
theorem twoCutoff_strict_of_posted_tie {D : Demand} {lam : ℝ} (hl : 0 < lam) {a b : Quantile}
    (hab : a < b) (hpos : 0 < D.postedObjective lam a)
    (he : D.postedObjective lam a = D.postedObjective lam b) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    D.postedObjective lam b < ((twoCutoff D a b w).moments .onAllocation).payoff lam := by
  have hR := revenue_order_of_posted_tie hl hab hpos he
  have hPb := D.value_pos_of_lt_one (interior_of_postedObjective_pos (he ▸ hpos)).2
  have hdiff : D.revenue a - D.revenue b < a.1 * (D.value a - D.value b) := by
    unfold Demand.revenue
    linarith only [mul_pos (sub_pos.mpr (show a.1 < b.1 from hab)) hPb]
  have hs := mul_self_lt_mul_self (sub_nonneg.mpr hR.le) hdiff
  have hscale := mul_nonneg (mul_nonneg a.property.1 (sub_nonneg.mpr a.property.2)) (sq_nonneg (D.value a - D.value b))
  have hgain : 0 < a.1*(D.value a-D.value b)^2 - (D.revenue a-D.revenue b)^2 := by
    linarith only [hs, hscale]
  rw [twoCutoff_payoff D a b hab.le, he]
  linarith only [mul_pos (mul_pos (mul_pos hl hw.1) (sub_pos.mpr hw.2)) hgain]

theorem postedMV_maximizers_eq_of_le {D : Demand} {lam : ℝ} (hl : 0 < lam)
    {t : Quantile} (ht : DominatesTwoCutoffsMV D lam t) {a b : Quantile} (hab : a ≤ b)
    (ha : ∀ q : Quantile, D.postedObjective lam q ≤ D.postedObjective lam a)
    (hb : ∀ q : Quantile, D.postedObjective lam q ≤ D.postedObjective lam b) : a = b := by
  by_contra hn
  obtain ⟨q, hq⟩ := exists_positive_postedObjective D hl
  have he := le_antisymm (hb a) (ha b)
  have hgain := twoCutoff_strict_of_posted_tie hl (lt_of_le_of_ne hab hn) (hq.trans_le (ha q)) he
    (w := 1/2) (by constructor <;> norm_num)
  exact hgain.not_ge ((ht a b hab _ (by constructor <;> norm_num)).trans (hb t))

private theorem exists_large_risk_weight (D : Demand) (b : Quantile) (hb : b.1 < 1) :
    ∃ H : ℝ, 0 < H ∧ ∀ t : Quantile, (∀ u : Quantile, D.postedObjective H u ≤ D.postedObjective H t) → b < t := by
  obtain ⟨x, hbx, hx⟩ := exists_between hb
  let c : Quantile := ⟨x, b.property.1.trans hbx.le, hx.le⟩
  have hc : c.1 < 1 := hx
  have hP := D.value_pos_of_lt_one hc
  let H := 1 / (2*(1-c.1)*D.value c)
  have hcs : 0 < 1 - c.1 := sub_pos.mpr hc
  have hp : 0 < 2*(1-c.1)*D.value c := mul_pos (mul_pos (by norm_num) hcs) hP
  have hH : 0 < H := one_div_pos.mpr hp
  have hid : H * (2*(1-c.1)*D.value c) = 1 := div_mul_cancel₀ _ hp.ne'
  have square (t : Quantile) :
      4*(1-t.1)*H*D.postedObjective H t = t.1 - t.1*(1-H*(2*(1-t.1)*D.value t))^2 := by
    rw [postedObjective_eq]
    unfold Demand.revenue
    ring
  have eqc : 4*(1-c.1)*H*D.postedObjective H c = c.1 := by simp [square, hid]
  have hc0 : 0 < c.1 := b.property.1.trans_lt hbx
  have hscore : 0 < D.postedObjective H c := pos_of_mul_pos_right (eqc ▸ hc0) (mul_nonneg (mul_nonneg (by norm_num) hcs.le) hH.le)
  refine ⟨H, hH, fun t ht => ?_⟩
  by_contra! htb
  have htc : t.1 < c.1 := lt_of_le_of_lt htb hbx
  have bound : 4*(1-t.1)*H*D.postedObjective H t ≤ t.1 := by
    rw [square]
    exact sub_le_self _ (mul_nonneg t.property.1 (sq_nonneg _))
  have hmul : 4*(1-c.1)*H*D.postedObjective H c ≤ 4*(1-t.1)*H*D.postedObjective H t := by
    apply mul_le_mul _ (ht c) hscore.le (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr t.property.2)) hH.le)
    gcongr
  exact htc.not_ge (eqc ▸ hmul.trans bound)

/-- Optimality against only two-cutoff schedules is sufficient to cover the whole interior tail. -/
theorem postedMV_covers_tail (D : Demand)
    (hdom : ∀ lam : ℝ, 0 < lam → ∃ t, DominatesTwoCutoffsMV D lam t)
    (b : Quantile) (hb : D.monopolyQuantile < b) (hb1 : b.1 < 1) :
    ∃ lam : ℝ, 0 < lam ∧ DominatesTwoCutoffsMV D lam b := by
  obtain ⟨H, hH, hlarge⟩ := exists_large_risk_weight D b hb1
  have start (t : Quantile) (ht : ∀ u : Quantile, D.postedObjective 0 u ≤ D.postedObjective 0 t) : t < b := by
    refine (D.monopolyQuantile_spec.2 t ?_).trans_lt hb
    simpa [Demand.IsMonopoly, postedObjective_eq] using ht
  obtain ⟨lam, hl, a, c, hab, hbc, ha, hc⟩ := exists_maximizers_across_cutoff
    (fun k (q : Quantile) => D.postedObjective k q) D.continuous_postedObjective b H hH start hlarge
  obtain ⟨t, ht⟩ := hdom lam hl
  have he := postedMV_maximizers_eq_of_le hl ht (hab.trans hbc) ha hc
  have hab' := le_antisymm hab (hbc.trans he.ge)
  rw [hab'] at ha
  exact ⟨lam, hl, fun u v huv w hw => (ht u v huv w hw).trans (ha t)⟩

end MV
