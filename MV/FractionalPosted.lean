import MV.FractionalUtility
import MV.TailGeometry
import MV.TwoCutoffs

/-! # Optimal cutoffs for the fractional utility family

When a posted price dominates every feasible two-cutoff comparison, strict concavity
rules out ties between posted maximizers. Varying the utility parameter then realizes
each interior post-monopoly quantile as the optimal cutoff.
-/

noncomputable section

open Set Function

namespace MV

/-- The challenger charges the interim conditional mean on sale. -/
def DominatesTwoCutoffs (D : Demand) (U : ℝ → ℝ) (t : Quantile) : Prop :=
  ∀ a b : Quantile, a ≤ b → ∀ w ∈ Icc (0 : ℝ) 1,
    (twoCutoff D a b w).expectedUtilityB U ≤ (posted D t).expectedUtilityB U

def fractionalPostedScore (D : Demand) (k : ℝ) (q : Quantile) : ℝ :=
  q.1 * fractionalUtility k (D.value q)

theorem fractionalPostedScore_eq_eu (D : Demand) (k : ℝ) (q : Quantile) :
    fractionalPostedScore D k q = (posted D q).expectedUtilityB (fractionalUtility k) := by
  simp [posted_expectedUtilityB, fractionalPostedScore]

private theorem continuous_fractionalPosted_clamped (D : Demand) :
    Continuous (uncurry (fun k : ℝ => fractionalPostedScore D (max k 0))) := by
  have hv := D.continuousOn.restrict.comp (continuous_snd : Continuous (Prod.snd : ℝ × Quantile → Quantile))
  exact (continuous_subtype_val.comp continuous_snd).mul
    (hv.div (continuous_const.add ((continuous_fst.max continuous_const).mul hv))
      (fun t => (fractionalUtility_den_pos (le_max_right t.1 0) (D.value_nonneg t.2)).ne'))

theorem fractionalPostedScore_attained (D : Demand) {k : ℝ} (hk : 0 ≤ k) :
    ∃ b : Quantile, ∀ t, fractionalPostedScore D k t ≤ fractionalPostedScore D k b := by
  have hc := (continuous_fractionalPosted_clamped D).comp (.prodMk_right k)
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set Quantile).Nonempty) hc.continuousOn
  exact ⟨b, fun t => by simpa only [comp_apply, uncurry_apply_pair, max_eq_left hk] using hb (mem_univ t)⟩

theorem DominatesTwoCutoffs.posted_le {D : Demand} {U : ℝ → ℝ} {t : Quantile}
    (ht : DominatesTwoCutoffs D U t) (q : Quantile) :
    (posted D q).expectedUtilityB U ≤ (posted D t).expectedUtilityB U := by
  simpa only [twoCutoff_zero] using
    ht q q le_rfl 0 ⟨le_rfl, zero_le_one⟩

private theorem fractionalPosted_unique {D : Demand} {k : ℝ} (hk : 0 < k)
    {t : Quantile} (ht : DominatesTwoCutoffs D (fractionalUtility k) t)
    {a c : Quantile} (hac : a ≤ c)
    (ha : ∀ q, fractionalPostedScore D k q ≤ fractionalPostedScore D k a)
    (hc : ∀ q, fractionalPostedScore D k q ≤ fractionalPostedScore D k c) : a = c := by
  by_contra hne
  have hlt : a < c := lt_of_le_of_ne hac hne
  let mid : Quantile := ⟨1/2, by constructor <;> norm_num⟩
  have hmid : 0 < fractionalPostedScore D k mid := by
    apply mul_pos (by norm_num [mid] : 0 < mid.1)
    exact div_pos (D.value_pos_of_lt_one (by norm_num [mid] : mid.1 < 1))
      (fractionalUtility_den_pos hk.le (D.value_nonneg mid))
  have hapos : 0 < a.1 := by
    apply lt_of_le_of_ne a.property.1
    intro hzero
    have bad := hmid.trans_le (ha mid)
    simp [fractionalPostedScore, ← hzero] at bad
  have hprice := D.strictAntiOn a.property c.property (show a.1 < c.1 from hlt)
  have hj := (fractionalUtility_strictConcave hk).2 (D.value_nonneg c) (D.value_nonneg a) hprice.ne
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul] at hj
  have hh := mul_lt_mul_of_pos_left hj hapos
  have hposted := hc t
  rw [fractionalPostedScore_eq_eu, fractionalPostedScore_eq_eu] at hposted
  have hmix := (ht a c hac (1/2) (by constructor <;> norm_num)).trans hposted
  rw [twoCutoff_expectedUtility D a c hac, posted_expectedUtilityB] at hmix
  simp only [fractionalUtility_zero, sub_zero, zero_add] at hmix
  norm_num only [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at hmix
  have he := le_antisymm (hc a) (ha c)
  unfold fractionalPostedScore at he
  nlinarith only [hh, he, hmix]

private theorem exists_large_fractional_parameter (D : Demand) (b : Quantile) (hb : b.1 < 1) :
    ∃ H : ℝ, 0 < H ∧ ∀ t : Quantile,
      (∀ u, fractionalPostedScore D H u ≤ fractionalPostedScore D H t) → b < t := by
  obtain ⟨x, hbx, hx⟩ := exists_between hb
  let c : Quantile := ⟨x, b.property.1.trans hbx.le, hx.le⟩
  have hbc : b.1 < c.1 := hbx
  have hprice : 0 < D.value c := D.value_pos_of_lt_one hx
  let H := (b.1 + 1) / ((c.1 - b.1) * D.value c)
  have hp : 0 < (c.1 - b.1) * D.value c := mul_pos (sub_pos.mpr hbc) hprice
  have hH : 0 < H := div_pos (by linarith [b.property.1]) hp
  have hHid : H * ((c.1 - b.1) * D.value c) = b.1 + 1 := div_mul_cancel₀ _ hp.ne'
  have hbound (q : Quantile) : H * fractionalPostedScore D H q ≤ q.1 := by
    unfold fractionalPostedScore fractionalUtility
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (fractionalUtility_den_pos hH.le (D.value_nonneg q))]
    nlinarith only [q.property.1]
  have hgain : b.1 < H * fractionalPostedScore D H c := by
    unfold fractionalPostedScore fractionalUtility
    rw [← mul_div_assoc, ← mul_div_assoc, lt_div_iff₀ (fractionalUtility_den_pos hH.le hprice.le)]
    linarith only [hHid]
  refine ⟨H, hH, fun t ht => ?_⟩
  exact hgain.trans_le ((mul_le_mul_of_nonneg_left (ht c) hH.le).trans (hbound t))

/-- Under posted dominance for the family, every interior cutoff after the rightmost
monopoly cutoff beats all two-cutoff schedules at some positive parameter. -/
theorem fractionalPosted_covers_tail (D : Demand)
    (hdom : ∀ k : ℝ, 0 < k → ∃ t, DominatesTwoCutoffs D (fractionalUtility k) t)
    (b : Quantile) (hb : D.monopolyQuantile < b) (hb1 : b.1 < 1) :
    ∃ k : ℝ, 0 < k ∧ DominatesTwoCutoffs D (fractionalUtility k) b := by
  obtain ⟨H, hH, hlarge⟩ := exists_large_fractional_parameter D b hb1
  let score (k : ℝ) := fractionalPostedScore D (max k 0)
  have start (t : Quantile) (ht : ∀ u, score 0 u ≤ score 0 t) : t < b := by
    apply lt_of_le_of_lt (D.monopolyQuantile_spec.2 t _) hb
    simpa [Demand.IsMonopoly, score, fractionalPostedScore, Demand.revenue] using ht
  have finish (t : Quantile) (ht : ∀ u, score H u ≤ score H t) : b < t :=
    hlarge t (by simpa only [score, max_eq_left hH.le] using ht)
  obtain ⟨k, hk, a, c, hab, hbc, ha, hc⟩ := exists_maximizers_across_cutoff score
    (continuous_fractionalPosted_clamped D) b H hH start finish
  simp only [score, max_eq_left hk.le] at ha hc
  obtain ⟨t, ht⟩ := hdom k hk
  have he := fractionalPosted_unique hk ht (hab.trans hbc) ha hc
  have hab' := le_antisymm hab (hbc.trans he.ge)
  rw [hab'] at ha
  refine ⟨k, hk, fun u v huv w hw => (ht u v huv w hw).trans ?_⟩
  simpa only [← fractionalPostedScore_eq_eu] using ha t

end MV
