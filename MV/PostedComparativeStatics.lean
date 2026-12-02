import MV.PostedUniqueness

/-! # Strict cutoff and price comparative statics (Corollary 9)

Every positive-weight best post is strictly to the right of the monopoly
cutoff. At two different positive weights the same interior post cannot
satisfy both first-order conditions. Under tail concavity the resulting
cutoff path visits every interior post-monopoly quantile.
-/

noncomputable section

open Set Filter Topology

namespace MV

theorem monopoly_lt_posted_maximizer (D : Demand) {lam : ℝ} (hl : 0 < lam) {b : Quantile}
    (hb : ∀ q : Quantile, D.postedObjective lam q ≤ D.postedObjective lam b) :
    D.monopolyQuantile < b ∧ b.1 < 1 := by
  obtain ⟨q, hq⟩ := exists_positive_postedObjective D hl
  have hpos := hq.trans_le (hb q)
  have hin := interior_of_postedObjective_pos hpos
  refine ⟨?_, hin.2⟩
  rcases lt_trichotomy D.monopolyQuantile b with h | he | h
  · exact h
  · have hR : IsMaxOn D.revenue (Icc 0 1) b := fun t ht => he ▸ D.monopolyQuantile_spec.1 ⟨t, ht⟩
    have hzero := (hR.isLocalMax (Icc_mem_nhds hin.1 hin.2)).hasDerivAt_eq_zero
      (D.hasDerivAt_revenue hin).differentiableAt.hasDerivAt
    have hs := postedMV_stationary hin hb
    rw [hzero, mul_zero, zero_add] at hs
    exact False.elim ((mul_pos hl (sq_pos_of_pos (D.value_pos_of_lt_one hin.2))).ne' hs)
  · exact False.elim ((revenue_order_of_shorter_post_ge hl h hpos (hb _)).not_ge (D.monopolyQuantile_spec.1 b))

private theorem same_post_cannot_maximize_twice (D : Demand) {k l : ℝ} (hk : 0 < k) (hkl : k < l)
    {b : Quantile} (h₁ : ∀ t : Quantile, D.postedObjective k t ≤ D.postedObjective k b)
    (h₂ : ∀ t : Quantile, D.postedObjective l t ≤ D.postedObjective l b) : False := by
  obtain ⟨q, hq⟩ := exists_positive_postedObjective D hk
  have hin := interior_of_postedObjective_pos (hq.trans_le (h₁ q))
  have e₁ := postedMV_stationary hin h₁
  have e₂ := postedMV_stationary hin h₂
  have he : (l-k)*deriv D.revenue b = 0 := by
    linarith only [congrArg (l * ·) e₁, congrArg (k * ·) e₂]
  rw [(mul_eq_zero.mp he).resolve_left (sub_pos.mpr hkl).ne', mul_zero, zero_add] at e₁
  exact (mul_pos hk (sq_pos_of_pos (D.value_pos_of_lt_one hin.2))).ne' e₁

/-- Strict ordering holds even for arbitrary choices in the scalar posted class. -/
theorem posted_maximizers_strictly_ordered (D : Demand) {k l : ℝ} (hk : 0 < k) (hkl : k < l)
    {a b : Quantile} (ha : ∀ q : Quantile, D.postedObjective k q ≤ D.postedObjective k a)
    (hb : ∀ q : Quantile, D.postedObjective l q ≤ D.postedObjective l b) : a < b := by
  let z (q : Quantile) := (posted D q).moments .onAllocation
  have hopt {s : ℝ} {u : Quantile} (h : ∀ q : Quantile, D.postedObjective s q ≤ D.postedObjective s u) :
      OptimalAt univ z s u := ⟨mem_univ _, fun t _ => by simpa only [z, posted_payoff_eq_objective] using h t⟩
  have hr := (optimizer_tradeoff hk.le hkl (hopt ha) (hopt hb)).2.2.2
  change ((posted D b).moments .onAllocation).mean ≤ ((posted D a).moments .onAllocation).mean at hr
  rw [posted_mean, posted_mean] at hr
  rcases lt_trichotomy a b with h | he | h
  · exact h
  · exact False.elim (same_post_cannot_maximize_twice D hk hkl ha (he ▸ hb))
  · obtain ⟨q, hq⟩ := exists_positive_postedObjective D (hk.trans hkl)
    exact False.elim ((revenue_order_of_shorter_post_ge (hk.trans hkl) h (hq.trans_le (hb q)) (hb a)).not_ge hr)

theorem Demand.bestPostedCutoff_strictMono (D : Demand) : StrictMonoOn D.bestPostedCutoff (Ioi (0 : ℝ)) :=
  fun k hk l _ hkl => posted_maximizers_strictly_ordered D hk hkl (D.bestPostedCutoff_spec k) (D.bestPostedCutoff_spec l)

theorem Demand.bestPostedPrice_strictAnti (D : Demand) :
    StrictAntiOn (fun k => D.value (D.bestPostedCutoff k)) (Ioi (0 : ℝ)) :=
  fun _ hk _ hl hkl => D.strictAntiOn (D.bestPostedCutoff _).property (D.bestPostedCutoff _).property
    (D.bestPostedCutoff_strictMono hk hl hkl)

theorem posted_truthful_utility (D : Demand) (b q : Quantile) :
    (posted D b).utility D q q = max (D.value q-D.value b) 0 := by
  by_cases h : q.1 < b.1
  · simp [Schedule.utility, posted, h, max_eq_left (sub_nonneg.mpr (D.strictAntiOn q.property b.property h).le)]
  · have hv := D.strictAntiOn.antitoneOn b.property q.property (le_of_not_gt h)
    simp [Schedule.utility, posted, h, max_eq_right (sub_nonpos.mpr hv)]

/-- Each buyer's allocation probability and interim utility weakly increase along the canonical posted path. -/
theorem bestPosted_buyer_monotone (D : Demand) (q : Quantile) :
    MonotoneOn (fun k => (posted D (D.bestPostedCutoff k)).allocation q) (Ioi (0 : ℝ)) ∧
    MonotoneOn (fun k => (posted D (D.bestPostedCutoff k)).utility D q q) (Ioi (0 : ℝ)) := by
  constructor
  · intro k hk l hl hkl
    have hcut := D.bestPostedCutoff_strictMono.monotoneOn hk hl hkl
    by_cases h : q.1 < (D.bestPostedCutoff k).1
    · simp [posted, h, lt_of_lt_of_le h (show (D.bestPostedCutoff k).1 ≤ (D.bestPostedCutoff l).1 from hcut)]
    · by_cases h' : q.1 < (D.bestPostedCutoff l).1 <;> simp [posted, h, h']
  · intro k hk l hl hkl
    simp only [posted_truthful_utility]
    exact max_le_max_right _ (sub_le_sub_left (D.bestPostedPrice_strictAnti.antitoneOn hk hl hkl) _)

private theorem bestPosted_hits_tail (D : Demand) (hc : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue)
    {x : ℝ} (hx : x ∈ Ioo D.monopolyQuantile.1 1) :
    ∃ k : ℝ, 0 < k ∧ (D.bestPostedCutoff k).1 = x := by
  let b : Quantile := ⟨x, D.monopolyQuantile.property.1.trans hx.1.le, hx.2.le⟩
  obtain ⟨k, hk, hd⟩ := postedMV_covers_tail D
    (fun l hl => ⟨_, dominatesTwoCutoffsMV_of_optimal (D.bestPostedCutoff_optimal hc hl)⟩) b hx.1 hx.2
  exact ⟨k, hk, congrArg Subtype.val (eq_bestPostedCutoff_of_dominance D hk hd).symm⟩

/-- Both cutoff limits in Corollary 9. No uniqueness of the risk-neutral monopoly post is assumed. -/
theorem bestPosted_cutoff_limits (D : Demand) (hc : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue) :
    Tendsto (fun k => (D.bestPostedCutoff k).1) (𝓝[>] (0 : ℝ)) (𝓝 D.monopolyQuantile.1) ∧
    Tendsto (fun k => (D.bestPostedCutoff k).1) atTop (𝓝 1) := by
  have hr : D.monopolyQuantile.1 < 1 :=
    lt_trans (show D.monopolyQuantile.1 < (D.bestPostedCutoff 1).1 from
      (monopoly_lt_posted_maximizer D zero_lt_one (D.bestPostedCutoff_spec 1)).1)
      (monopoly_lt_posted_maximizer D zero_lt_one (D.bestPostedCutoff_spec 1)).2
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro x hx
      filter_upwards [self_mem_nhdsWithin] with k hk
      exact hx.trans (show D.monopolyQuantile.1 < (D.bestPostedCutoff k).1 from
        (monopoly_lt_posted_maximizer D hk (D.bestPostedCutoff_spec k)).1)
    · intro x hx
      obtain ⟨c, hrc, hcx⟩ := exists_between (lt_min hx hr)
      obtain ⟨l, hl, he⟩ := bestPosted_hits_tail D hc ⟨hrc, hcx.trans_le (min_le_right _ _)⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl)] with k hk hkl
      exact (show (D.bestPostedCutoff k).1 < (D.bestPostedCutoff l).1 from
        D.bestPostedCutoff_strictMono hk hl hkl).trans (he ▸ hcx.trans_le (min_le_left _ _))
  · apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨c, hxc, hc1⟩ := exists_between (max_lt hx hr)
      obtain ⟨l, hl, he⟩ := bestPosted_hits_tail D hc ⟨(le_max_right _ _).trans_lt hxc, hc1⟩
      filter_upwards [eventually_gt_atTop l] with k hkl
      exact (show x < (D.bestPostedCutoff l).1 from he ▸ (le_max_left _ _).trans_lt hxc).trans
        (show (D.bestPostedCutoff l).1 < (D.bestPostedCutoff k).1 from
          D.bestPostedCutoff_strictMono hl (hl.trans hkl) hkl)
    · intro x hx
      exact .of_forall fun k => (D.bestPostedCutoff k).property.2.trans_lt hx

theorem bestPosted_price_limits (D : Demand) (hc : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue) :
    Tendsto (fun k => D.value (D.bestPostedCutoff k)) (𝓝[>] (0 : ℝ)) (𝓝 (D.value D.monopolyQuantile)) ∧
    Tendsto (fun k => D.value (D.bestPostedCutoff k)) atTop (𝓝 0) := by
  have he := bestPosted_cutoff_limits D hc
  have hmem (l : Filter ℝ) : ∀ᶠ k in l, (D.bestPostedCutoff k).1 ∈ Icc 0 1 := .of_forall fun k => (D.bestPostedCutoff k).property
  constructor
  · exact (D.continuousOn D.monopolyQuantile.1 D.monopolyQuantile.property).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨he.1, hmem _⟩)
  · rw [← D.bottom]
    exact (D.continuousOn 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨he.2, hmem _⟩)

end MV
