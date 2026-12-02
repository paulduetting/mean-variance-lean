import MV.FractionalPosted

/-! # Proposition 4: the expected-utility boundary

A left perturbation of an optimal post gives an upper supporting tangent for the
revenue curve. The converse uses only the fractional utilities and two-cutoff
schedules. The forward comparison allows every admissible utility and every
feasible schedule with arbitrary conditional transfer laws.
-/

noncomputable section

open Set

namespace MV

private theorem fractionalPosted_revenue_deriv {D : Demand} {k : ℝ} (hk : 0 < k)
    {b : Quantile} (hb : b.1 ∈ Ioo (0 : ℝ) 1) (hdom : DominatesTwoCutoffs D (fractionalUtility k) b) :
    deriv D.revenue b = -k * (D.value b) ^ 2 := by
  let f (q : ℝ) := q * fractionalUtility k (D.value q)
  have hmax : IsMaxOn f (Icc 0 1) b := by
    intro q hq
    exact (fractionalPostedScore_eq_eu D k ⟨q, hq⟩).le.trans
      ((hdom.posted_le ⟨q, hq⟩).trans (fractionalPostedScore_eq_eu D k b).ge)
  have hd := (D.differentiableAt_value hb).hasDerivAt
  have hf := (hasDerivAt_id b.1).mul ((hasDerivAt_fractionalUtility hk.le (D.value_nonneg b)).comp b.1 hd)
  have he := (hmax.isLocalMax (Icc_mem_nhds hb.1 hb.2)).hasDerivAt_eq_zero hf
  change 1 * (D.value b / (1 + k * D.value b)) + b.1 * (1 / (1 + k * D.value b)^2 * deriv D.value b) = 0 at he
  field_simp [(fractionalUtility_den_pos hk.le (D.value_nonneg b)).ne'] at he
  have hden : 0 < 1 + D.value b * k := by rw [mul_comm (D.value b)]; exact fractionalUtility_den_pos hk.le (D.value_nonneg b)
  have hnum := (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ hden.ne')
  rw [(D.hasDerivAt_revenue hb).deriv]
  linarith only [hnum]

/-- A deviation toward the shorter cutoff, taken at vanishing weight. -/
private theorem fractionalPosted_marginal_bound {D : Demand} {k : ℝ} (hk : 0 < k)
    {a b : Quantile} (hab : a ≤ b) (hdom : DominatesTwoCutoffs D (fractionalUtility k) b) :
    a.1 * (D.value a - D.value b) ≤ (b.1 - a.1) * D.value b * (1 + k * D.value b) := by
  let P := D.value b
  let Δ := D.value a - P
  have hP : 0 ≤ P := D.value_nonneg b
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (D.strictAntiOn.antitoneOn a.property b.property hab)
  let bound (w : ℝ) := (b.1 - a.1) * P * (1 + k * (P + w * Δ))
  have steps : Ioc (0 : ℝ) 1 ⊆ {w | a.1 * Δ ≤ bound w} := by
    intro w hw
    have hwpos : 0 < w := hw.1
    have hnew : 0 ≤ P + w * Δ := add_nonneg hP (mul_nonneg hwpos.le hΔ)
    have hu := hdom a b hab w ⟨hwpos.le, hw.2⟩
    rw [twoCutoff_expectedUtility D a b hab, posted_expectedUtilityB] at hu
    simp only [fractionalUtility_zero, sub_zero, zero_add] at hu
    have hprice : (1 - w) * D.value b + w * D.value a = P + w * Δ := by dsimp [P, Δ]; ring
    rw [hprice] at hu
    have hdiff : a.1 * (fractionalUtility k (P + w * Δ) - fractionalUtility k P) ≤
        w * (b.1 - a.1) * fractionalUtility k P := by
      change _ ≤ b.1 * fractionalUtility k P at hu
      linarith only [hu]
    rw [fractionalUtility_sub hk.le hP hnew] at hdiff
    change _ ≤ w * (b.1 - a.1) * (P / (1 + k * P)) at hdiff
    have hden := fractionalUtility_den_pos hk.le hP
    have hden' := fractionalUtility_den_pos hk.le hnew
    field_simp [hden, hden'] at hdiff
    change a.1 * Δ ≤ (b.1 - a.1) * P * (1 + k * (P + w * Δ))
    apply (mul_le_mul_iff_right₀ hwpos).mp
    linarith only [hdiff]
  have hc : Continuous bound := by dsimp [bound]; fun_prop
  have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by rw [closure_Ioc zero_ne_one]; simp
  have hh := (closure_minimal steps (isClosed_le continuous_const hc)) h0
  simpa [bound, P, Δ] using hh

/-- The restricted family of comparisons already forces post-monopoly concavity. -/
theorem tail_concave_of_fractional_twoCutoffs (D : Demand)
    (hdom : ∀ k : ℝ, 0 < k → ∃ t, DominatesTwoCutoffs D (fractionalUtility k) t) :
    ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue := by
  apply concaveOn_tail_of_left_tangents
  intro y hy x hx
  let b : Quantile := ⟨y, D.monopolyQuantile.property.1.trans hy.1.le, hy.2.le⟩
  let a : Quantile := ⟨x, D.monopolyQuantile.property.1.trans hx.1, hx.2.trans hy.2.le⟩
  obtain ⟨k, hk, hbest⟩ := fractionalPosted_covers_tail D hdom b hy.1 hy.2
  have hm := fractionalPosted_marginal_bound (a := a) (b := b) hk hx.2 hbest
  have hd := fractionalPosted_revenue_deriv hk (show b.1 ∈ Ioo (0 : ℝ) 1 from
    ⟨D.monopolyQuantile.property.1.trans_lt hy.1, hy.2⟩) hbest
  change deriv D.revenue y = _ at hd
  rw [hd]
  change x * (D.value x - D.value y) ≤ (y - x) * D.value y * (1 + k * D.value y) at hm
  change x * D.value x ≤ y * D.value y + -k * (D.value y)^2 * (x - y)
  linarith only [hm]

/-- A single feasible two-cutoff schedule strictly beats all posted prices for one
smooth, strictly concave utility when the revenue tail is nonconcave. -/
theorem exists_twoCutoff_eu_gain_of_not_tail_concave (D : Demand)
    (hbad : ¬ ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue) :
    ∃ k : ℝ, 0 < k ∧ ∃ a b : Quantile, a < b ∧ ∃ w ∈ Ioo (0 : ℝ) 1,
      Feasible D (twoCutoff D a b w) ∧ ∀ t : Quantile,
        (posted D t).expectedUtilityB (fractionalUtility k) <
          (twoCutoff D a b w).expectedUtilityB (fractionalUtility k) := by
  have hh : ¬ ∀ k : ℝ, 0 < k → ∃ t, DominatesTwoCutoffs D (fractionalUtility k) t :=
    fun h => hbad (tail_concave_of_fractional_twoCutoffs D h)
  push Not at hh
  obtain ⟨k, hk, hfail⟩ := hh
  obtain ⟨t, hbest⟩ := fractionalPostedScore_attained D hk.le
  have hn := hfail t
  unfold DominatesTwoCutoffs at hn
  push Not at hn
  obtain ⟨a, b, hab, w, hw, hgain⟩ := hn
  have hall (u : Quantile) : (posted D u).expectedUtilityB (fractionalUtility k) <
      (twoCutoff D a b w).expectedUtilityB (fractionalUtility k) := by
    have hle := hbest u
    rw [fractionalPostedScore_eq_eu, fractionalPostedScore_eq_eu] at hle
    exact hle.trans_lt hgain
  have hlt : a < b := lt_of_le_of_ne hab (fun e => by have h := hall a; simp [← e] at h)
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 (fun e => by have h := hall b; simp [← e] at h)
  have hw1 : w < 1 := lt_of_le_of_ne hw.2 (fun e => by have h := hall a; simp [e] at h)
  exact ⟨k, hk, a, b, hlt, w, ⟨hw0, hw1⟩, twoCutoff_feasible D a b hw, hall⟩

/-- Proposition 4 over Section 2's inverse-demand primitives. The maximizing posted
price may depend on the utility. All interim IC/IR schedules and conditional laws compete. -/
theorem posted_eu_iff_tail_concave (D : Demand) :
    (∀ U : ℝ → ℝ, AdmissibleUtility U → ∃ t : Quantile, ExPostIR D (posted D t) ∧
      ∀ m : Schedule, Feasible D m → ∀ K : ConditionalTransfers m,
        K.expectedUtility U ≤ (postedTransfers D t).expectedUtility U) ↔
      ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue := by
  refine ⟨fun h => tail_concave_of_fractional_twoCutoffs D (fun k hk => ?_),
    tail_posted_eu_optimal_with_random_transfers D⟩
  obtain ⟨t, _, hopt⟩ := h (fractionalUtility k) (fractionalUtility_admissible hk)
  refine ⟨t, fun a b _ w hw => ?_⟩
  have hm := twoCutoff_feasible D a b hw
  simpa only [hm.deterministicTransfers_expectedUtility, postedTransfers_expectedUtility] using
    hopt _ hm hm.deterministicTransfers

end MV
