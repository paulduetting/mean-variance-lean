import MV.MeanVariancePosted
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The left supporting tangent at an optimal Model B post

Scalar stationarity and positive posted payoff imply that the coefficient
`1 - 2 λ (1-b) v(b)` is positive. A deviation toward a shorter cutoff then
bounds revenue by the tangent at the optimal post.
-/

noncomputable section

open Set

namespace MV

theorem Demand.hasDerivAt_postedObjective (D : Demand) (lam : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (D.postedObjective lam)
      ((1 - 2*lam*(1-x)*D.value x) * deriv D.revenue x + lam * (D.value x)^2) x := by
  have hv := (D.differentiableAt_value hx).hasDerivAt
  have hr := D.hasDerivAt_revenue hx
  have hfun : D.postedObjective lam = fun t => D.revenue t - lam*(t*(1-t)*(D.value t)^2) :=
    funext (postedObjective_eq D lam)
  rw [hfun, hr.deriv]
  convert hr.sub ((((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).mul (hv.pow 2)).const_mul lam) using 1
  simp
  ring

/-- The posted first-order condition at an interior best post. -/
theorem postedMV_stationary {D : Demand} {lam : ℝ} {b : Quantile} (hb : b.1 ∈ Ioo (0 : ℝ) 1)
    (hbest : ∀ t : Quantile, D.postedObjective lam t ≤ D.postedObjective lam b) :
    (1 - 2*lam*(1-b.1)*D.value b) * deriv D.revenue b + lam * (D.value b)^2 = 0 := by
  have hmax : IsMaxOn (D.postedObjective lam) (Icc 0 1) b := fun q hq => hbest ⟨q, hq⟩
  exact (hmax.isLocalMax (Icc_mem_nhds hb.1 hb.2)).hasDerivAt_eq_zero (D.hasDerivAt_postedObjective lam hb)

theorem postedMV_tangent_coefficient_pos {D : Demand} {lam : ℝ} (hl : 0 < lam) {b : Quantile}
    (hbest : ∀ t : Quantile, D.postedObjective lam t ≤ D.postedObjective lam b) :
    0 < 1 - 2*lam*(1-b.1)*D.value b := by
  obtain ⟨q, hq⟩ := exists_positive_postedObjective D hl
  have hpos := hq.trans_le (hbest q)
  have hb := interior_of_postedObjective_pos hpos
  have hP := D.value_pos_of_lt_one hb.2
  rw [postedObjective_factor] at hpos
  have hf := pos_of_mul_pos_right hpos (mul_nonneg b.property.1 hP.le)
  have hstat := postedMV_stationary hb hbest
  rw [(D.hasDerivAt_revenue hb).deriv] at hstat
  by_contra! hco
  have hterm := mul_nonneg_of_nonpos_of_nonpos hco (mul_nonpos_of_nonneg_of_nonpos b.property.1 (D.deriv_neg _ hb).le)
  linarith only [hstat, hterm, mul_pos hP hf, mul_nonneg (mul_nonneg hl.le b.property.1) (sq_nonneg (D.value b))]

private theorem postedMV_directional_bound {D : Demand} {lam : ℝ} {a b : Quantile} (hab : a ≤ b)
    (hdom : DominatesTwoCutoffsMV D lam b) :
    (1-2*lam*(1-b.1)*D.value b) * (D.revenue a-D.revenue b) + lam*(D.value b)^2*(a.1-b.1) ≤ 0 := by
  let B := a.1 * (D.value a-D.value b)^2 - (D.revenue a-D.revenue b)^2
  let slope (w : ℝ) := D.postedObjective lam a - D.postedObjective lam b + lam*(1-w)*B
  have steps : Ioc (0 : ℝ) 1 ⊆ {w | slope w ≤ 0} := by
    intro w hw
    have h := hdom a b hab w ⟨hw.1.le, hw.2⟩
    rw [twoCutoff_payoff D a b hab] at h
    change D.postedObjective lam a - D.postedObjective lam b + lam*(1-w)*B ≤ 0
    apply (mul_le_mul_iff_right₀ hw.1).mp
    dsimp only [B]
    linarith only [h]
  have hc : Continuous slope := by dsimp only [slope]; fun_prop
  have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by rw [closure_Ioc zero_ne_one]; simp
  have hh : slope 0 ≤ 0 := (closure_minimal steps (isClosed_le hc continuous_const)) h0
  dsimp only [slope, B] at hh
  rw [postedObjective_eq, postedObjective_eq] at hh
  unfold Demand.revenue at hh ⊢
  linarith only [hh]

/-- Inequality (B:lefttangent) for every shorter cutoff, including the zero cutoff. -/
theorem left_tangent_of_postedMV {D : Demand} {lam : ℝ} (hl : 0 < lam) {a b : Quantile} (hab : a ≤ b)
    (hdom : DominatesTwoCutoffsMV D lam b) :
    D.revenue a ≤ D.revenue b + deriv D.revenue b * (a.1 - b.1) := by
  obtain ⟨q, hq⟩ := exists_positive_postedObjective D hl
  have hb := interior_of_postedObjective_pos (hq.trans_le (hdom.posted_le q))
  have hstat := postedMV_stationary hb hdom.posted_le
  have hco := postedMV_tangent_coefficient_pos hl hdom.posted_le
  apply (mul_le_mul_iff_right₀ hco).mp
  linarith only [postedMV_directional_bound hab hdom, congrArg (· * (a.1-b.1)) hstat]

/-- Dominance for all positive risk weights, even over just two-cutoff schedules,
forces tail concavity at the rightmost monopoly quantile. -/
theorem tail_concave_of_twoCutoff_dominance (D : Demand)
    (h : ∀ lam : ℝ, 0 < lam → ∃ t, DominatesTwoCutoffsMV D lam t) :
    ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue := by
  apply concaveOn_tail_of_left_tangents
  intro y hy x hx
  let b : Quantile := ⟨y, D.monopolyQuantile.property.1.trans hy.1.le, hy.2.le⟩
  let a : Quantile := ⟨x, D.monopolyQuantile.property.1.trans hx.1, hx.2.trans hy.2.le⟩
  obtain ⟨lam, hl, hbest⟩ := postedMV_covers_tail D h b hy.1 hy.2
  exact left_tangent_of_postedMV (a := a) hl hx.2 hbest

end MV
