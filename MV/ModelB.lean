import MV.Cutoffs
import Mathlib.Tactic.Linarith

/-! # Posted-price dominance under allocation-contingent payments

The results in this file quantify over every cutoff law in equation (3), including
nonatomic measures. `MV.PostedOptimality` uses the converse representation to
compare the posted price with every feasible schedule.
-/

noncomputable section

open Set MeasureTheory

namespace MV

variable {D : Demand} {m : Schedule}

private theorem secondAt_bounds (h : Feasible D m) (q : Quantile) :
    0 ≤ PayRule.onAllocation.secondAt m q ∧
    PayRule.onAllocation.secondAt m q ≤ D.value 0 ^ 2 := by
  have hx := h.allocation_mem q
  have hp := h.payment_nonneg q
  have hv : D.value q ≤ D.value 0 :=
    D.strictAntiOn.antitoneOn ⟨le_rfl, zero_le_one⟩ q.property q.property.1
  have hpv : m.payment q ≤ D.value 0 := calc
    m.payment q ≤ D.value q * m.allocation q := h.payment_le q
    _ ≤ D.value q * 1 := mul_le_mul_of_nonneg_left hx.2 (D.value_nonneg q)
    _ ≤ D.value 0 := by simpa using hv
  refine ⟨div_nonneg (sq_nonneg _) hx.1, ?_⟩
  rcases hx.1.eq_or_lt with heq | hpos
  · simp [PayRule.secondAt, ← heq, sq_nonneg]
  · have hr := (h.conditionalPrice_le q hpos).trans hv
    rw [PayRule.secondAt, pow_two, mul_div_assoc, pow_two]
    exact mul_le_mul hpv hr (div_nonneg hp hx.1) D.top_pos.le

theorem Feasible.contingent_second_integrable (h : Feasible D m)
    (hx : Integrable m.allocation quantileMeasure) (hp : Integrable m.payment quantileMeasure) :
    Integrable (PayRule.onAllocation.secondAt m) quantileMeasure := by
  apply (integrable_const (D.value 0 ^ 2)).mono'
  · exact ((hp.aemeasurable.pow_const 2).div hx.aemeasurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
    obtain ⟨hn, hb⟩ := secondAt_bounds h (⟨q, hq⟩ : Quantile)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb

/-- Integrated supporting lines for the perspective `p²/x`. Also valid at zero allocation. -/
theorem second_moment_support (h : Feasible D m)
    (hx : Integrable m.allocation quantileMeasure) (hp : Integrable m.payment quantileMeasure)
    (z : ℝ) :
    2 * z * (m.moments .onAllocation).mean - z ^ 2 * m.tradeProbability ≤
      (m.moments .onAllocation).second := by
  have hpoint (q : Quantile) : 2 * z * m.payment q - z ^ 2 * m.allocation q ≤
      PayRule.onAllocation.secondAt m q := by
    rcases (h.allocation_mem q).1.eq_or_lt with hz | hpos
    · simp [PayRule.secondAt, ← hz, h.payment_zero_of_no_allocation q hz.symm]
    · apply (le_div_iff₀ hpos).2
      nlinarith only [sq_nonneg (m.payment q - z * m.allocation q)]
  have hi := integral_mono_ae ((hp.const_mul (2 * z)).sub (hx.const_mul (z ^ 2)))
    (h.contingent_second_integrable hx hp) ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono
      (fun q hq => hpoint ⟨q, hq⟩))
  simpa only [Pi.sub_apply, integral_sub (hp.const_mul (2 * z)) (hx.const_mul (z ^ 2)),
    integral_const_mul, Schedule.moments, Schedule.tradeProbability] using hi

/-- The positive-trade inequality in Lemma 1, obtained at the best supporting slope. -/
theorem second_moment_ge_mean_sq_div_trade (h : Feasible D m)
    (hx : Integrable m.allocation quantileMeasure) (hp : Integrable m.payment quantileMeasure)
    (hA : 0 < m.tradeProbability) :
    (m.moments .onAllocation).mean ^ 2 / m.tradeProbability ≤ (m.moments .onAllocation).second := by
  have bound := second_moment_support h hx hp ((m.moments .onAllocation).mean / m.tradeProbability)
  convert bound using 1
  field_simp
  ring

/-- Matching the mean and selling at least as often suffices to reduce realized variance. -/
theorem posted_dominates_of_matching_mean (h : Feasible D m)
    (hx : Integrable m.allocation quantileMeasure) (hp : Integrable m.payment quantileMeasure)
    (b : Quantile) (hA : m.tradeProbability ≤ b.1)
    (hmean : D.revenue b = (m.moments .onAllocation).mean) {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.moments .onAllocation).payoff lam ≤ ((posted D b).moments .onAllocation).payoff lam := by
  have hs := second_moment_support h hx hp (D.value b)
  rw [← hmean, Demand.revenue] at hs
  have hsecond : ((posted D b).moments .onAllocation).second ≤ (m.moments .onAllocation).second := by
    rw [posted_second]
    nlinarith only [hs, mul_nonneg (sq_nonneg (D.value b)) (sub_nonneg.mpr hA)]
  unfold Moments.payoff Moments.variance
  rw [posted_mean, hmean]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hsecond _) hlam) _

/-- The sufficiency direction of the posted-price boundary in the cutoff representation. -/
theorem tail_posted_optimal_for_mixtures (D : Demand) (r : Quantile)
    (hleft : ∀ t : Quantile, t ≤ r → D.revenue t ≤ D.revenue r)
    (htail : ConcaveOn ℝ (Icc r.1 1) D.revenue) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ t : Quantile, ∀ ν : CutoffLaw, ((mixture D ν).moments .onAllocation).payoff lam ≤
      ((posted D t).moments .onAllocation).payoff lam := by
  let g (t : ℝ) := D.revenue t - lam * (t * (1 - t) * D.value t ^ 2)
  have hg : ContinuousOn g (Icc 0 1) :=
    D.continuousOn_revenue.sub (continuousOn_const.mul
      ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (D.continuousOn.pow 2)))
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg
  refine ⟨⟨t, ht⟩, fun ν => ?_⟩
  obtain ⟨b, hA, hmean⟩ := mixture_matching_cutoff D ν r hleft htail
  refine (posted_dominates_of_matching_mean (mixture_feasible D ν) (mixture_allocation_integrable D ν)
    (mixture_payment_integrable D ν) b hA hmean hlam).trans ?_
  rw [posted_payoff, posted_payoff]
  exact hmax b.property

/-- Theorem 4 on the canonical domain of equation (3), for every nonnegative risk weight. -/
theorem regular_posted_optimal_for_mixtures (D : Demand)
    (hR : D.Regular) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ t : Quantile, ∀ ν : CutoffLaw, ((mixture D ν).moments .onAllocation).payoff lam ≤
      ((posted D t).moments .onAllocation).payoff lam := by
  apply tail_posted_optimal_for_mixtures D ⟨0, le_rfl, zero_le_one⟩ _
    (D.concaveOn_revenue_of_regular hR) hlam
  intro t ht
  have heq : t.1 = 0 := le_antisymm ht t.property.1
  simp [heq]

end MV
