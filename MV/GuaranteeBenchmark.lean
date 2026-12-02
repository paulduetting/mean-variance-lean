import MV.Guarantee
import MV.Representation
import MV.ModelB
import MV.ComparativeStatics

/-! # Applying the posted-price guarantee to feasible schedules

The two objective comparisons hold on the original mechanism class. To apply the
`3/16` bound it suffices to bound the actual fee paid by the highest buyer type.
Unused cutoff mass can be moved to free allocation without changing mean revenue.
-/

noncomputable section

open MeasureTheory Set

namespace MV

variable {D : Demand} {m : Schedule}

private theorem secondA_le_B (h : Feasible D m) (q : Quantile) :
    m.payment q ^ 2 ≤ PayRule.onAllocation.secondAt m q := by
  rcases (h.allocation_mem q).1.eq_or_lt with hz | hx
  · simp [PayRule.secondAt, h.payment_zero_of_no_allocation q hz.symm]
  · exact (le_div_iff₀ hx).2 (mul_le_of_le_one_right (sq_nonneg _) (h.allocation_mem q).2)

theorem Feasible.payment_sq_integrable (h : Feasible D m) :
    Integrable (fun q => m.payment q ^ 2) quantileMeasure := by
  apply (h.contingent_second_integrable h.allocation_integrable h.payment_integrable).mono_nonneg
    (h.payment_integrable.aemeasurable.pow_const 2).aestronglyMeasurable (.of_forall fun q => sq_nonneg _)
  exact (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq => secondA_le_B h ⟨q, hq⟩

/-- For any feasible schedule, Model A weakly improves on Model B at any nonnegative risk weight. -/
theorem Feasible.payoffB_le_A (h : Feasible D m) {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.moments .onAllocation).payoff lam ≤ (m.moments .unconditional).payoff lam := by
  have hS := integral_mono_ae h.payment_sq_integrable
    (h.contingent_second_integrable h.allocation_integrable h.payment_integrable)
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq => secondA_le_B h ⟨q, hq⟩)
  unfold Moments.payoff Moments.variance Schedule.moments
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hS _) hlam) _

theorem Feasible.unconditional_variance_nonneg (h : Feasible D m) : 0 ≤ (m.moments .unconditional).variance := by
  let μ := (m.moments .unconditional).mean
  have hi := integral_mono ((h.payment_integrable.const_mul (2 * μ)).sub (integrable_const (μ ^ 2)))
    h.payment_sq_integrable (fun q => show 2 * μ * m.payment q - μ ^ 2 ≤ m.payment q ^ 2 by
      nlinarith only [sq_nonneg (m.payment q - μ)])
  simp only [Pi.sub_apply, integral_sub (h.payment_integrable.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hi
  change 0 ≤ (∫ q, m.payment q ^ 2 ∂quantileMeasure) - μ ^ 2
  change 2 * μ * μ - μ ^ 2 ≤ _ at hi
  linarith

/-- At a nonnegative risk weight the mean bounds realized payoff under either rule. -/
theorem Feasible.payoff_le_mean (h : Feasible D m) (rule : PayRule) {lam : ℝ} (hlam : 0 ≤ lam) :
    (m.moments rule).payoff lam ≤ (m.moments .unconditional).mean := by
  have hA : (m.moments .unconditional).payoff lam ≤ (m.moments .unconditional).mean :=
    sub_le_self _ (mul_nonneg hlam h.unconditional_variance_nonneg)
  cases rule with
  | unconditional => exact hA
  | onAllocation => exact (h.payoffB_le_A hlam).trans hA

private def moveNull (t : Quantile) : Quantile := if t = ⊥ then ⊤ else t

private theorem measurable_moveNull : Measurable moveNull :=
  Measurable.ite (measurableSet_singleton (⊥ : Quantile)) measurable_const measurable_id

private def freeUnused (ν : CutoffLaw) : CutoffLaw := ν.map measurable_moveNull.aemeasurable

private theorem freeUnused_mean (D : Demand) (ν : CutoffLaw) :
    ((mixture D (freeUnused ν)).moments .unconditional).mean = ((mixture D ν).moments .unconditional).mean := by
  rw [mixture_mean, mixture_mean]
  change (∫ t : Quantile, D.revenue t ∂Measure.map moveNull (ν : Measure Quantile)) = _
  rw [integral_map_of_stronglyMeasurable (f := fun t : Quantile => D.revenue t)
    measurable_moveNull D.continuousOn_revenue.restrict.stronglyMeasurable]
  apply integral_congr_ae (.of_forall _)
  intro t
  by_cases ht : t = ⊥
  · subst t; simp [moveNull, Demand.revenue, D.bottom]
  · simp [moveNull, ht]

private theorem freeUnused_avg_price (D : Demand) (ν : CutoffLaw) :
    (∫ t : Quantile, D.value t ∂(freeUnused ν : Measure Quantile)) = (mixture D ν).payment 0 := by
  change (∫ t : Quantile, D.value t ∂Measure.map moveNull (ν : Measure Quantile)) = _
  rw [integral_map_of_stronglyMeasurable (f := fun t : Quantile => D.value t)
    measurable_moveNull D.continuousOn.restrict.stronglyMeasurable]
  apply integral_congr_ae (.of_forall _)
  intro t
  by_cases ht : t = ⊥
  · subst t; simp [moveNull, posted, D.bottom]
  · have hpos : 0 < t.1 := (bot_lt_iff_ne_bot.mpr ht : (⊥ : Quantile) < t)
    simp [moveNull, ht, posted, hpos]

/-- Only a cap on the top buyer's actual fee is needed. There is no restriction on unused allocation. -/
theorem posted_guarantee_of_top_fee (h : Feasible D m) {lam : ℝ} (hlam : 0 < lam)
    (hfee : m.payment 0 ≤ (m.moments .unconditional).mean + 1 / (2 * lam)) :
    ∃ t : Quantile, ∀ rule : PayRule, 3 / 16 * (m.moments .unconditional).mean ≤
      ((posted D t).moments rule).payoff lam := by
  let ν := h.cutoffLaw
  have hmean : ((mixture D (freeUnused ν)).moments .unconditional).mean = (m.moments .unconditional).mean :=
    (freeUnused_mean D ν).trans (congrArg Moments.mean (h.cutoffLaw_represents.moments .unconditional)).symm
  have ht : (mixture D ν).payment 0 ≤ m.payment 0 := h.cutoffLaw_payment_le ⊥
  obtain ⟨t, hposted⟩ := posted_guarantee_of_price_cap D (freeUnused ν) hlam (by
    rw [freeUnused_avg_price, hmean]; exact ht.trans hfee)
  exact ⟨t, fun rule => hmean ▸ hposted rule⟩

/-- Proposition 3 conditional only on existence of a Model A optimizer with the stated top-fee cap.
The posted cutoff works simultaneously against every feasible competitor under either rule. -/
theorem posted_guarantee_of_capped_optimizer {lam : ℝ} (hlam : 0 < lam)
    (hopt : OptimalAt {n | Feasible D n} (fun n => n.moments .unconditional) lam m)
    (hfee : m.payment 0 ≤ (m.moments .unconditional).mean + 1 / (2 * lam)) :
    ∃ t : Quantile, ∀ rule : PayRule, ∀ n : Schedule, Feasible D n →
      3 / 16 * (n.moments rule).payoff lam ≤ ((posted D t).moments rule).payoff lam := by
  have hm : Feasible D m := hopt.1
  obtain ⟨t, ht⟩ := posted_guarantee_of_top_fee hm hlam hfee
  refine ⟨t, fun rule n hn => ?_⟩
  have hcmp : (n.moments rule).payoff lam ≤ (n.moments .unconditional).payoff lam := by
    cases rule with
    | unconditional => exact le_rfl
    | onAllocation => exact hn.payoffB_le_A hlam.le
  exact (mul_le_mul_of_nonneg_left ((hcmp.trans (hopt.2 n hn)).trans
    (hm.payoff_le_mean .unconditional hlam.le)) (by norm_num : 0 ≤ (3 / 16 : ℝ))).trans (ht rule)

end MV
