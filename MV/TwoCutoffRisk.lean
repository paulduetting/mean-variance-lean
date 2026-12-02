import MV.TwoCutoffs
import MV.PostedGuarantee

/-! # Mean and variance of a two-cutoff deviation in Model B

The conditional price on a sale is deterministic. On reports accepted by both
cutoffs, averaging the two prices reduces the realized second moment.
-/

noncomputable section

open Set MeasureTheory

namespace MV

theorem posted_payoff_eq_objective (D : Demand) (t : Quantile) (lam : ℝ) :
    ((posted D t).moments .onAllocation).payoff lam = D.postedObjective lam t :=
  (posted_payoff D t _ lam).trans (postedObjective_eq D lam t).symm

theorem twoCutoff_mean (D : Demand) (a b : Quantile) (w : ℝ) (rule : PayRule) :
    ((twoCutoff D a b w).moments rule).mean = (1-w) * D.revenue b + w * D.revenue a := by
  change (∫ q, (1-w) * (posted D b).payment q + w * (posted D a).payment q ∂quantileMeasure) = _
  rw [integral_add ((posted_feasible D b).payment_integrable.const_mul _)
    ((posted_feasible D a).payment_integrable.const_mul _), integral_const_mul, integral_const_mul]
  exact congrArg₂ (· + ·) (congrArg ((1-w) * ·) (posted_mean D b rule))
    (congrArg (w * ·) (posted_mean D a rule))

theorem second_eq_expectedUtility_sq (m : Schedule) :
    (m.moments .onAllocation).second = m.expectedUtilityB (fun z => z ^ 2) := by
  simp only [Schedule.moments, Schedule.expectedUtilityB, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add]
  apply integral_congr_ae (.of_forall fun q => ?_)
  change m.payment q ^ 2 / m.allocation q = m.allocation q * (m.payment q / m.allocation q) ^ 2
  by_cases hx : m.allocation q = 0
  · simp [hx]
  · field_simp

theorem twoCutoff_second (D : Demand) (a b : Quantile) (hab : a ≤ b) (w : ℝ) :
    ((twoCutoff D a b w).moments .onAllocation).second =
      a.1 * ((1-w) * D.value b + w * D.value a)^2 + (b.1-a.1) * (1-w) * (D.value b)^2 := by
  rw [second_eq_expectedUtility_sq, twoCutoff_expectedUtility D a b hab]
  simp

/-- Equation (B:tieimprove), including both boundary weights. -/
theorem twoCutoff_payoff (D : Demand) (a b : Quantile) (hab : a ≤ b) (w lam : ℝ) :
    ((twoCutoff D a b w).moments .onAllocation).payoff lam =
      (1-w) * D.postedObjective lam b + w * D.postedObjective lam a +
        lam * w * (1-w) * (a.1 * (D.value a - D.value b)^2 - (D.revenue a - D.revenue b)^2) := by
  rw [Moments.payoff, Moments.variance, twoCutoff_mean, twoCutoff_second D a b hab,
    postedObjective_eq, postedObjective_eq]
  unfold Demand.revenue
  ring

/-- Only two-cutoff comparisons are needed for the necessity direction. -/
def DominatesTwoCutoffsMV (D : Demand) (lam : ℝ) (t : Quantile) : Prop :=
  ∀ a b : Quantile, a ≤ b → ∀ w ∈ Icc (0 : ℝ) 1,
    ((twoCutoff D a b w).moments .onAllocation).payoff lam ≤ D.postedObjective lam t

theorem DominatesTwoCutoffsMV.posted_le {D : Demand} {lam : ℝ} {t : Quantile}
    (h : DominatesTwoCutoffsMV D lam t) (q : Quantile) : D.postedObjective lam q ≤ D.postedObjective lam t := by
  simpa only [twoCutoff_zero, posted_payoff_eq_objective] using h q q le_rfl 0 ⟨le_rfl, zero_le_one⟩

theorem dominatesTwoCutoffsMV_of_optimal {D : Demand} {lam : ℝ} {t : Quantile}
    (h : OptimalAt {m | Feasible D m} (fun m => m.moments .onAllocation) lam (posted D t)) :
    DominatesTwoCutoffsMV D lam t := by
  intro a b _ w hw
  exact (h.2 _ (twoCutoff_feasible D a b hw)).trans_eq (posted_payoff_eq_objective D t lam)

end MV
