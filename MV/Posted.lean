import MV.Primitives
import Mathlib.Tactic.Ring

/-! # Posted mechanisms, including the two null-measure boundary types

The strict cutoff `q < t` is the canonical representative in (3). Both moments
below are obtained by integration against the continuum of buyer types.
-/

noncomputable section

open Set MeasureTheory

namespace MV

def posted (D : Demand) (t : Quantile) : Schedule where
  allocation q := if q < t.1 then 1 else 0
  payment q := if q < t.1 then D.value t else 0

theorem posted_feasible (D : Demand) (t : Quantile) : Feasible D (posted D t) := by
  constructor
  · intro q
    by_cases h : q.1 < t.1 <;> simp [posted, h]
  · intro q
    by_cases h : q.1 < t.1 <;> simp [posted, h, D.value_nonneg t]
  · intro q r
    by_cases hq : q.1 < t.1
    · have hv := (D.strictAntiOn q.property t.property hq).le
      by_cases hr : r.1 < t.1 <;> simp [Schedule.utility, posted, hq, hr, sub_nonneg, hv]
    · have hv := D.strictAntiOn.antitoneOn t.property q.property (le_of_not_gt hq)
      by_cases hr : r.1 < t.1 <;> simp [Schedule.utility, posted, hq, hr, hv]
  · intro q
    by_cases h : q.1 < t.1
    · simpa [Schedule.utility, posted, h] using (D.strictAntiOn q.property t.property h).le
    · simp [Schedule.utility, posted, h]

/-- A constant cash flow paid on the event of sale has expectation `t * z`. -/
theorem integral_on_sale (t : Quantile) (z : ℝ) :
    (∫ q in Icc (0 : ℝ) 1, if q < t.1 then z else 0) = t.1 * z := by
  have sale : Iio t.1 ∩ Icc (0 : ℝ) 1 = Ico 0 t.1 := by
    ext q
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans t.property.2⟩⟩
  change (∫ q in Icc (0 : ℝ) 1, (Iio t.1).indicator (fun _ => z) q) = _
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    sale, setIntegral_const, Real.volume_real_Ico_of_le t.property.1]
  simp

theorem posted_mean (D : Demand) (t : Quantile) (rule : PayRule) :
    ((posted D t).moments rule).mean = D.revenue t :=
  integral_on_sale t (D.value t)

theorem posted_second (D : Demand) (t : Quantile) (rule : PayRule) :
    ((posted D t).moments rule).second = t.1 * D.value t ^ 2 := by
  have h (q : ℝ) : rule.secondAt (posted D t) q = if q < t.1 then D.value t ^ 2 else 0 := by
    cases rule <;> by_cases hq : q < t.1 <;> simp [PayRule.secondAt, posted, hq]
  change (∫ q in Icc (0 : ℝ) 1, rule.secondAt (posted D t) q) = _
  simp only [h, integral_on_sale]

theorem posted_variance (D : Demand) (t : Quantile) (rule : PayRule) :
    ((posted D t).moments rule).variance = t.1 * (1 - t.1) * D.value t ^ 2 := by
  rw [Moments.variance, posted_second, posted_mean, Demand.revenue]
  ring

/-- The posted-price payoff in Theorem 4 and Proposition 3 is shared by both rules. -/
theorem posted_payoff (D : Demand) (t : Quantile) (rule : PayRule) (lam : ℝ) :
    ((posted D t).moments rule).payoff lam =
      D.revenue t - lam * (t.1 * (1 - t.1) * D.value t ^ 2) := by
  rw [Moments.payoff, posted_mean, posted_variance]

end MV
