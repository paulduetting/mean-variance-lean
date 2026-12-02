import MV.ConditionalTransfers
import MV.ModelAPooling
import Mathlib.Topology.Order.ProjIcc

/-! # Deterministic implementations and two-cutoff mechanisms

On reports accepted by both cutoffs the buyer pays the weighted average of the two prices.
On reports accepted only by the higher cutoff the conditional price is that cutoff's price.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MV

variable {D : Demand} {m : Schedule}

theorem Feasible.payment_antitoneOn (h : Feasible D m) : AntitoneOn m.payment (Icc 0 1) := by
  intro q hq t ht hqt
  have hic := h.ic ⟨t, ht⟩ ⟨q, hq⟩
  change D.value t * m.allocation q - m.payment q ≤ D.value t * m.allocation t - m.payment t at hic
  nlinarith only [hic, mul_nonneg (D.value_nonneg ⟨t, ht⟩) (sub_nonneg.mpr (h.allocation_antitoneOn hq ht hqt))]

private def clampedPrice (m : Schedule) (q : ℝ) : ℝ≥0 := (m.conditionalPrice (projIcc 0 1 zero_le_one q)).toNNReal

private theorem clampedPrice_measurable (h : Feasible D m) : Measurable (clampedPrice m) := by
  have hP : Antitone (fun q : Quantile => m.payment q) := fun q t hqt => h.payment_antitoneOn q.property t.property hqt
  have hX : Antitone (fun q : Quantile => m.allocation q) := fun q t hqt => h.allocation_antitoneOn q.property t.property hqt
  exact ((hP.measurable.div hX.measurable).real_toNNReal).comp continuous_projIcc.measurable

private theorem clampedPrice_coe (h : Feasible D m) (q : Quantile) : (clampedPrice m q : ℝ) = m.conditionalPrice q := by
  unfold clampedPrice
  rw [projIcc_of_mem _ q.property]
  exact Real.coe_toNNReal _ (div_nonneg (h.payment_nonneg q) (h.allocation_mem q).1)

/-- The deterministic conditional price of every feasible schedule is a measurable Dirac kernel. -/
def Feasible.deterministicTransfers (h : Feasible D m) : ConditionalTransfers m where
  law := Kernel.deterministic (clampedPrice m) (clampedPrice_measurable h)
  markov := inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ (clampedPrice_measurable h)))
  finiteMean _ _ := integrable_dirac (by simp)
  mean_on_trade q _ := by simp [Kernel.deterministic_apply, clampedPrice_coe h q]

theorem Feasible.deterministicTransfers_law (h : Feasible D m) (q : Quantile) :
    h.deterministicTransfers.law q = Measure.dirac ⟨m.conditionalPrice q,(h.conditionalPrice_mem q).1⟩ := by
  rw [Feasible.deterministicTransfers,Kernel.deterministic_apply]
  exact congrArg Measure.dirac (Subtype.ext (clampedPrice_coe h q))

theorem Feasible.deterministicTransfers_expectedUtility (h : Feasible D m) (U : ℝ → ℝ) :
    h.deterministicTransfers.expectedUtility U = m.expectedUtilityB U := by
  unfold ConditionalTransfers.expectedUtility Schedule.expectedUtilityB
  apply congrArg (U 0 + ·) (integral_congr_ae _)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
  simp [Feasible.deterministicTransfers, Kernel.deterministic_apply, clampedPrice_coe h ⟨q, hq⟩]

/-- Mix the interim schedules with weight `w` on cutoff `a` and weight `1−w` on cutoff `b`. -/
def twoCutoff (D : Demand) (a b : Quantile) (w : ℝ) : Schedule := (posted D b).mix (posted D a) w

@[simp] theorem twoCutoff_zero (D : Demand) (a b : Quantile) : twoCutoff D a b 0 = posted D b := by
  simp [twoCutoff, Schedule.mix]

@[simp] theorem twoCutoff_one (D : Demand) (a b : Quantile) : twoCutoff D a b 1 = posted D a := by
  simp [twoCutoff, Schedule.mix]

@[simp] theorem twoCutoff_self (D : Demand) (a : Quantile) (w : ℝ) : twoCutoff D a a w = posted D a := by
  simp [twoCutoff, Schedule.mix, sub_mul]

theorem twoCutoff_feasible (D : Demand) (a b : Quantile) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    Feasible D (twoCutoff D a b w) := (posted_feasible D b).mix (posted_feasible D a) hw

/-- Exact expected utility of the two-cutoff schedule, with the common baseline subtracted from each sale gain. -/
theorem twoCutoff_expectedUtility (D : Demand) (a b : Quantile) (hab : a ≤ b) (w : ℝ) (U : ℝ → ℝ) :
    (twoCutoff D a b w).expectedUtilityB U = U 0 +
      a.1 * (U ((1 - w) * D.value b + w * D.value a) - U 0) +
      (b.1 - a.1) * (1 - w) * (U (D.value b) - U 0) := by
  let m := twoCutoff D a b w
  let high := U ((1 - w) * D.value b + w * D.value a) - U 0
  let low := (1 - w) * (U (D.value b) - U 0)
  have bands (q : ℝ) : m.allocation q * (U (m.conditionalPrice q) - U 0) =
      (if q < a.1 then high - low else 0) + (if q < b.1 then low else 0) := by
    by_cases ha : q < a.1
    · have hb := lt_of_lt_of_le ha (show a.1 ≤ b.1 from hab)
      simp [m, twoCutoff, Schedule.mix, posted, Schedule.conditionalPrice, ha, hb, high]
    · by_cases hb : q < b.1
      · by_cases hw : 1 - w = 0
        · simp [m, twoCutoff, Schedule.mix, posted, Schedule.conditionalPrice, ha, hb, hw, low]
        · simp [m, twoCutoff, Schedule.mix, posted, Schedule.conditionalPrice, ha, hb, low, hw]
      · simp [m, twoCutoff, Schedule.mix, posted, Schedule.conditionalPrice, ha, hb]
  have hi (t : Quantile) (z : ℝ) : Integrable (fun q => if q < t.1 then z else 0) quantileMeasure :=
    (integrable_const z).indicator measurableSet_Iio
  change U 0 + (∫ q, m.allocation q * (U (m.conditionalPrice q) - U 0) ∂quantileMeasure) = _
  simp_rw [bands]
  have integral_band (t : Quantile) (z : ℝ) : (∫ q, (if q < t.1 then z else 0) ∂quantileMeasure) = t.1 * z :=
    integral_on_sale t z
  rw [integral_add (hi a (high - low)) (hi b low), integral_band, integral_band]
  dsimp only [high, low]; ring

end MV
