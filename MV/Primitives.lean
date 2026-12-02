import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Quantile primitives and the two transfer rules

We use the quantile formulation of §2. Functions have domain `ℝ` to use the
ordinary derivative. All reports and cutoff choices belong to `Quantile`.
Buyer expectations use Lebesgue measure restricted to the unit interval.
-/

noncomputable section

open Set MeasureTheory

namespace MV

abbrev Quantile := Set.Icc (0 : ℝ) 1

/-- Uniform measure on buyer quantiles, kept distinct from a seller's law over cutoffs. -/
def quantileMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure quantileMeasure := ⟨by simp [quantileMeasure]⟩

/-- Inverse demand in the quantile coordinates of Theorem 1. -/
structure Demand where
  value : ℝ → ℝ
  top_pos : 0 < value 0
  bottom : value 1 = 0
  continuousOn : ContinuousOn value (Icc 0 1)
  smoothOn : ContDiffOn ℝ 2 value (Ioo 0 1)
  deriv_neg : ∀ q ∈ Ioo (0 : ℝ) 1, deriv value q < 0

theorem Demand.strictAntiOn (D : Demand) : StrictAntiOn D.value (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) D.continuousOn
  simpa only [interior_Icc] using D.deriv_neg

theorem Demand.value_nonneg (D : Demand) (q : Quantile) : 0 ≤ D.value q := by
  rw [← D.bottom]
  exact D.strictAntiOn.antitoneOn q.property ⟨zero_le_one, le_rfl⟩ q.property.2

def Demand.revenue (D : Demand) (q : ℝ) : ℝ := q * D.value q

/-- Interim allocation probability and expected payment (irrespective of realization). -/
structure Schedule where
  allocation : ℝ → ℝ
  payment : ℝ → ℝ

/-- Utility of a buyer of type `q` who reports `t`. -/
def Schedule.utility (m : Schedule) (D : Demand) (q t : Quantile) : ℝ :=
  D.value q * m.allocation t - m.payment t

/-- The pointwise feasibility conditions of §2, including all off-truth reports. -/
structure Feasible (D : Demand) (m : Schedule) : Prop where
  allocation_mem : ∀ q : Quantile, m.allocation q ∈ Icc (0 : ℝ) 1
  payment_nonneg : ∀ q : Quantile, 0 ≤ m.payment q
  ic : ∀ q t : Quantile, m.utility D q t ≤ m.utility D q q
  ir : ∀ q : Quantile, 0 ≤ m.utility D q q

variable {D : Demand} {m : Schedule}

theorem Feasible.payment_le (h : Feasible D m) (q : Quantile) :
    m.payment q ≤ D.value q * m.allocation q :=
  sub_nonneg.mp (h.ir q)

theorem Feasible.payment_zero_of_no_allocation (h : Feasible D m) (q : Quantile)
    (hx : m.allocation q = 0) : m.payment q = 0 := by
  exact le_antisymm (by simpa [hx] using h.payment_le q) (h.payment_nonneg q)

def Schedule.conditionalPrice (m : Schedule) (q : ℝ) : ℝ := m.payment q / m.allocation q

/-- Under allocation-contingent payments, a winning buyer pays at most their valuation. -/
def ExPostIR (D : Demand) (m : Schedule) : Prop :=
  ∀ q : Quantile, 0 < m.allocation q → m.conditionalPrice q ≤ D.value q

/-- Corollary 6, deterministic conditional prices: interim IR bounds the price on trade. -/
theorem Feasible.conditionalPrice_le (h : Feasible D m) (q : Quantile)
    (hx : 0 < m.allocation q) : m.conditionalPrice q ≤ D.value q :=
  (div_le_iff₀ hx).2 (h.payment_le q)

inductive PayRule
  | unconditional
  | onAllocation
  deriving DecidableEq

/-- The realized second moment at a fixed buyer type in (4) and (5).
Lean's real division assigns zero to the perspective at zero allocation. -/
def PayRule.secondAt (rule : PayRule) (m : Schedule) (q : ℝ) : ℝ :=
  match rule with
  | .unconditional => m.payment q ^ 2
  | .onAllocation => m.payment q ^ 2 / m.allocation q

structure Moments where
  mean : ℝ
  second : ℝ

def Moments.variance (z : Moments) : ℝ := z.second - z.mean ^ 2

def Moments.payoff (z : Moments) (lam : ℝ) : ℝ := z.mean - lam * z.variance

def Schedule.moments (m : Schedule) (rule : PayRule) : Moments :=
  ⟨∫ q, m.payment q ∂quantileMeasure, ∫ q, rule.secondAt m q ∂quantileMeasure⟩

end MV
