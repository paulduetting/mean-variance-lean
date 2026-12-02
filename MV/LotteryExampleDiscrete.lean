import MV.Primitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two-point warm-up in v6 Example 2

A contract specifies its allocation probability and its payment on winning.
A buyer chooses among the two contracts and the outside option. The atomic
example assigns each indifferent type the contract used in the manuscript.
-/

noncomputable section
open Set

namespace MV.LotteryExample

inductive Choice | outside | lottery | certain
  deriving DecidableEq

def Choice.allocation : Choice → ℝ
  | .outside => 0
  | .lottery => 3/4
  | .certain => 1

def Choice.price (low high : ℝ) : Choice → ℝ
  | .outside => 0
  | .lottery => low
  | .certain => high

def Choice.utility (low high value : ℝ) (c : Choice) : ℝ :=
  c.allocation * (value - c.price low high)

/-- A sale at price p with probability α at the example's risk weight 1/10. -/
def postPayoff (α p : ℝ) : ℝ := α*p - 0.1*(α*(1-α)*p^2)

/-- Completing the square bounds every possible sale price at a fixed trade probability. -/
theorem postPayoff_le_square_bound {α : ℝ} (ha : 0 ≤ α) (hb : α < 1) (p : ℝ) :
    postPayoff α p ≤ α/(0.4*(1-α)) := by
  apply (le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hb))).mpr
  unfold postPayoff
  nlinarith only [mul_nonneg ha (sq_nonneg (1-0.2*(1-α)*p))]

namespace TwoPoint

inductive Buyer | low | high
  deriving DecidableEq

def value : Buyer → ℝ
  | .low => 1/2
  | .high => 10

def choice : Buyer → Choice
  | .low => .lottery
  | .high => .certain

def average (f : Buyer → ℝ) : ℝ := 0.9*f .low + 0.1*f .high

def menuMoments : Moments :=
  ⟨average (fun t => (choice t).allocation * (choice t).price (1/2) (23/8)),
   average (fun t => (choice t).allocation * ((choice t).price (1/2) (23/8))^2)⟩

/-- Truthful choices maximize utility over the entire menu, with ex post participation on sale. -/
theorem menu_incentives (t : Buyer) :
    (∀ c : Choice, c.utility (1/2) (23/8) (value t) ≤ (choice t).utility (1/2) (23/8) (value t)) ∧
    (choice t).price (1/2) (23/8) ≤ value t := by
  constructor
  · intro c
    cases t <;> cases c <;> norm_num [value, choice, Choice.utility, Choice.allocation, Choice.price]
  · cases t <;> norm_num [value, choice, Choice.price]

theorem ties :
    Choice.lottery.utility (1/2) (23/8) (value .low) = 0 ∧
    Choice.lottery.utility (1/2) (23/8) (value .high) = 57/8 ∧
    Choice.certain.utility (1/2) (23/8) (value .high) = 57/8 := by
  norm_num [Choice.utility, Choice.allocation, Choice.price, value]

def posted (p : ℝ) : ℝ := postPayoff (average (fun t => if p ≤ value t then 1 else 0)) p

theorem posted_low {p : ℝ} (hp : p ≤ 1/2) : posted p = p := by
  have hh : p ≤ 10 := by linarith
  norm_num [posted, average, value, hp, hh, postPayoff]

theorem posted_high {p : ℝ} (hl : 1/2 < p) (hh : p ≤ 10) :
    posted p = 0.1*p-0.009*p^2 ∧ posted p ≤ 5/18 := by
  have he : posted p = postPayoff 0.1 p := by norm_num [posted, average, value, hl.not_ge, hh]
  rw [he]
  constructor
  · unfold postPayoff
    ring
  · apply (postPayoff_le_square_bound (by norm_num) (by norm_num) p).trans
    norm_num

theorem best_post : posted (1/2) = 1/2 ∧ ∀ p : ℝ, posted p ≤ 1/2 := by
  refine ⟨posted_low le_rfl, fun p => ?_⟩
  by_cases hl : p ≤ 1/2
  · exact (posted_low hl).trans_le hl
  by_cases hh : p ≤ 10
  · exact (posted_high (lt_of_not_ge hl) hh).2.trans (by norm_num)
  · norm_num [posted, average, value, hl, hh, postPayoff]

theorem warmup :
    menuMoments.mean = 5/8 ∧ menuMoments.second = 637/640 ∧
    menuMoments.payoff 0.1 = 3613/6400 ∧ |menuMoments.payoff 0.1 - 0.5645| < 1/20000 ∧
    (∀ p : ℝ, posted p < menuMoments.payoff 0.1) := by
  have hv : menuMoments.payoff 0.1 = 3613/6400 := by
    norm_num [menuMoments, average, choice, Choice.allocation, Choice.price, Moments.payoff, Moments.variance]
  refine ⟨by norm_num [menuMoments, average, choice, Choice.allocation, Choice.price],
    by norm_num [menuMoments, average, choice, Choice.allocation, Choice.price], hv,
    by rw [hv]; norm_num, fun p => ?_⟩
  rw [hv]
  exact (best_post.2 p).trans_lt (by norm_num)

end TwoPoint
end MV.LotteryExample
