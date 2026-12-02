import MV.FractionalPosted
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # An exact strict expected-utility gain for the paper's power example

Use the inverse demand of Corollary 7. The utility and lottery below are an
example for Proposition 4. All objective comparisons use rational arithmetic.
-/

noncomputable section

open Set

namespace MV

/-- The inverse demand of the power distribution in Corollary 7. -/
def powerDemand : Demand where
  value q := (1 - q)^2
  top_pos := by norm_num
  bottom := by norm_num
  continuousOn := (continuousOn_const.sub continuousOn_id).pow 2
  smoothOn := (contDiffOn_const.sub contDiffOn_id).pow 2
  deriv_neg := by
    intro q hq
    have hd := ((hasDerivAt_id q).const_sub 1).pow 2
    exact hd.deriv.trans_lt (by simp; linarith [hq.2])

theorem power_monopolyQuantile : powerDemand.monopolyQuantile.1 = 1/3 := by
  let r : Quantile := ⟨1/3, by norm_num, by norm_num⟩
  have hm := powerDemand.monopolyQuantile_spec.1 r
  let q := powerDemand.monopolyQuantile.1
  change 1/3 * (1 - 1/3)^2 ≤ q * (1-q)^2 at hm
  have hid : (4/3 - q) * (q - 1/3)^2 ≤ 0 := by linarith only [hm]
  have hpos : 0 < 4/3 - q := by linarith [powerDemand.monopolyQuantile.property.2]
  have he : (q - 1/3)^2 ≤ 0 := by
    by_contra! h
    exact hid.not_gt (mul_pos hpos h)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

/-- The post-monopoly tail of the power example fails the midpoint test at 3/4 and 1. -/
theorem power_not_concaveOn_tail :
    ¬ ConcaveOn ℝ (Icc powerDemand.monopolyQuantile.1 1) powerDemand.revenue := by
  rw [power_monopolyQuantile]
  intro hc
  have h := hc.2 (show (3/4 : ℝ) ∈ Icc (1/3) 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc (1/3) 1 by constructor <;> norm_num)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  norm_num [smul_eq_mul, Demand.revenue, powerDemand] at h

def powerShortCutoff : Quantile := ⟨5/8, by norm_num, by norm_num⟩

def powerLongCutoff : Quantile := ⟨3/4, by norm_num, by norm_num⟩

/-- The best posted cutoff at `k = 80` is `3/4`; its expected utility is exactly `1/128`. -/
theorem power_fractional_best_posted :
    (posted powerDemand powerLongCutoff).expectedUtilityB (fractionalUtility 80) = 1/128 ∧
    ∀ q : Quantile, (posted powerDemand q).expectedUtilityB (fractionalUtility 80) ≤ 1/128 := by
  constructor
  · norm_num [posted_expectedUtilityB, powerDemand, powerLongCutoff, fractionalUtility]
  · intro q
    rw [← fractionalPostedScore_eq_eu]
    change q.1 * ((1 - q.1)^2 / (1 + 80 * (1 - q.1)^2)) ≤ 1/128
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h := mul_nonneg (show 0 ≤ 144 - 128 * q.1 by linarith [q.property.2]) (sq_nonneg (q.1 - 3/4))
    linarith only [h]

/-- Weight `1/50` on the shorter cutoff raises expected utility above the best
posted price by exactly `1/1881600`. -/
theorem power_twoCutoff_eu_gain :
    (twoCutoff powerDemand powerShortCutoff powerLongCutoff (1/50)).expectedUtilityB (fractionalUtility 80) =
      1/128 + 1/1881600 ∧
    Feasible powerDemand (twoCutoff powerDemand powerShortCutoff powerLongCutoff (1/50)) ∧
    ∀ t : Quantile, (posted powerDemand t).expectedUtilityB (fractionalUtility 80) <
      (twoCutoff powerDemand powerShortCutoff powerLongCutoff (1/50)).expectedUtilityB (fractionalUtility 80) := by
  have hcut : powerShortCutoff ≤ powerLongCutoff := by change (5/8 : ℝ) ≤ 3/4; norm_num
  have he : (twoCutoff powerDemand powerShortCutoff powerLongCutoff (1/50)).expectedUtilityB (fractionalUtility 80) =
      1/128 + 1/1881600 := by
    rw [twoCutoff_expectedUtility _ _ _ hcut]
    norm_num [powerShortCutoff, powerLongCutoff, powerDemand, fractionalUtility]
  refine ⟨he, twoCutoff_feasible _ _ _ (by constructor <;> norm_num), fun t => ?_⟩
  rw [he]
  exact (power_fractional_best_posted.2 t).trans_lt (by norm_num)

end MV
