import MV.Posted
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-! # An exact uniform-demand instance

The interior price below gives a feasible benchmark in the setting of
Example 1. `MV.UniformBenchmark.table_one` in `MV/UniformTable.lean` certifies
all six rows of Table 1 at the global optima.
-/

noncomputable section

open Set

namespace MV

def uniformDemand : Demand where
  value q := 1 - q
  top_pos := by norm_num
  bottom := by norm_num
  continuousOn := continuousOn_const.sub continuousOn_id
  smoothOn := contDiffOn_const.sub contDiffOn_id
  deriv_neg := by
    intro q _
    have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := (hasDerivAt_id q).const_sub 1
    rw [hd.deriv]
    norm_num

theorem uniform_posted_two_thirds (rule : PayRule) :
    ((posted uniformDemand ⟨2 / 3, by norm_num, by norm_num⟩).moments rule).payoff 2 = 14 / 81 := by
  rw [posted_payoff]
  norm_num [Demand.revenue, uniformDemand]

theorem posted_zero_cutoff (D : Demand) (rule : PayRule) (lam : ℝ) :
    ((posted D ⟨0, le_rfl, zero_le_one⟩).moments rule).payoff lam = 0 := by
  simp [posted_payoff, Demand.revenue]

theorem posted_one_cutoff (D : Demand) (rule : PayRule) (lam : ℝ) :
    ((posted D ⟨1, zero_le_one, le_rfl⟩).moments rule).payoff lam = 0 := by
  simp [posted_payoff, Demand.revenue, D.bottom]

end MV
