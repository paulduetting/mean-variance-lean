import MV.ScalarReduction

/-! # The value-function clauses of Proposition 1 -/

noncomputable section

open Set Topology

namespace MV

theorem Feasible.variance_nonneg {D : Demand} {m : Schedule} (hm : Feasible D m) (rule : PayRule) :
    0 ≤ (m.moments rule).variance := by
  have h := hm.payoff_le_mean rule (lam := 1) zero_le_one
  change (m.moments rule).mean - 1*(m.moments rule).variance ≤ (m.moments rule).mean at h
  linarith

theorem optimalValue_antitoneOn (D : Demand) (rule : PayRule) : AntitoneOn (optimalValue D rule) (Ici 0) := by
  intro k hk l hl hkl
  obtain ⟨m,hm⟩ := optimal_schedule_exists D rule hl
  have hf : Feasible D m := hm.1
  rw [optimalValue_eq_of_optimal hm]
  refine le_trans ?_ (hf.payoff_le_value rule hk)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hkl (hf.variance_nonneg rule)) _

theorem convexOn_optimalValue (D : Demand) (rule : PayRule) : ConvexOn ℝ (Ici 0) (optimalValue D rule) := by
  refine ⟨convex_Ici _, ?_⟩
  intro k hk l hl a b ha hb hab
  have hk' : 0 ≤ k := hk
  have hl' : 0 ≤ l := hl
  obtain ⟨m, hm⟩ := optimal_schedule_exists D rule (add_nonneg (mul_nonneg ha hk') (mul_nonneg hb hl'))
  have hf : Feasible D m := hm.1
  simp only [smul_eq_mul]
  rw [optimalValue_eq_of_optimal hm]
  calc
    _ = a*(m.moments rule).payoff k + b*(m.moments rule).payoff l := by
      unfold Moments.payoff
      linarith only [congrArg (· * (m.moments rule).mean) hab]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hf.payoff_le_value rule hk) ha)
      (mul_le_mul_of_nonneg_left (hf.payoff_le_value rule hl) hb)

/-- At a differentiability point, every choice of maximizing allocation has the stated variance. -/
theorem optimalValue_deriv_eq_neg_variance {D : Demand} {rule : PayRule} {lam : ℝ} (hl : 0 < lam)
    {m : Schedule} (hm : OptimalAt {n | Feasible D n} (fun n => n.moments rule) lam m)
    (hd : DifferentiableAt ℝ (optimalValue D rule) lam) :
    deriv (optimalValue D rule) lam = -(m.moments rule).variance := by
  let z := m.moments rule
  have hmin : IsMinOn (fun k => optimalValue D rule k - z.payoff k) (Ici 0) lam := by
    intro k hk
    change optimalValue D rule lam - z.payoff lam ≤ optimalValue D rule k - z.payoff k
    rw [optimalValue_eq_of_optimal hm, show (m.moments rule).payoff lam = z.payoff lam from rfl, sub_self]
    exact sub_nonneg.mpr ((show Feasible D m from hm.1).payoff_le_value rule hk)
  have hz : HasDerivAt z.payoff (-z.variance) lam := by
    convert ((hasDerivAt_id lam).mul_const z.variance).const_sub z.mean using 1
    ring
  exact sub_eq_zero.mp ((hmin.isLocalMin (Ici_mem_nhds hl)).hasDerivAt_eq_zero (hd.hasDerivAt.sub hz))

end MV
