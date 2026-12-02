import MV.MeanVarianceBoundary
import MV.PowerExample
import MV.DistributionTransport
import Mathlib.Data.Real.Sqrt

/-! # Corollary 7: strict mean–variance suboptimality above nine

At a best post with weight above nine the power revenue curve is locally
strictly convex. Its left tangent therefore fails the necessary deviation
inequality. No assumption on the structure of the unrestricted optimizer is used.
-/

noncomputable section

open Set

namespace MV

/-- The strict-gain clause of Corollary 7 for the inverse demand `(1-q)²`. -/
theorem twoCutoff_gain_of_power_demand (D : Demand)
    (hpower : EqOn D.value (fun q => (1-q)^2) (Icc (0 : ℝ) 1)) {lam : ℝ} (hl : 9 < lam) :
    ∃ a b : Quantile, a < b ∧ ∃ w ∈ Ioo (0 : ℝ) 1, Feasible D (twoCutoff D a b w) ∧
      postedValue D lam < ((twoCutoff D a b w).moments .onAllocation).payoff lam := by
  apply exists_twoCutoff_MV_gain
  rintro ⟨b, hdom⟩
  have hlpos : 0 < lam := by linarith
  obtain ⟨q, hq⟩ := exists_positive_postedObjective D hlpos
  have hb := interior_of_postedObjective_pos (hq.trans_le (hdom.posted_le q))
  let x := b.1
  have hr : 0 < 1-x := sub_pos.mpr hb.2
  have hP : D.value b = (1-x)^2 := hpower b.property
  have hd : HasDerivAt D.value (2*(1-x)*(-1)) x := by
    have hs := ((hasDerivAt_id x).const_sub 1).pow 2
    apply (show HasDerivAt (fun u : ℝ => (1-u)^2) (2*(1-x)*(-1)) x from by simpa using hs).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hb.1 hb.2] with z hz
    exact hpower hz
  have hR : deriv D.revenue b = (1-x)*(1-3*x) := by
    rw [(D.hasDerivAt_revenue hb).deriv, hP, hd.deriv]
    dsimp only [x]
    ring
  have hs := postedMV_stationary hb hdom.posted_le
  have hco := postedMV_tangent_coefficient_pos hlpos hdom.posted_le
  have hneg : deriv D.revenue b < 0 := by
    by_contra! h
    linarith only [hs, mul_nonneg hco.le h, mul_pos hlpos (sq_pos_of_pos (D.value_pos_of_lt_one hb.2))]
  rw [hR] at hneg
  have hxlow : 1/3 < x := by
    by_contra! hh
    exact hneg.not_ge (mul_nonneg hr.le (by linarith))
  rw [hR, hP] at hs
  have hid : (1-x) * (1-3*x+lam*(1-x)^3*(6*x-1)) = 0 := by
    change (1-2*lam*(1-x)*(1-x)^2) * ((1-x)*(1-3*x)) + lam*((1-x)^2)^2 = 0 at hs
    linarith only [hs]
  have hroot := (mul_eq_zero.mp hid).resolve_left hr.ne'
  have hx : 2/3 < x := by
    by_contra! hh
    have hcube : (1/3 : ℝ)^3 ≤ (1-x)^3 := by gcongr; linarith
    have hfac : 0 < 6*x-1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcube hfac.le
    have hstrict := mul_lt_mul_of_pos_right hl (mul_pos (pow_pos hr 3) hfac)
    linarith only [hh, hroot, hmul, hstrict]
  let a : Quantile := ⟨1-x/2, by constructor <;> linarith [hb.1, hr]⟩
  have hab : a ≤ b := by change 1-x/2 ≤ x; linarith
  have htan := left_tangent_of_postedMV hlpos hab hdom
  rw [hR] at htan
  unfold Demand.revenue at htan
  rw [hP, hpower a.property] at htan
  have hpoly := mul_pos (sq_pos_of_neg (show a.1-x < 0 by change 1-x/2-x < 0; linarith))
    (show 0 < a.1+2*x-2 by change 0 < 1-x/2+2*x-2; linarith)
  change a.1*(1-a.1)^2 ≤ x*(1-x)^2 + (1-x)*(1-3*x)*(a.1-x) at htan
  linarith only [htan, hpoly]

/-- The same statement for any valuation law with the manuscript's CDF `F(v)=√v` on `[0,1]`. -/
theorem ValuationDistribution.sqrt_cdf_twoCutoff_gain (G : ValuationDistribution) (htop : G.top = 1)
    (hF : EqOn G.F Real.sqrt (Icc (0 : ℝ) 1)) {lam : ℝ} (hl : 9 < lam) :
    ∃ a b : Quantile, a < b ∧ ∃ w ∈ Ioo (0 : ℝ) 1, Feasible G.demand (twoCutoff G.demand a b w) ∧
      postedValue G.demand lam < ((twoCutoff G.demand a b w).moments .onAllocation).payoff lam := by
  apply twoCutoff_gain_of_power_demand G.demand _ hl
  intro q hq
  have hx : G.demand.value q ∈ Icc 0 G.top := G.inverseCdf_mem (1-q)
  have hf := hF (htop ▸ hx)
  change G.F (G.demand.value q) = Real.sqrt (G.demand.value q) at hf
  have h := G.cdf_demand_value ⟨q, hq⟩
  exact (Real.sq_sqrt hx.1).symm.trans (congrArg (· ^ 2) (hf.symm.trans h))

end MV
