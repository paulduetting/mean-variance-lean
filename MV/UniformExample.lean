import MV.UniformTable
import MV.CutoffTies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The risk-weight-two example and the moment comparisons in Table 1 -/

noncomputable section
open Set

namespace MV.UniformBenchmark

private abbrev D := uniformValuationDistribution.demand

/-- Uniform screening schedules expressed directly at the valuation v, including both endpoints. -/
theorem screening_at_value {k v : ℝ} (hk : 0 < k) (hv : v ∈ Icc (cutoff k) (1/2)) :
    (D.modelAContract k).payment (1-v) = D.modelABenchmark k*(1-(cutoff k)^2/v^2) ∧
    (D.modelAContract k).allocation (1-v) = (1/(cutoff k)^3-1/v^3)/(1/(cutoff k)^3-8) := by
  have hq : 1-v ∈ Icc (1/2) (D.modelAExclusion k) := by
    obtain ⟨hl,hu⟩ := hv
    change 1-D.modelAExclusion k ≤ v at hl
    constructor <;> linarith
  simpa only [cutoff,sub_sub_cancel] using UniformModelA.screening_contract hk hq

theorem full_fee {k : ℝ} (hk : 0 < k) :
    D.fullAllocationFee k = D.modelABenchmark k*(1-4*(cutoff k)^2) ∧ D.fullAllocationFee k < 1/2 := by
  have hc := uniformValuationDistribution.modelA_characterization hk
  have hq : (1/2:ℝ) ∈ Icc 0 D.monopolyQuantile.val := by rw [UniformModelA.monopoly]; constructor <;> norm_num
  have fee : (D.modelAContract k).payment (1/2) = D.fullAllocationFee k := (hc.full _ hq).2
  have hm := (screening_at_value hk (right_mem_Icc.mpr (cutoff_root hk).1.2.le)).1
  have hv : D.value D.monopolyQuantile = 1/2 := by
    change D.value D.monopolyQuantile = _
    have he : D.value D.monopolyQuantile = 1-D.monopolyQuantile.val := uniform_distribution_value _
    rw [he,UniformModelA.monopoly]; norm_num
  constructor
  · rw [← fee]
    norm_num at hm
    linarith only [hm]
  · exact (hc.fee_bound.trans_le (min_le_left _ _)).trans_eq hv

/-- On the open screening interval, the value derivatives obey x' = p'/v. -/
theorem screening_derivatives {k v : ℝ} (hk : 0 < k) (hv : v ∈ Ioo (cutoff k) (1/2)) :
    let s := D.modelABenchmark k
    let r := cutoff k
    HasDerivAt (fun w => (D.modelAContract k).payment (1-w)) (2*s*r^2/v^3) v ∧
    HasDerivAt (fun w => (D.modelAContract k).allocation (1-w)) (2*s*r^2/v^4) v := by
  let s := D.modelABenchmark k
  let r := cutoff k
  have hr : 0 < r := (cutoff_root hk).1.1
  have hhalf : r < 1/2 := (cutoff_root hk).1.2
  have hv' : 0 < v := hr.trans hv.1
  have hc : 0 < 1-8*r^3 := by
    linarith only [pow_lt_pow_left₀ hhalf hr.le (by decide : 3 ≠ 0)]
  have hd : 0 < 1/r^3-8 := sub_pos.mpr ((lt_div_iff₀ (pow_pos hr 3)).mpr (by linarith only [hc]))
  have hs : s = 3*r/(2*(1-8*r^3)) := (UniformModelA.cutoff_cubic hk).2.1
  have powers := fun (n : ℕ) => (hasDerivAt_id v).fun_pow n
  constructor
  · have h := ((((hasDerivAt_const v (r^2)).div (powers 2) (pow_ne_zero _ hv'.ne')).const_sub 1).const_mul s)
    have he : (fun w => (D.modelAContract k).payment (1-w)) =ᶠ[nhds v] fun w => s*(1-r^2/w^2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
      exact (screening_at_value hk (Ioo_subset_Icc_self hw)).1
    apply (h.congr_of_eventuallyEq he).congr_deriv
    change _ = 2*s*r^2/v^3
    dsimp only [id_eq]
    field_simp [hv'.ne']
    ring
  · have h := ((((hasDerivAt_const v (1:ℝ)).div (powers 3) (pow_ne_zero _ hv'.ne')).const_sub (1/r^3)).div_const (1/r^3-8))
    have he : (fun w => (D.modelAContract k).allocation (1-w)) =ᶠ[nhds v] fun w => (1/r^3-1/w^3)/(1/r^3-8) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
      exact (screening_at_value hk (Ioo_subset_Icc_self hw)).2
    apply (h.congr_of_eventuallyEq he).congr_deriv
    change _ = 2*s*r^2/v^4
    rw [hs]
    dsimp only [id_eq]
    field_simp [hr.ne',hv'.ne',hc.ne',hd.ne']
    ring

/-- Forty degrees is 2π/9 radians. The triple-angle identity selects the root of the cutoff cubic. -/
theorem cutoff_two_exact : cutoff 2 = Real.cos (2*Real.pi/9) - 1/2 := by
  let θ := 2*Real.pi/9
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < Real.pi/3 := by dsimp [θ]; linarith [Real.pi_pos]
  have hπ : Real.pi/3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hlo := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le hπ hθ'
  have hhi := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) (hθ'.le.trans hπ) hθ
  rw [Real.cos_pi_div_three] at hlo
  rw [Real.cos_zero] at hhi
  have h3 := Real.cos_three_mul θ
  rw [show 3*θ = Real.pi-Real.pi/3 by dsimp [θ]; ring,Real.cos_pi_sub,Real.cos_pi_div_three] at h3
  obtain ⟨_,_,_,_,unique⟩ := UniformModelA.cutoff_cubic (by norm_num : (0:ℝ)<2)
  symm
  apply (unique (Real.cos θ-1/2) ⟨sub_pos.mpr hlo,by linarith only [hhi]⟩).mp
  linarith only [h3]

/-- The weak-cutoff convention in the paper is optimal, including service at the tied valuation. -/
theorem inclusive_post_optimal {k : ℝ} (hk : 0 < k) :
    OptimalAt {m | Feasible D m} (fun m => m.moments .onAllocation) k (postedIncludingTie D (D.bestPostedCutoff k)) := by
  let b := D.bestPostedCutoff k
  have h := (postedIncludingTie_representation D b).1.moments .onAllocation
  rw [mixture_dirac] at h
  refine ⟨postedIncludingTie_feasible D b,fun m hm => ?_⟩
  change (m.moments .onAllocation).payoff k ≤ ((postedIncludingTie D b).moments .onAllocation).payoff k
  rw [h]
  exact (schedule_optimal .onAllocation hk).2 m hm

/-- The two intervals where the optimal allocations cross. Quantile q equals 1−v. -/
theorem crossing_two :
    cutoff 2 < price 2 ∧ price 2 < 1/2 ∧
    (∀ v ∈ Ioo (cutoff 2) (price 2),
      (D.modelAContract 2).allocation (1-v) ∈ Ioo 0 1 ∧
      (postedIncludingTie D (D.bestPostedCutoff 2)).allocation (1-v) = 0) ∧
    (∀ v ∈ Ico (price 2) (1/2),
      (D.modelAContract 2).allocation (1-v) ∈ Ioo 0 1 ∧
      (postedIncludingTie D (D.bestPostedCutoff 2)).allocation (1-v) = 1) := by
  have hk : (0:ℝ)<2 := by norm_num
  have ordered : cutoff 2 < price 2 := lt_trans roots_two.1.2 ((by norm_num : (0.2660444432:ℝ)<0.3222921366).trans roots_two.2.1)
  have high := (price_root hk).1.2
  let b := D.bestPostedCutoff 2
  have hb : price 2 = 1-b.val := uniform_distribution_value b
  have middle (v : ℝ) (hl : cutoff 2 < v) (hu : v < 1/2) :
      (D.modelAContract 2).allocation (1-v) ∈ Ioo 0 1 := by
    apply (uniformValuationDistribution.modelA_characterization hk).fractional
    rw [UniformModelA.monopoly]
    change 1-D.modelAExclusion 2 < v at hl
    change 1/2 < 1-v ∧ 1-v < D.modelAExclusion 2
    constructor <;> linarith only [hl,hu]
  refine ⟨ordered,high,?_,?_⟩
  · intro v hv
    have hn : ¬ (1-v ≤ b.val) := by linarith only [hb,hv.2]
    exact ⟨middle v hv.1 (hv.2.trans high),if_neg hn⟩
  · intro v hv
    have hy : 1-v ≤ b.val := by linarith only [hb,hv.1]
    exact ⟨middle v (ordered.trans_le hv.1) hv.2,if_pos hy⟩

/-- The eight rounded numbers quoted in the prose of Example 1. The gain is measured relative to Model A. -/
theorem example_two_numbers :
    let A := optimalValue D .unconditional 2
    let B := optimalValue D .onAllocation 2
    RoundsTo 4 (cutoff 2) 0.2660 ∧ RoundsTo 4 (D.modelABenchmark 2) 0.4698 ∧
    RoundsTo 4 (optimalMoments .unconditional 2).mean 0.2198 ∧ RoundsTo 4 A 0.1764 ∧
    RoundsTo 4 (price 2) 0.3223 ∧ RoundsTo 4 B 0.1730 ∧
    RoundsTo 4 (A-B) 0.0034 ∧ RoundsTo 1 (100*(A-B)/A) 1.9 := by
  let A := optimalValue D .unconditional 2
  let B := optimalValue D .onAllocation 2
  obtain ⟨_,_,rowA,rowB,_,_⟩ := table_one
  obtain ⟨al,ah⟩ := rowA.value
  obtain ⟨bl,bh⟩ := rowB.value
  obtain ⟨ml,mh⟩ := rowA.mean
  obtain ⟨⟨rl,rh⟩,⟨pl,ph⟩⟩ := roots_two
  change _ < A at al
  change A < _ at ah
  change _ < B at bl
  change B < _ at bh
  have hA : 0 < A := by linarith only [al]
  have hs : D.modelABenchmark 2 = (optimalMoments .unconditional 2).mean + 1/(2*2) := rfl
  refine ⟨⟨by linarith only [rl],by linarith only [rh]⟩,?_,⟨by linarith only [ml],by linarith only [mh]⟩,
    ⟨by linarith only [al],by linarith only [ah]⟩,⟨by linarith only [pl],by linarith only [ph]⟩,
    ⟨by linarith only [bl],by linarith only [bh]⟩,⟨by linarith only [al,bh],by linarith only [ah,bl]⟩,?_⟩
  · rw [hs]
    exact ⟨by linarith only [ml],by linarith only [mh]⟩
  · constructor
    · apply (lt_div_iff₀ hA).mpr
      linarith only [al,bh]
    · apply (div_lt_iff₀ hA).mpr
      linarith only [ah,bl]

private theorem lt_of_rounded {x y a b : ℝ} (hx : RoundsTo 6 x a) (hy : RoundsTo 6 y b)
    (h : a+1/1000000 ≤ b) : x < y := by
  linarith only [hx.2,hy.1,h]

/-- Both cross-model moment orderings reverse between the first and last pairs of rows. -/
theorem moment_order_reversals :
    (optimalMoments .unconditional (1/2)).mean < (optimalMoments .onAllocation (1/2)).mean ∧
    (optimalMoments .unconditional (1/2)).variance < (optimalMoments .onAllocation (1/2)).variance ∧
    (optimalMoments .onAllocation 10).mean < (optimalMoments .unconditional 10).mean ∧
    (optimalMoments .onAllocation 10).variance < (optimalMoments .unconditional 10).variance := by
  obtain ⟨a,b,_,_,c,d⟩ := table_one
  exact ⟨lt_of_rounded a.mean b.mean (by norm_num),lt_of_rounded a.variance b.variance (by norm_num),
    lt_of_rounded d.mean c.mean (by norm_num),lt_of_rounded d.variance c.variance (by norm_num)⟩

end MV.UniformBenchmark
