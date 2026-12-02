import MV.GridRounding
import MV.GridMomentError

/-! # Theorem 6: the global grid approximation guarantee -/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV

def gridError (D : Demand) (lam δ Δ ε : ℝ) : ℝ :=
  (1+4*lam*D.value 0)*(D.valueModulus δ+D.value 0*δ)+lam*(D.value 0)^2*δ+lam*Δ^2/4+ε

/-- Output and accuracy specification for the inner grid solves.
The tolerance is measured in the scaled auxiliary objective, as in the manuscript. -/
structure ModelBGridRun (D : Demand) (lam ε : ℝ) (G : IntervalGrid 1)
    (H : IntervalGrid (D.revenue D.monopolyQuantile)) where
  law : ℝ → CutoffLaw
  supported : ∀ j ∈ H.nodes, G.Supported (law j)
  accuracy : ∀ j ∈ H.nodes, ∀ ν, G.Supported ν →
    lam*((mixture D ν).moments .onAllocation).auxiliary (j+1/(2*lam)) ≤
      lam*((mixture D (law j)).moments .onAllocation).auxiliary (j+1/(2*lam))+ε

namespace ModelBGridRun

variable {D : Demand} {lam ε : ℝ} {G : IntervalGrid 1} {H : IntervalGrid (D.revenue D.monopolyQuantile)}
    (run : ModelBGridRun D lam ε G H)

def score (j : ℝ) : ℝ := ((mixture D (run.law j)).moments .onAllocation).payoff lam

def bestNode : ℝ := (H.nodes.exists_max_image run.score ⟨0,H.left⟩).choose

theorem best_spec : run.bestNode ∈ H.nodes ∧ ∀ j ∈ H.nodes, run.score j ≤ run.score run.bestNode :=
  (H.nodes.exists_max_image run.score ⟨0,H.left⟩).choose_spec

theorem best_supported : G.Supported (run.law run.bestNode) := run.supported _ run.best_spec.1

/-- Compare the best returned schedule with any grid law at its nearest outer node. -/
theorem grid_loss (hl : 0 < lam) (ν : CutoffLaw) (hν : G.Supported ν) :
    ((mixture D ν).moments .onAllocation).payoff lam ≤ run.score run.bestNode+lam*H.mesh^2/4+ε := by
  let Z := (mixture D ν).moments .onAllocation
  have hf := mixture_feasible D ν
  let μ : Icc 0 (D.revenue D.monopolyQuantile) := ⟨Z.mean,hf.mean_nonneg _,hf.mean_le_monopoly _⟩
  obtain ⟨j,hj,hnear⟩ := H.exists_near μ
  let Y := (mixture D (run.law j)).moments .onAllocation
  let s := j+1/(2*lam)
  have h₁ := Z.scalar_square hl s
  have h₂ := Y.scalar_square hl s
  have hs : s-1/(2*lam) = j := add_sub_cancel_right _ _
  rw [hs] at h₁ h₂
  have hacc : lam*Z.auxiliary s ≤ lam*Y.auxiliary s+ε := run.accuracy j hj ν hν
  have hbest : Y.payoff lam ≤ run.score run.bestNode := run.best_spec.2 j hj
  have hd : (j-Z.mean)^2 ≤ H.mesh^2/4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (j-Z.mean)) hnear 2
    rw [sq_abs] at hh
    change (j-Z.mean)^2 ≤ (H.mesh/2)^2 at hh
    linarith only [hh]
  have hn := mul_nonneg hl.le (sq_nonneg (j-Y.mean))
  have herr := mul_le_mul_of_nonneg_left hd hl.le
  change Z.payoff lam ≤ _
  linarith only [h₁,h₂,hacc,hbest,hn,herr]

/-- Global error of the best returned feasible mechanism with both grids and the actual demand modulus. -/
theorem approximation (hl : 0 < lam) :
    optimalValue D .onAllocation lam-run.score run.bestNode ∈ Icc 0 (gridError D lam G.mesh H.mesh ε) := by
  have hlo := (mixture_feasible D (run.law run.bestNode)).payoff_le_value .onAllocation hl.le
  refine ⟨sub_nonneg.mpr hlo,?_⟩
  obtain ⟨m,hm⟩ := optimal_schedule_exists D .onAllocation hl.le
  let ν := hm.1.cutoffLaw
  let ρ := G.roundedLaw ν
  have hrep : (m.moments .onAllocation).payoff lam = ((mixture D ν).moments .onAllocation).payoff lam :=
    congrArg (fun Z : Moments => Z.payoff lam) (hm.1.cutoffLaw_represents.moments _)
  have hg := contingent_payoff_error (mixture_feasible D ρ) (mixture_feasible D ν) hl.le
    (G.rounded_payment_L1 D ν) (G.rounded_allocation_L1 D ν)
  have h₁ := (abs_sub_le_iff.mp hg).2
  have h₂ := run.grid_loss hl ρ (G.roundedLaw_supported ν)
  rw [optimalValue_eq_of_optimal hm,hrep]
  unfold gridError
  linarith only [h₁,h₂]

end ModelBGridRun

/-- Distribution-level form of the displayed error bound. -/
theorem ValuationDistribution.modelB_grid_approximation (F : ValuationDistribution) {lam ε : ℝ} (hl : 0 < lam)
    {G : IntervalGrid 1} {H : IntervalGrid (F.demand.revenue F.demand.monopolyQuantile)}
    (run : ModelBGridRun F.demand lam ε G H) :
    optimalValue F.demand .onAllocation lam-run.score run.bestNode ∈
      Icc 0 (gridError F.demand lam G.mesh H.mesh ε) := run.approximation hl

/-- Convergence along arbitrary refinements and inner tolerances tending to zero. -/
theorem modelB_grid_converges {ι : Type*} {l : Filter ι} (D : Demand) {lam : ℝ} (hl : 0 < lam)
    {G : ι → IntervalGrid 1} {H : ι → IntervalGrid (D.revenue D.monopolyQuantile)} {ε : ι → ℝ}
    (run : ∀ i, ModelBGridRun D lam (ε i) (G i) (H i))
    (hG : Tendsto (fun i => (G i).mesh) l (𝓝 0)) (hH : Tendsto (fun i => (H i).mesh) l (𝓝 0))
    (he : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => (run i).score (run i).bestNode) l (𝓝 (optimalValue D .onAllocation lam)) := by
  have hω := D.tendsto_valueModulus hG (fun i => (G i).mesh_nonneg)
  have herr : Tendsto (fun i => gridError D lam (G i).mesh (H i).mesh (ε i)) l (𝓝 0) := by
    unfold gridError
    simpa using (((((hω.add (hG.const_mul (D.value 0))).const_mul (1+4*lam*D.value 0)).add
      (hG.const_mul (lam*(D.value 0)^2))).add (((hH.pow 2).const_mul lam).div_const 4)).add he)
  have hgap := squeeze_zero' (.of_forall fun i => ((run i).approximation hl).1)
    (.of_forall fun i => ((run i).approximation hl).2) herr
  simpa using (tendsto_const_nhds (x := optimalValue D .onAllocation lam)).sub hgap

end MV
