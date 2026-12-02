import MV.ModelBApproximation
import MV.ModelBDual
import Mathlib.MeasureTheory.Measure.Support

/-! # Existence of the finite-grid inner optimizers used in Theorem 6 -/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV

theorem IntervalGrid.supported_iff_support_subset (G : IntervalGrid 1) (ν : CutoffLaw) :
    G.Supported ν ↔ (ν : Measure Quantile).support ⊆ {t : Quantile | t.val ∈ G.nodes} := by
  constructor
  · exact fun h => Measure.support_subset_of_isClosed (G.nodes.finite_toSet.isClosed.preimage continuous_subtype_val) h
  · intro h
    filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Quantile))] with t ht
    exact h ht

/-- Grid support is closed for weak convergence of the cutoff law. -/
theorem IntervalGrid.isClosed_supported (G : IntervalGrid 1) : IsClosed {ν : CutoffLaw | G.Supported ν} := by
  let K := (G.nodes : Set ℝ)
  let d (t : Quantile) := Metric.infDist t.val K
  have hc : Continuous d := (Metric.continuous_infDist_pt K).comp continuous_subtype_val
  let W : C(Quantile,ℝ) := ⟨d,hc⟩
  have hzero (t : Quantile) : t.val ∈ G.nodes ↔ d t = 0 :=
    G.nodes.finite_toSet.isClosed.mem_iff_infDist_zero ⟨0,G.left⟩
  have eqset : {ν : CutoffLaw | G.Supported ν} = {ν : CutoffLaw | (∫ t, W t ∂(ν : Measure Quantile)) = 0} := by
    ext ν
    have hi := hc.integrable_of_hasCompactSupport (μ := (ν : Measure Quantile)) (HasCompactSupport.of_compactSpace _)
    change (∀ᵐ t ∂(ν : Measure Quantile), t.val ∈ G.nodes) ↔ (∫ t, d t ∂(ν : Measure Quantile)) = 0
    rw [integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => Metric.infDist_nonneg) hi]
    exact eventually_congr (.of_forall hzero)
  rw [eqset]
  exact isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap W) continuous_const

theorem grid_auxiliary_attained (D : Demand) (G : IntervalGrid 1) (s : ℝ) :
    ∃ ν : CutoffLaw, G.Supported ν ∧ ∀ ρ, G.Supported ρ →
      ((mixture D ρ).moments .onAllocation).auxiliary s ≤ ((mixture D ν).moments .onAllocation).auxiliary s := by
  let score (ν : CutoffLaw) := ((mixture D ν).moments .onAllocation).auxiliary s
  have hs : UpperSemicontinuous score := by
    intro ν c h
    have hf := mixture_feasible D ν
    have he := dualFunctional_conditionalPrice hf s
    have hc := continuous_dualFunctional_law hf.dualPrice s
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (he.trans_lt h))] with ρ hρ
    exact ((mixture_feasible D ρ).auxiliary_le_dualFunctional hf.dualPrice s).trans_lt hρ
  let K := {ν : CutoffLaw | G.Supported ν}
  have hK : K.Nonempty := ⟨_,G.roundedLaw_supported (diracCutoff ⊥)⟩
  obtain ⟨ν,hν,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hK G.isClosed_supported.isCompact
    (hs.upperSemicontinuousOn K)
  exact ⟨ν,hν,fun ρ hρ => hmax hρ⟩

/-- Exact grid solves meet the accuracy specification for every nonnegative tolerance. -/
theorem exists_modelB_grid_run (D : Demand) {lam ε : ℝ} (hl : 0 ≤ lam) (he : 0 ≤ ε)
    (G : IntervalGrid 1) (H : IntervalGrid (D.revenue D.monopolyQuantile)) : Nonempty (ModelBGridRun D lam ε G H) := by
  choose law hs hm using fun j : ℝ => grid_auxiliary_attained D G (j+1/(2*lam))
  exact ⟨⟨law,fun j _ => hs j,fun j _ ρ hρ =>
    (mul_le_mul_of_nonneg_left (hm j ρ hρ) hl).trans (le_add_of_nonneg_right he)⟩⟩

end MV
