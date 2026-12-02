import MV.Primitives
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Measure.Real

/-! # From the valuation distribution to inverse demand

The distribution is a probability law on the real line. The CDF below is its
actual mass on each closed lower half-line. Strictly positive interior density
makes the CDF an order isomorphism of the two closed support intervals. Smoothness
and the inverse derivative formula are needed only in their interiors.
-/

noncomputable section

open Set MeasureTheory

namespace MV

def valuationCdf (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Iic x)

/-- The distributional assumptions in Section 2. No endpoint density bound is imposed. -/
structure ValuationDistribution where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  top : ℝ
  top_pos : 0 < top
  cdf_zero : valuationCdf law 0 = 0
  cdf_top : valuationCdf law top = 1
  continuousOn : ContinuousOn (valuationCdf law) (Icc 0 top)
  smoothOn : ContDiffOn ℝ 2 (valuationCdf law) (Ioo 0 top)
  density_pos : ∀ x ∈ Ioo (0 : ℝ) top, 0 < deriv (valuationCdf law) x

attribute [instance] ValuationDistribution.probability

namespace ValuationDistribution

variable (G : ValuationDistribution)

abbrev F := valuationCdf G.law

theorem F_zero : G.F 0 = 0 := G.cdf_zero

theorem F_top : G.F G.top = 1 := G.cdf_top

theorem cdf_mono : Monotone G.F := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem cdf_mem (x : ℝ) : G.F x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  exact (measureReal_mono (μ := G.law) (subset_univ (Iic x))).trans_eq (by simp)

theorem cdf_strictMonoOn : StrictMonoOn G.F (Icc 0 G.top) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) G.continuousOn
  simpa only [interior_Icc] using G.density_pos

/-- The restriction of the CDF is an increasing bijection, including both endpoints. -/
def cdfOrderIso : Icc (0 : ℝ) G.top ≃o Quantile := by
  let f (x : Icc (0 : ℝ) G.top) : Quantile := ⟨G.F x, G.cdf_mem x⟩
  apply StrictMono.orderIsoOfSurjective f (fun x y h => G.cdf_strictMonoOn x.property y.property h)
  intro q
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc G.top_pos.le G.continuousOn
    (show q.1 ∈ Icc (G.F 0) (G.F G.top) by rw [G.F_zero, G.F_top]; exact q.property)
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem cdfOrderIso_apply (x : Icc (0 : ℝ) G.top) : (G.cdfOrderIso x).1 = G.F x := rfl

/-- The usual lower-quantile inverse, continuously extended beyond the unit interval. -/
def inverseCdf (u : ℝ) : ℝ := (G.cdfOrderIso.symm (projIcc 0 1 zero_le_one u)).1

theorem continuous_inverseCdf : Continuous G.inverseCdf :=
  continuous_subtype_val.comp (G.cdfOrderIso.symm.continuous.comp continuous_projIcc)

theorem inverseCdf_mem (u : ℝ) : G.inverseCdf u ∈ Icc 0 G.top :=
  (G.cdfOrderIso.symm (projIcc 0 1 zero_le_one u)).property

theorem cdf_inverseCdf {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : G.F (G.inverseCdf u) = u := by
  unfold inverseCdf
  rw [projIcc_of_mem _ hu, ← G.cdfOrderIso_apply, OrderIso.apply_symm_apply]

theorem inverseCdf_cdf {x : ℝ} (hx : x ∈ Icc 0 G.top) : G.inverseCdf (G.F x) = x := by
  apply G.cdf_strictMonoOn.injOn (G.inverseCdf_mem _) hx (G.cdf_inverseCdf (G.cdf_mem x))

private theorem inverseCdf_interior {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    G.inverseCdf u ∈ Ioo 0 G.top := by
  have h := G.inverseCdf_mem u
  have he := G.cdf_inverseCdf (Ioo_subset_Icc_self hu)
  constructor
  · exact lt_of_le_of_ne h.1 (fun e => by rw [← e, G.F_zero] at he; exact hu.1.ne he)
  · exact lt_of_le_of_ne h.2 (fun e => by rw [e, G.F_top] at he; exact hu.2.ne' he)

private def interiorHomeomorph : OpenPartialHomeomorph ℝ ℝ where
  toFun := G.F
  invFun := G.inverseCdf
  source := Ioo 0 G.top
  target := Ioo 0 1
  map_source' x hx := by
    constructor
    · rw [← G.F_zero]
      exact G.cdf_strictMonoOn (left_mem_Icc.mpr G.top_pos.le) (Ioo_subset_Icc_self hx) hx.1
    · rw [← G.F_top]
      exact G.cdf_strictMonoOn (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr G.top_pos.le) hx.2
  map_target' _ hu := G.inverseCdf_interior hu
  left_inv' _ hx := G.inverseCdf_cdf (Ioo_subset_Icc_self hx)
  right_inv' _ hu := G.cdf_inverseCdf (Ioo_subset_Icc_self hu)
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := G.continuousOn.mono Ioo_subset_Icc_self
  continuousOn_invFun := G.continuous_inverseCdf.continuousOn

private theorem cdf_smooth_at_inverse {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 G.F (G.inverseCdf u) :=
  (G.smoothOn (G.inverseCdf u) (G.inverseCdf_interior hu)).contDiffAt (isOpen_Ioo.mem_nhds (G.inverseCdf_interior hu))

theorem inverseCdf_smooth {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 2 G.inverseCdf u := by
  have hf := G.cdf_smooth_at_inverse hu
  exact G.interiorHomeomorph.contDiffAt_symm_deriv (G.density_pos _ (G.inverseCdf_interior hu)).ne'
    hu (hf.differentiableAt (by norm_num)).hasDerivAt hf

theorem hasDerivAt_inverseCdf {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt G.inverseCdf (deriv G.F (G.inverseCdf u))⁻¹ u := by
  exact G.interiorHomeomorph.hasDerivAt_symm hu (G.density_pos _ (G.inverseCdf_interior hu)).ne'
    ((G.cdf_smooth_at_inverse hu).differentiableAt (by norm_num)).hasDerivAt

/-- The paper's inverse demand, obtained from the valuation CDF. -/
def demand : Demand where
  value q := G.inverseCdf (1 - q)
  top_pos := by
    simpa only [sub_zero, ← G.F_top, G.inverseCdf_cdf (right_mem_Icc.mpr G.top_pos.le)] using G.top_pos
  bottom := by
    exact (congrArg G.inverseCdf ((sub_self (1 : ℝ)).trans G.F_zero.symm)).trans
      (G.inverseCdf_cdf (left_mem_Icc.mpr G.top_pos.le))
  continuousOn := (G.continuous_inverseCdf.comp (continuous_const.sub continuous_id)).continuousOn
  smoothOn := by
    intro q hq
    have h : 1 - q ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hq.1, hq.2]
    exact ((G.inverseCdf_smooth h).comp q (contDiffAt_const.sub contDiffAt_id)).contDiffWithinAt
  deriv_neg := by
    intro q hq
    have h : 1 - q ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hq.1, hq.2]
    have hd := (G.hasDerivAt_inverseCdf h).comp q ((hasDerivAt_id q).const_sub 1)
    exact hd.deriv.trans_lt (mul_neg_of_pos_of_neg (inv_pos.mpr (G.density_pos _ (G.inverseCdf_interior h))) neg_one_lt_zero)

theorem demand_top : G.demand.value 0 = G.top := by
  change G.inverseCdf (1 - 0) = G.top
  rw [sub_zero, ← G.F_top, G.inverseCdf_cdf (right_mem_Icc.mpr G.top_pos.le)]

theorem cdf_demand_value (q : Quantile) : G.F (G.demand.value q) = 1 - q.1 := by
  apply G.cdf_inverseCdf
  constructor <;> linarith [q.property.1, q.property.2]

theorem value_upperQuantile {x : ℝ} (hx : x ∈ Icc 0 G.top) : G.demand.value (1 - G.F x) = x := by
  change G.inverseCdf (1 - (1 - G.F x)) = x
  rw [sub_sub_cancel, G.inverseCdf_cdf hx]

end ValuationDistribution

end MV
