import MV.AuxiliaryMenu
import Mathlib.Analysis.Calculus.Monotone

/-! # Almost-everywhere allocation identity in Theorem 7 -/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

theorem Feasible.truthfulUtility_eq_allocation_surplus {D : Demand} {m : Schedule}
    (hm : Feasible D m) (q : Quantile) :
    m.truthfulUtility D q = m.allocation q*(D.value q-m.conditionalPrice q) := by
  unfold Schedule.truthfulUtility
  rw [← hm.conditionalPrice_mul_allocation q]
  ring

theorem Feasible.price_lt_iff_utility_pos {D : Demand} {m : Schedule} (hm : Feasible D m)
    (q : Quantile) (hx : 0 < m.allocation q) :
    m.conditionalPrice q < D.value q ↔ 0 < m.truthfulUtility D q := by
  rw [hm.truthfulUtility_eq_allocation_surplus, mul_pos_iff_of_pos_left hx, sub_pos]

private theorem ae_differentiable_of_antitone {f : ℝ → ℝ} (hf : AntitoneOn f (Icc 0 1)) :
    ∀ᵐ q ∂quantileMeasure, DifferentiableAt ℝ f q := by
  have hn : MonotoneOn (fun q => -f q) (Icc 0 1) := fun _ ha _ hb h => neg_le_neg (hf ha hb h)
  filter_upwards [hn.ae_differentiableWithinAt measurableSet_Icc, ae_quantile_interior] with q hq hi
  simpa using (hq.differentiableAt (Icc_mem_nhds hi.1 hi.2)).neg

/-- The differential identity is valid for every IC schedule, including schedules with jumps. -/
theorem Feasible.modelB_allocation_ode_ae {D : Demand} {m : Schedule} (hm : Feasible D m) :
    ∀ᵐ q ∂quantileMeasure, 0 < m.allocation q → m.conditionalPrice q < D.value q →
      DifferentiableAt ℝ m.allocation q ∧ DifferentiableAt ℝ m.conditionalPrice q ∧
        deriv m.allocation q/m.allocation q = deriv m.conditionalPrice q/(D.value q-m.conditionalPrice q) := by
  filter_upwards [ae_differentiable_of_antitone hm.allocation_antitoneOn,
    ae_differentiable_of_antitone hm.conditionalPrice_antitoneOn, ae_quantile_interior] with q hx hr hi
  intro hpos hslack
  refine ⟨hx,hr,?_⟩
  have hprod := hx.hasDerivAt.mul ((D.differentiableAt_value hi).hasDerivAt.sub hr.hasDerivAt)
  have he : m.truthfulUtility D =ᶠ[𝓝 q] fun t => m.allocation t*(D.value t-m.conditionalPrice t) := by
    filter_upwards [Icc_mem_nhds hi.1 hi.2] with t ht
    exact hm.truthfulUtility_eq_allocation_surplus ⟨t,ht⟩
  have hu := hprod.congr_of_eventuallyEq he
  have hd := uniqueDiffOn_Ici q q (show q ∈ Ici q from le_refl q)
  have h := ((hm.hasDerivWithinAt_truthfulUtility hi hx.continuousAt.continuousWithinAt).derivWithin hd).symm.trans
    (hu.hasDerivWithinAt.derivWithin hd)
  simp only [Pi.sub_apply] at h
  rw [div_eq_div_iff hpos.ne' (sub_pos.mpr hslack).ne']
  linarith only [h]

end MV
