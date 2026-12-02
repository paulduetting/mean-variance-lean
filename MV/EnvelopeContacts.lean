import MV.ReciprocalEnvelope
import Mathlib.Analysis.Calculus.Darboux

/-! # Contact and affine intervals of the reciprocal-value envelope -/

noncomputable section
open Set Filter Topology

namespace MV
namespace Demand

variable (D : Demand)

private theorem affine_comparison {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {a b m k : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b)
    (ea : f a = m*a+k) (eb : f b = m*b+k) {x : ℝ} (hx : x ∈ s) :
    (x ∈ Icc a b → f x ≤ m*x+k) ∧ (x ∉ Icc a b → m*x+k ≤ f x) := by
  let g (y : ℝ) := f y+(-m*y+(-k))
  have hg : ConvexOn ℝ s g := hf.add (affine_convexOn s hf.1 (-m) (-k))
  have hga : g a=0 := by dsimp [g]; rw [ea]; ring
  have hgb : g b=0 := by dsimp [g]; rw [eb]; ring
  constructor
  · rintro ⟨hax,hxb⟩
    rcases hax.eq_or_lt with rfl | hax
    · exact ea.le
    rcases hxb.eq_or_lt with rfl | hxb
    · exact eb.le
    have h := hg.secant_mono_aux1 ha hb hax hxb
    rw [hga,hgb,mul_zero,mul_zero,add_zero] at h
    have hn := nonpos_of_mul_nonpos_right h (sub_pos.mpr hab)
    dsimp [g] at hn
    linarith only [hn]
  · intro hn
    have hpos : 0 ≤ g x := by
      by_cases hxa : x < a
      · have h := hg.secant_mono_aux1 hx hb hxa hab
        rw [hga,hgb,mul_zero,mul_zero,add_zero] at h
        exact nonneg_of_mul_nonneg_right h (sub_pos.mpr hab)
      · have hbx : b < x := lt_of_not_ge (fun he => hn ⟨le_of_not_gt hxa,he⟩)
        have h := hg.secant_mono_aux1 ha hx hab hbx
        rw [hga,hgb,mul_zero,mul_zero,zero_add] at h
        exact nonneg_of_mul_nonneg_right h (sub_pos.mpr hab)
    dsimp [g] at hpos
    linarith only [hpos]

/-- At a strict gap, a short secant is itself a global affine minorant.
Maximality therefore gives equality with that secant on a neighborhood. -/
theorem reciprocalEnvelope_affine_near {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hgap : D.reciprocalEnvelope x < D.reciprocalObstacle x) :
    ∃ m k : ℝ, D.reciprocalEnvelope =ᶠ[𝓝 x] (fun y => m*y+k) := by
  obtain ⟨z,hC,hH⟩ := exists_between hgap
  have U := isOpen_Ioo.mem_nhds hx
  have hsmall := (D.reciprocalEnvelope_continuousInterior.continuousAt U).eventually (Iio_mem_nhds hC)
  have hlarge := (D.reciprocalObstacle_smooth.continuousOn.continuousAt U).eventually (Ioi_mem_nhds hH)
  obtain ⟨a,b,_,hnh,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem (inter_mem U hsmall) hlarge)
  have hi := Icc_mem_nhds_iff.mp hnh
  have hab := hi.1.trans hi.2
  have ha := hsub (left_mem_Icc.mpr hab.le)
  have hb := hsub (right_mem_Icc.mpr hab.le)
  let m := (D.reciprocalEnvelope b-D.reciprocalEnvelope a)/(b-a)
  let k := D.reciprocalEnvelope a-m*a
  have ea : D.reciprocalEnvelope a=m*a+k := by dsimp [k]; ring
  have eb : D.reciprocalEnvelope b=m*b+k := by
    have he : m*(b-a)=D.reciprocalEnvelope b-D.reciprocalEnvelope a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    dsimp [k]
    linarith only [he]
  have cmp := @affine_comparison _ _ D.reciprocalEnvelope_isMinorant.1 a b m k
    ⟨ha.1.1.1.le,ha.1.1.2⟩ ⟨hb.1.1.1.le,hb.1.1.2⟩ hab ea eb
  have hm : D.IsReciprocalMinorant (fun y => m*y+k) := by
    refine ⟨affine_convexOn _ (convex_Ico _ _) _ _,?_⟩
    intro y hy
    by_cases hy' : y ∈ Icc a b
    · have hL : m*y+k ≤ max (D.reciprocalEnvelope a) (D.reciprocalEnvelope b) := by
        rcases le_or_gt 0 m with hs | hs
        · apply le_trans _ (le_max_right _ _)
          rw [eb]
          exact add_le_add (mul_le_mul_of_nonneg_left hy'.2 hs) le_rfl
        · apply le_trans _ (le_max_left _ _)
          rw [ea]
          exact add_le_add (mul_le_mul_of_nonpos_left hy'.1 hs.le) le_rfl
      exact hL.trans ((max_lt ha.1.2 hb.1.2).le.trans (hsub hy').2.le)
    · exact ((cmp hy).2 hy').trans (D.reciprocalEnvelope_isMinorant.2 _ hy)
  refine ⟨m,k,?_⟩
  filter_upwards [hnh] with y hy
  have hdomain : y ∈ Ico (0:ℝ) 1 := ⟨(hsub hy).1.1.1.le,(hsub hy).1.1.2⟩
  exact le_antisymm ((cmp hdomain).1 hy) (D.minorant_le_envelope hm hdomain)

/-- At a smooth contact the left and right derivatives of the convex minorant
both equal the derivative of the obstacle. -/
theorem reciprocalEnvelope_deriv_contact {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (he : D.reciprocalEnvelope x = D.reciprocalObstacle x) :
    HasDerivAt D.reciprocalEnvelope (deriv D.reciprocalObstacle x) x := by
  let C := D.reciprocalEnvelope
  let H := D.reciprocalObstacle
  have hi : x ∈ interior (Ico (0:ℝ) 1) := by simpa only [interior_Ico] using hx
  have hc := D.reciprocalEnvelope_isMinorant.1
  have hH := ((D.reciprocalObstacle_smooth.differentiableOn (by norm_num) x hx).differentiableAt
    (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hL := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio x) (by simp)).mp (hc.hasDerivWithinAt_leftDeriv_of_mem_interior hi)
  have hR := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (by simp)).mp (hc.hasDerivWithinAt_rightDeriv_of_mem_interior hi)
  obtain ⟨hHL,hHR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hH
  have hLbound : deriv H x ≤ derivWithin C (Iio x) x := by
    apply le_of_tendsto_of_tendsto hHL hL
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)] with y hy hy'
    rw [slope_def_field,slope_def_field,he]
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (sub_le_sub_right (D.reciprocalEnvelope_isMinorant.2 y ⟨hy'.1.le,hy'.2⟩) _) (inv_nonpos.mpr (sub_nonpos.mpr (le_of_lt hy)))
  have hRbound : derivWithin C (Ioi x) x ≤ deriv H x := by
    apply le_of_tendsto_of_tendsto hR hHR
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)] with y hy hy'
    rw [slope_def_field,slope_def_field,he]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (D.reciprocalEnvelope_isMinorant.2 y ⟨hy'.1.le,hy'.2⟩) _) (sub_nonneg.mpr (le_of_lt hy))
  have hlr := hc.leftDeriv_le_rightDeriv_of_mem_interior hi
  exact hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(le_antisymm (hlr.trans hRbound) hLbound) ▸ hL,(le_antisymm hRbound (hLbound.trans hlr)) ▸ hR⟩

theorem envelopeSlope_hasDeriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt D.reciprocalEnvelope (D.envelopeSlope x) x := by
  rcases (D.reciprocalEnvelope_isMinorant.2 x ⟨hx.1.le,hx.2⟩).lt_or_eq with h | h
  · obtain ⟨m,k,ha⟩ := D.reciprocalEnvelope_affine_near hx h
    exact (((((hasDerivAt_id x).const_mul m).add_const k).congr_of_eventuallyEq ha).differentiableAt).hasDerivAt
  · exact (D.reciprocalEnvelope_deriv_contact hx h).differentiableAt.hasDerivAt

theorem envelopeSlope_monotone : MonotoneOn D.envelopeSlope (Ioo 0 1) :=
  (D.reciprocalEnvelope_isMinorant.1.subset (fun _ h => ⟨h.1.le,h.2⟩) (convex_Ioo _ _)).monotoneOn_deriv
    (fun _ h => (D.envelopeSlope_hasDeriv h).differentiableAt)

theorem envelopeSlope_locally_constant {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hg : D.reciprocalEnvelope x < D.reciprocalObstacle x) :
    D.envelopeSlope =ᶠ[𝓝 x] (fun _ => D.envelopeSlope x) := by
  obtain ⟨m,k,he⟩ := D.reciprocalEnvelope_affine_near hx hg
  have hc (y : ℝ) : deriv (fun t : ℝ => m*t+k) y = m := by
    simpa using (((hasDerivAt_id y).const_mul m).add_const k).deriv
  have h := he.deriv
  have hm : D.envelopeSlope x=m := he.deriv_eq.trans (hc x)
  filter_upwards [h] with y hy
  exact (hy.trans (hc y)).trans hm.symm

end Demand
end MV
