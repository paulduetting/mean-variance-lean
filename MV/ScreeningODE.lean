import MV.ReciprocalCurvature
import Mathlib.Analysis.Calculus.MeanValue

/-! # All solutions of the Model A screening ODE on an open interval -/

noncomputable section
open Set Filter Topology

namespace MV.Demand
variable (D : Demand)

/-- A classical solution of the manuscript's payment equation on the specified set. -/
def SolvesScreeningODE (s : ℝ) (p : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ q ∈ U, HasDerivAt p (-(p q-s)*(1+deriv D.kappa q)/D.kappa q) q

/-- One integration constant works on the whole connected set, including for the constant solution. -/
theorem screeningODE_iff_closedForm {s : ℝ} {p : ℝ → ℝ} {U : Set ℝ}
    (ho : IsOpen U) (hc : IsPreconnected U) (hsub : U ⊆ Ioo (0:ℝ) 1) :
    D.SolvesScreeningODE s p U ↔ ∃ K : ℝ, ∀ q ∈ U, p q = s + K*deriv D.value q/(D.value q)^2 := by
  constructor
  · intro hp
    let f q := (p q-s)/D.reciprocalValueSlope q
    have df (q : ℝ) (hq : q ∈ U) : HasDerivAt f 0 q := by
      have hi := hsub hq
      have h := ((hp q hq).sub_const s).div (D.hasDerivAt_reciprocalValueSlope_ode hi)
        (D.reciprocalValueSlope_pos hi).ne'
      convert h using 1
      dsimp
      ring
    obtain ⟨t,ht⟩ := ho.exists_is_const_of_deriv_eq_zero hc
      (fun q hq => (df q hq).differentiableAt.differentiableWithinAt) (fun q hq => (df q hq).deriv)
    refine ⟨-t,fun q hq => ?_⟩
    have h := (div_eq_iff (D.reciprocalValueSlope_pos (hsub hq)).ne').mp (ht q hq)
    simp only [reciprocalValueSlope,div_eq_mul_inv] at h ⊢
    linarith only [h]
  · rintro ⟨K,hK⟩ q hq
    have he : p =ᶠ[𝓝 q] (fun x => s+(-K)*D.reciprocalValueSlope x) := by
      filter_upwards [ho.mem_nhds hq] with x hx
      rw [hK x hx,reciprocalValueSlope]
      ring
    have h := (((D.hasDerivAt_reciprocalValueSlope_ode (hsub hq)).const_mul (-K)).const_add s).congr_of_eventuallyEq he
    convert h using 1
    rw [he.eq_of_nhds]
    ring

/-- A continuous allocation on a closed screening interval is determined by its interior derivative and right boundary value. -/
theorem allocation_eq_of_screening_derivative {a b : ℝ} {x y p : ℝ → ℝ}
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b)) (hend : x b = y b)
    (dx : ∀ t ∈ Ioo a b, HasDerivAt x (deriv p t / D.value t) t)
    (dy : ∀ t ∈ Ioo a b, HasDerivAt y (deriv p t / D.value t) t) : EqOn x y (Icc a b) := by
  intro q hq
  rcases hq.2.lt_or_eq with hqb | rfl
  · have hsub : Icc q b ⊆ Icc a b := Icc_subset_Icc_left hq.1
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope (fun u => x u-y u) (fun _ => 0) hqb
      ((hx.sub hy).mono hsub) (fun u hu => by
        have hi : u ∈ Ioo a b := ⟨hq.1.trans_lt hu.1,hu.2⟩
        simpa only [sub_self] using (dx u hi).sub (dy u hi))
    rw [hend,sub_self] at ht
    linarith only [(eq_div_iff (sub_pos.mpr hqb).ne').mp ht]
  · exact hend

end MV.Demand
