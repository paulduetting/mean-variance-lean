import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! # Localizing the first variation on an open real interval -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace MV

def InteriorTest (η : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ tsupport η ⊆ Ioo a b

/-- A continuous residual integrates to zero against all smooth interior tests only if it vanishes. -/
theorem eq_zero_of_interior_test_integrals {U : Set ℝ} {f : ℝ → ℝ} (ho : IsOpen U)
    (hc : ContinuousOn f U)
    (hz : ∀ a b, a < b → Icc a b ⊆ U → ∀ η, InteriorTest η a b →
      (∫ t in a..b, f t*η t) = 0) (q : ℝ) (hq : q ∈ U) : f q = 0 := by
  by_contra hne
  have hp : 0 < f q*f q := mul_self_pos.mpr hne
  have hev : ∀ᶠ t in 𝓝 q, t ∈ U ∧ 0 < f t*f q := by
    filter_upwards [ho.mem_nhds hq, (((hc.continuousAt (ho.mem_nhds hq)).mul_const (f q)).eventually (lt_mem_nhds hp))] with t ht h
    exact ⟨ht,h⟩
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hev
  let a := q-r/2
  let b := q+r/2
  have hab : a < b := by dsimp [a,b]; linarith
  have sub (t : ℝ) (ht : t ∈ Icc a b) : t ∈ U ∧ 0 < f t*f q := by
    apply hrsub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    obtain ⟨hl,hh⟩ := ht
    dsimp [a,b] at hl hh
    constructor <;> linarith
  let ψ : ContDiffBump q := ⟨r/8,r/4,by linarith,by linarith⟩
  have supp : tsupport (fun t => f q*ψ t) ⊆ Ioo a b := by
    intro t ht
    have ht' := tsupport_mul_subset_right (f := fun _ : ℝ => f q) (g := (ψ : ℝ → ℝ)) ht
    rw [ψ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht'
    change -(r/4) ≤ t-q ∧ t-q ≤ r/4 at ht'
    constructor <;> dsimp [a,b] <;> linarith [ht'.1,ht'.2]
  have hsub : Icc a b ⊆ U := fun t ht => (sub t ht).1
  have hs := hz a b hab hsub (fun t => f q*ψ t) ⟨contDiff_const.mul ψ.contDiff,supp⟩
  have hpos : 0 < ∫ t in a..b, f t*(f q*ψ t) := by
    apply intervalIntegral.integral_pos hab ((hc.mono hsub).mul (continuousOn_const.mul (ψ.contDiff (n := 1)).continuous.continuousOn))
    · intro t ht
      rw [← mul_assoc]
      exact mul_nonneg (sub t ⟨ht.1.le,ht.2⟩).2.le ψ.nonneg
    · refine ⟨q,⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩,?_⟩
      simpa [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)] using hp
  exact (ne_of_gt hpos) hs

end MV
