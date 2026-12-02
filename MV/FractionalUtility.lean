import MV.ExpectedUtility
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # A family of utilities detecting nonconcave revenue tails

On nonnegative payments the marginal utility of `z / (1 + k z)` is
`1 / (1 + k z)²`. Its secant slopes give strict concavity whenever `k > 0`.
-/

noncomputable section

open Set

namespace MV

def fractionalUtility (k z : ℝ) : ℝ := z / (1 + k * z)

@[simp] theorem fractionalUtility_zero (k : ℝ) : fractionalUtility k 0 = 0 := by
  simp [fractionalUtility]

@[simp] theorem fractionalUtility_zero_parameter (z : ℝ) : fractionalUtility 0 z = z := by
  simp [fractionalUtility]

theorem fractionalUtility_den_pos {k z : ℝ} (hk : 0 ≤ k) (hz : 0 ≤ z) : 0 < 1 + k * z :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk hz)

theorem fractionalUtility_sub {k x y : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fractionalUtility k y - fractionalUtility k x = (y - x) / ((1 + k * x) * (1 + k * y)) := by
  unfold fractionalUtility
  field_simp [(fractionalUtility_den_pos hk hx).ne', (fractionalUtility_den_pos hk hy).ne']
  ring

private theorem fractionalUtility_slope {k x y : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (hxy : x < y) :
    (fractionalUtility k y - fractionalUtility k x) / (y - x) = 1 / ((1 + k * x) * (1 + k * y)) := by
  rw [fractionalUtility_sub hk hx (hx.trans hxy.le)]
  field_simp [(sub_pos.mpr hxy).ne']

theorem fractionalUtility_strictConcave {k : ℝ} (hk : 0 < k) :
    StrictConcaveOn ℝ (Ici 0) (fractionalUtility k) := by
  apply strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ici _)
  intro x y z hx _ hxy hyz
  have hy : 0 ≤ y := le_trans hx hxy.le
  rw [fractionalUtility_slope hk.le hy hyz, fractionalUtility_slope hk.le hx hxy]
  apply one_div_lt_one_div_of_lt (mul_pos (fractionalUtility_den_pos hk.le hx) (fractionalUtility_den_pos hk.le hy))
  rw [mul_comm (1 + k * x)]
  exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left (hxy.trans hyz) hk) 1)
    (fractionalUtility_den_pos hk.le hy)

theorem fractionalUtility_admissible {k : ℝ} (hk : 0 < k) : AdmissibleUtility (fractionalUtility k) := by
  refine ⟨?_, (fractionalUtility_strictConcave hk).concaveOn, ?_⟩
  · intro x hx y hy hxy
    exact sub_nonneg.mp ((fractionalUtility_sub hk.le hx hy).symm ▸
      div_nonneg (sub_nonneg.mpr hxy) (mul_pos (fractionalUtility_den_pos hk.le hx) (fractionalUtility_den_pos hk.le hy)).le)
  · exact (continuousWithinAt_id.div (continuousWithinAt_const.add
      (continuousWithinAt_const.mul continuousWithinAt_id)) (by simp)).congr (fun _ _ => rfl) rfl

theorem hasDerivAt_fractionalUtility {k z : ℝ} (hk : 0 ≤ k) (hz : 0 ≤ z) :
    HasDerivAt (fractionalUtility k) (1 / (1 + k * z) ^ 2) z := by
  have hd := (hasDerivAt_id z).div ((hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id z).const_mul k))
    (show 1 + k * id z ≠ 0 from (fractionalUtility_den_pos hk hz).ne')
  convert hd using 1
  simp
  ring

end MV
