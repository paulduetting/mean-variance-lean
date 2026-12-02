import MV.ReciprocalEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Reciprocal-value curvature and the risk-regularity condition -/

noncomputable section
open Set Filter Topology

namespace MV.Demand
variable (D : Demand)

/-- The manuscript's inverse log-derivative of value. -/
def kappa (q : ℝ) : ℝ := D.value q / deriv D.value q

/-- The slope of reciprocal value in the interior. -/
def reciprocalValueSlope (q : ℝ) : ℝ := -deriv D.value q / D.value q ^ 2

def TailRiskRegular : Prop :=
  ∀ q ∈ Ico D.monopolyQuantile.val 1, 0 ≤ 1 + deriv D.kappa q

def RiskRegular : Prop := ∀ q ∈ Ioo (0:ℝ) 1, 0 ≤ 1 + deriv D.kappa q

theorem tail_subset_interior : Ico D.monopolyQuantile.val 1 ⊆ Ioo (0:ℝ) 1 :=
  fun _ h => ⟨D.monopolyQuantile_mem_Ioo.1.trans_le h.1,h.2⟩

theorem tailRiskRegular_of_global (h : D.RiskRegular) : D.TailRiskRegular :=
  fun q hq => h q (D.tail_subset_interior hq)

theorem value_pos_interior {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : 0 < D.value q :=
  D.value_pos_of_lt_one (q := ⟨q,hq.1.le,hq.2.le⟩) hq.2

theorem kappa_neg {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : D.kappa q < 0 :=
  div_neg_of_pos_of_neg (D.value_pos_interior hq) (D.deriv_neg q hq)

theorem reciprocalValueSlope_pos {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : 0 < D.reciprocalValueSlope q :=
  div_pos (neg_pos.mpr (D.deriv_neg q hq)) (sq_pos_of_pos (D.value_pos_interior hq))

private theorem value_deriv_differentiableAt {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (deriv D.value) q := by
  have h : ContDiffOn ℝ 1 (deriv D.value) (Ioo 0 1) := D.smoothOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact (h.contDiffAt (isOpen_Ioo.mem_nhds hq)).differentiableAt (by norm_num)

theorem hasDerivAt_kappa {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt D.kappa (1 - D.value q * deriv (deriv D.value) q / (deriv D.value q)^2) q := by
  have hv' := (D.deriv_neg q hq).ne
  have h := (D.differentiableAt_value hq).hasDerivAt.div (D.value_deriv_differentiableAt hq).hasDerivAt hv'
  convert h using 1
  field_simp

theorem hasDerivAt_reciprocalObstacle {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt D.reciprocalObstacle (D.reciprocalValueSlope q) q := by
  apply ((D.differentiableAt_value hq).hasDerivAt.inv (D.value_pos_interior hq).ne').congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq.1] with t ht
  simp only [reciprocalObstacle,if_neg (show (0:ℝ)<t from ht).ne',Pi.inv_apply]

/-- The curvature identity uses only the two interior derivatives in Section 2. -/
theorem hasDerivAt_reciprocalValueSlope {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt D.reciprocalValueSlope
      ((deriv D.value q)^2 / (D.value q)^3 * (1 + deriv D.kappa q)) q := by
  have hv := (D.value_pos_interior hq).ne'
  have hv' := (D.deriv_neg q hq).ne
  have h := (D.value_deriv_differentiableAt hq).hasDerivAt.neg.div
    ((D.differentiableAt_value hq).hasDerivAt.fun_pow 2) (pow_ne_zero _ hv)
  convert h using 1
  rw [(D.hasDerivAt_kappa hq).deriv,Pi.neg_apply]
  field_simp
  ring

theorem reciprocalObstacle_curvature {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    deriv (deriv D.reciprocalObstacle) q =
      (deriv D.value q)^2 / (D.value q)^3 * (1 + deriv D.kappa q) := by
  apply ((D.hasDerivAt_reciprocalValueSlope hq).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
  exact (D.hasDerivAt_reciprocalObstacle ht).deriv

/-- The derivative of the positive slope also gives the integrating factor for the screening ODE. -/
theorem hasDerivAt_reciprocalValueSlope_ode {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt D.reciprocalValueSlope
      (-D.reciprocalValueSlope q * (1 + deriv D.kappa q) / D.kappa q) q := by
  convert D.hasDerivAt_reciprocalValueSlope hq using 1
  unfold reciprocalValueSlope kappa
  field_simp [(D.value_pos_interior hq).ne', (D.deriv_neg q hq).ne]

theorem tail_convex_of_open_curvature (hr : ∀ q ∈ Ioo D.monopolyQuantile.val 1, 0 ≤ 1 + deriv D.kappa q) :
    ConvexOn ℝ (Ico D.monopolyQuantile.val 1) D.reciprocalObstacle := by
  have hsub : interior (Ico D.monopolyQuantile.val 1) ⊆ Ioo (0:ℝ) 1 := interior_subset.trans D.tail_subset_interior
  have hh : ContDiffOn ℝ 1 (deriv D.reciprocalObstacle) (Ioo 0 1) :=
    D.reciprocalObstacle_smooth.deriv_of_isOpen isOpen_Ioo (by norm_num)
  apply convexOn_of_deriv2_nonneg (convex_Ico _ _) (D.reciprocalObstacle_smooth.continuousOn.mono D.tail_subset_interior)
    ((D.reciprocalObstacle_smooth.differentiableOn (by norm_num)).mono hsub)
    ((hh.differentiableOn (by norm_num)).mono hsub)
  intro q hq
  change 0 ≤ deriv (deriv D.reciprocalObstacle) q
  rw [D.reciprocalObstacle_curvature (hsub hq)]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (pow_pos (D.value_pos_interior (hsub hq)) _).le)
    (hr q (by simpa only [interior_Ico] using hq))

/-- The equivalence includes the left endpoint of the half-open tail. -/
theorem tail_convex_iff_riskRegular :
    ConvexOn ℝ (Ico D.monopolyQuantile.val 1) D.reciprocalObstacle ↔ D.TailRiskRegular := by
  let S := Ico D.monopolyQuantile.val 1
  have hin {q : ℝ} (hq : q ∈ S) := D.tail_subset_interior hq
  have hh : ContDiffOn ℝ 1 (deriv D.reciprocalObstacle) (Ioo 0 1) :=
    D.reciprocalObstacle_smooth.deriv_of_isOpen isOpen_Ioo (by norm_num)
  constructor
  · intro hc q hq
    have mono := hc.monotoneOn_deriv (fun _ h => (D.hasDerivAt_reciprocalObstacle (hin h)).differentiableAt)
    have hn : 0 ≤ derivWithin (deriv D.reciprocalObstacle) S q := mono.derivWithin_nonneg
    have diff := (hh.contDiffAt (isOpen_Ioo.mem_nhds (hin hq))).differentiableAt (by norm_num)
    rw [diff.derivWithin (uniqueDiffOn_Ico _ _ q hq),D.reciprocalObstacle_curvature (hin hq)] at hn
    exact nonneg_of_mul_nonneg_right hn (div_pos (sq_pos_of_ne_zero (D.deriv_neg _ (hin hq)).ne)
      (pow_pos (D.value_pos_interior (hin hq)) _))
  · exact fun hr => D.tail_convex_of_open_curvature (fun q hq => hr q (Ioo_subset_Ico_self hq))

end MV.Demand
