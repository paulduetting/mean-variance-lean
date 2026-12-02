import MV.RelaxedInteriorArc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The costate equation follows from stationarity of the global payoff -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff Interval

namespace MV

def modelBCostate (D : Demand) (m : Schedule) (lam q : ℝ) : ℝ :=
  (2*lam*m.conditionalPrice q-modelBRevenueWeight m lam)*D.kappa q -
    lam*(m.conditionalPrice q)^2/deriv D.value q

theorem SmoothModelBArc.costate_regular {D : Demand} {m : Schedule} {U : Set ℝ}
    (A : SmoothModelBArc D m U) (lam : ℝ) : ContDiffOn ℝ 1 (modelBCostate D m lam) U := by
  have hn (q : ℝ) (hq : q ∈ U) := (D.deriv_neg q (A.interior hq)).ne
  have hκ : ContDiffOn ℝ 1 D.kappa U := A.value_regular.div A.slope_regular hn
  exact (((contDiffOn_const.mul A.price_regular).sub contDiffOn_const).mul hκ).sub
    ((contDiffOn_const.mul (A.price_regular.pow 2)).div A.slope_regular hn)

/-- Every compactly supported state variation has zero derivative, so integration
by parts identifies the costate derivative pointwise on the open arc. -/
theorem modelB_costate_equation {D : Demand} {m : Schedule} {U : Set ℝ} {lam : ℝ}
    (A : SmoothModelBArc D m U) (hp : Integrable m.payment quantileMeasure)
    (hS : Integrable (PayRule.onAllocation.secondAt m) quantileMeasure)
    (stat : ModelBStationaryOn D m lam U) :
    ∀ q ∈ U, deriv (modelBCostate D m lam) q = modelBRevenueWeight m lam-2*lam*m.conditionalPrice q := by
  let γ := modelBCostate D m lam
  let K := modelBRevenueWeight m lam
  let r := m.conditionalPrice
  let L q := K-2*lam*r q
  have cγ : ContDiffOn ℝ 1 γ U := A.costate_regular lam
  have dγ : ContinuousOn (deriv γ) U := cγ.continuousOn_deriv_of_isOpen A.isOpen (by norm_num)
  have cr : ContinuousOn r U := A.price_regular.continuousOn
  have cL : ContinuousOn L U := continuousOn_const.sub (continuousOn_const.mul cr)
  have hzero : ∀ q ∈ U, deriv γ q-L q = 0 := by
    apply eq_zero_of_interior_test_integrals A.isOpen (dγ.sub cL)
    intro a b hab hsub η hη
    let h := stateAllocationDirection D η
    let k := statePaymentDirection D η
    let J q := 2*r q*k q-(r q)^2*h q
    obtain ⟨ch,ck⟩ := A.direction_continuous hη.1
    have cJ : ContinuousOn J U := ((continuousOn_const.mul cr).mul ck).sub ((cr.pow 2).mul ch)
    have ihk : IntervalIntegrable k volume a b := (ck.mono hsub).intervalIntegrable_of_Icc hab.le
    have iJ : IntervalIntegrable J volume a b := (cJ.mono hsub).intervalIntegrable_of_Icc hab.le
    have stat' : K*(∫ q in a..b, k q)-lam*(∫ q in a..b, J q) = 0 :=
      (A.payoff_patch_hasDerivAt (lam := lam) hab hsub hη hp hS).unique (stat a b hab hsub η hη)
    have station : (∫ q in a..b, γ q*deriv η q + L q*η q) = 0 := by
      calc
        _ = ∫ q in a..b, -(K*k q-lam*J q) := by
          apply intervalIntegral.integral_congr
          intro q _
          dsimp [γ,modelBCostate,Demand.kappa,L,K,r,k,h,J,statePaymentDirection,stateAllocationDirection]
          simp only [div_eq_mul_inv]
          ring
        _ = 0 := by
          rw [intervalIntegral.integral_neg,intervalIntegral.integral_sub (ihk.const_mul K) (iJ.const_mul lam),
            intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,stat',neg_zero]
    have iγ : IntervalIntegrable (deriv γ) volume a b := (dγ.mono hsub).intervalIntegrable_of_Icc hab.le
    have cη := hη.1.continuous_deriv (by simp)
    have iη : IntervalIntegrable (deriv η) volume a b := cη.intervalIntegrable _ _
    have intParts : (∫ q in a..b, deriv γ q*η q+γ q*deriv η q) = 0 := by
      have parts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
        (u := γ) (v := η) (u' := deriv γ) (v' := deriv η)
        ((uIcc_of_le hab.le).symm ▸ (cγ.continuousOn.mono hsub)) hη.1.continuous.continuousOn
        (fun q hq => ((cγ.contDiffAt (A.isOpen.mem_nhds (hsub (Ioo_subset_Icc_self
          (by simpa [min_eq_left hab.le,max_eq_right hab.le] using hq))))).differentiableAt (by norm_num)).hasDerivAt)
        (fun q _ => ((hη.1.differentiable (by simp)) q).hasDerivAt) iγ iη
      have ha : η a = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl a) (hη.2 ht).1)
      have hb : η b = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl b) (hη.2 ht).2)
      simpa only [ha,hb,mul_zero,sub_zero] using parts
    have c₁ := ((dγ.mono hsub).mul hη.1.continuous.continuousOn).add
      ((cγ.continuousOn.mono hsub).mul cη.continuousOn)
    have c₂ := ((cγ.continuousOn.mono hsub).mul cη.continuousOn).add ((cL.mono hsub).mul hη.1.continuous.continuousOn)
    calc
      _ = ∫ q in a..b, (deriv γ q*η q+γ q*deriv η q) - (γ q*deriv η q+L q*η q) := by
        apply intervalIntegral.integral_congr
        intro q _
        change (deriv γ q-L q)*η q = _
        ring
      _ = 0 := by
        have i₁ : IntervalIntegrable (fun q => deriv γ q*η q+γ q*deriv η q) volume a b :=
          c₁.intervalIntegrable_of_Icc hab.le
        have i₂ : IntervalIntegrable (fun q => γ q*deriv η q+L q*η q) volume a b :=
          c₂.intervalIntegrable_of_Icc hab.le
        rw [intervalIntegral.integral_sub i₁ i₂,intParts,station,sub_zero]
  exact fun q hq => sub_eq_zero.mp (hzero q hq)

end MV
