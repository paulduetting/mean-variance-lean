import MV.InteriorCostate
import MV.ValuationDistribution

/-! # Theorem 7: necessary differential equations on Model B interior arcs -/

noncomputable section
open Set MeasureTheory

namespace MV

/-- The price equation on the smooth open arc, using the mean of the entire schedule. -/
def ModelBInteriorPriceODE (D : Demand) (m : Schedule) (lam : ℝ) (U : Set ℝ) : Prop :=
  ∀ q ∈ U, deriv m.conditionalPrice q = deriv D.value q/(2*(m.conditionalPrice q-D.value q)) *
    (2*(m.conditionalPrice q-((m.moments .onAllocation).mean+1/(2*lam)))*(1+deriv D.kappa q) +
      (m.conditionalPrice q)^2*deriv (deriv D.value) q/(deriv D.value q)^2)

private theorem eliminate_costate {v d dd κ' r r' μ lam : ℝ} (hl : lam ≠ 0) (hd : d ≠ 0) (hslack : r-v ≠ 0)
    (h : 1+2*lam*μ-2*lam*r = (2*lam*r')*(v/d)+(2*lam*r-(1+2*lam*μ))*κ' -
      ((lam*(2*r*r'))*d-lam*r^2*dd)/d^2) :
    r' = d/(2*(r-v))*(2*(r-(μ+1/(2*lam)))*(1+κ')+r^2*dd/d^2) := by
  linear_combination (norm := (field_simp [hl,hd,hslack]; ring)) (d/(2*lam*(r-v)))*h

/-- Stationarity of the original payoff, together with the slack bounds, implies the price ODE. -/
theorem modelB_interior_price_ode {D : Demand} {m : Schedule} {U : Set ℝ} {lam : ℝ} (hl : 0 < lam)
    (A : SmoothModelBArc D m U) (hp : Integrable m.payment quantileMeasure)
    (hS : Integrable (PayRule.onAllocation.secondAt m) quantileMeasure) (stat : ModelBStationaryOn D m lam U) :
    ModelBInteriorPriceODE D m lam U := by
  intro q hq
  have hi := A.interior hq
  have hu := A.isOpen.mem_nhds hq
  have hr := ((A.price_regular.contDiffAt hu).differentiableAt (by norm_num)).hasDerivAt
  have hd := ((A.slope_regular.contDiffAt hu).differentiableAt (by norm_num)).hasDerivAt
  have hκ := (D.hasDerivAt_kappa hi).differentiableAt.hasDerivAt
  have h := (((hr.const_mul (2*lam)).sub_const (modelBRevenueWeight m lam)).mul hκ).sub
    (((hr.fun_pow 2).const_mul lam).div hd (D.deriv_neg q hi).ne)
  have he := h.deriv
  change deriv (modelBCostate D m lam) q = _ at he
  rw [modelB_costate_equation A hp hS stat q hq] at he
  apply eliminate_costate hl.ne' (D.deriv_neg q hi).ne (sub_ne_zero.mpr (A.price_slack q hq).2.ne)
  simpa only [modelBRevenueWeight,Demand.kappa,Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Nat.cast_ofNat,
    Nat.reduceSub,pow_one] using he

/-- For an IC candidate, integrability and the state equation follow from feasibility. -/
theorem Feasible.modelB_interior_price_ode {D : Demand} {m : Schedule} {U : Set ℝ} {lam : ℝ}
    (hm : Feasible D m) (hl : 0 < lam) (ho : IsOpen U) (hi : U ⊆ Ioo 0 1)
    (hx : ContDiffOn ℝ 1 m.allocation U) (hp : ContDiffOn ℝ 1 m.payment U)
    (hxU : ∀ q ∈ U, m.allocation q ∈ Ioo 0 1) (hrU : ∀ q ∈ U, m.conditionalPrice q ∈ Ioo 0 (D.value q))
    (stat : ModelBStationaryOn D m lam U) : ModelBInteriorPriceODE D m lam U :=
  MV.modelB_interior_price_ode hl (hm.smoothModelBArc ho hi hx hp hxU hrU) hm.payment_integrable
    (hm.contingent_second_integrable hm.allocation_integrable hm.payment_integrable) stat

/-- Both clauses of Theorem 7, from the paper's primitive valuation distribution. -/
theorem ValuationDistribution.modelB_interior_stationarity (F : ValuationDistribution) {lam : ℝ} (hl : 0 < lam) :
    (∀ m : Schedule, Feasible F.demand m →
      ∀ᵐ q ∂quantileMeasure, 0 < m.allocation q → m.conditionalPrice q < F.demand.value q →
        deriv m.allocation q/m.allocation q = deriv m.conditionalPrice q/(F.demand.value q-m.conditionalPrice q)) ∧
    (∀ (m : Schedule) (U : Set ℝ), SmoothModelBArc F.demand m U →
      Integrable m.payment quantileMeasure → Integrable (PayRule.onAllocation.secondAt m) quantileMeasure →
      ModelBStationaryOn F.demand m lam U → ModelBInteriorPriceODE F.demand m lam U) := by
  refine ⟨fun m hm => ?_,fun _ _ A hp hS hs => modelB_interior_price_ode hl A hp hS hs⟩
  filter_upwards [hm.modelB_allocation_ode_ae] with q h hx hr
  exact (h hx hr).2.2

end MV
