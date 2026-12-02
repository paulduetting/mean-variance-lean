import MV.InteriorIC
import MV.InteriorTestFunctions
import MV.InteriorVariation
import MV.ReciprocalCurvature
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Stationarity and admissible variations of the utility state -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace MV

structure SmoothModelBArc (D : Demand) (m : Schedule) (U : Set ℝ) : Prop where
  isOpen : IsOpen U
  interior : U ⊆ Ioo 0 1
  allocation : ContDiffOn ℝ 1 m.allocation U
  payment : ContDiffOn ℝ 1 m.payment U
  allocation_slack : ∀ q ∈ U, m.allocation q ∈ Ioo 0 1
  price_slack : ∀ q ∈ U, m.conditionalPrice q ∈ Ioo 0 (D.value q)
  state : ∀ q ∈ U, HasDerivAt (m.truthfulUtility D) (m.allocation q*deriv D.value q) q

theorem Feasible.smoothModelBArc {D : Demand} {m : Schedule} {U : Set ℝ} (hm : Feasible D m)
    (ho : IsOpen U) (hi : U ⊆ Ioo 0 1) (hx : ContDiffOn ℝ 1 m.allocation U)
    (hp : ContDiffOn ℝ 1 m.payment U) (hxU : ∀ q ∈ U, m.allocation q ∈ Ioo 0 1)
    (hrU : ∀ q ∈ U, m.conditionalPrice q ∈ Ioo 0 (D.value q)) : SmoothModelBArc D m U := by
  refine ⟨ho,hi,hx,hp,hxU,hrU,?_⟩
  intro q hq
  have nh := ho.mem_nhds hq
  have dx := (hx.contDiffAt nh).differentiableAt (by norm_num)
  have dp := (hp.contDiffAt nh).differentiableAt (by norm_num)
  have du : DifferentiableAt ℝ (m.truthfulUtility D) q := ((D.differentiableAt_value (hi hq)).mul dx).sub dp
  have hd := uniqueDiffOn_Ici q q (show q ∈ Ici q from le_refl q)
  have e := (du.hasDerivAt.hasDerivWithinAt.derivWithin hd).symm.trans
    ((hm.hasDerivWithinAt_truthfulUtility (hi hq) dx.continuousAt.continuousWithinAt).derivWithin hd)
  exact du.hasDerivAt.congr_deriv (e.trans (mul_comm _ _))

def stateAllocationDirection (D : Demand) (η : ℝ → ℝ) (q : ℝ) : ℝ := deriv η q/deriv D.value q

def statePaymentDirection (D : Demand) (η : ℝ → ℝ) (q : ℝ) : ℝ :=
  D.value q*stateAllocationDirection D η q-η q

def Schedule.statePatch (m : Schedule) (D : Demand) (a b : ℝ) (η : ℝ → ℝ) (τ : ℝ) : Schedule :=
  m.intervalPatch a b (stateAllocationDirection D η) (statePaymentDirection D η) τ

/-- Zero first variation of the original seller payoff under all smooth interior changes of state. -/
def ModelBStationaryOn (D : Demand) (m : Schedule) (lam : ℝ) (U : Set ℝ) : Prop :=
  ∀ a b, a < b → Icc a b ⊆ U → ∀ η, InteriorTest η a b →
    HasDerivAt (fun τ => ((m.statePatch D a b η τ).moments .onAllocation).payoff lam) 0 0

namespace SmoothModelBArc

variable {D : Demand} {m : Schedule} {U : Set ℝ} (A : SmoothModelBArc D m U)
include A

theorem value_regular : ContDiffOn ℝ 1 D.value U := (D.smoothOn.of_le (by norm_num)).mono A.interior

theorem slope_regular : ContDiffOn ℝ 1 (deriv D.value) U :=
  (D.smoothOn.deriv_of_isOpen isOpen_Ioo (by norm_num) : ContDiffOn ℝ 1 _ _).mono A.interior

theorem price_regular : ContDiffOn ℝ 1 m.conditionalPrice U :=
  A.payment.div A.allocation (fun q hq => (A.allocation_slack q hq).1.ne')

theorem direction_continuous {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    ContinuousOn (stateAllocationDirection D η) U ∧ ContinuousOn (statePaymentDirection D η) U := by
  have hd : ContinuousOn (stateAllocationDirection D η) U :=
    (hη.continuous_deriv (by simp)).continuousOn.div A.slope_regular.continuousOn
      (fun q hq => (D.deriv_neg q (A.interior hq)).ne)
  exact ⟨hd,(A.value_regular.continuousOn.mul hd).sub hη.continuous.continuousOn⟩

theorem payoff_patch_hasDerivAt {lam a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ U)
    {η : ℝ → ℝ} (hη : InteriorTest η a b) (hp : Integrable m.payment quantileMeasure)
    (hS : Integrable (PayRule.onAllocation.secondAt m) quantileMeasure) :
    HasDerivAt (fun τ => ((m.statePatch D a b η τ).moments .onAllocation).payoff lam)
      (modelBRevenueWeight m lam*(∫ q in a..b, statePaymentDirection D η q) -
        lam*(∫ q in a..b, 2*m.conditionalPrice q*statePaymentDirection D η q -
          (m.conditionalPrice q)^2*stateAllocationDirection D η q)) 0 := by
  obtain ⟨ch,ck⟩ := A.direction_continuous hη.1
  have ha := (A.interior (hsub (left_mem_Icc.mpr hab.le))).1.le
  have hb := (A.interior (hsub (right_mem_Icc.mpr hab.le))).2.le
  exact hasDerivAt_modelB_intervalPatch hab.le ha hb hp hS
    (fun q hq => A.allocation.continuousOn.continuousAt (A.isOpen.mem_nhds (hsub hq)))
    (fun q hq => A.payment.continuousOn.continuousAt (A.isOpen.mem_nhds (hsub hq)))
    (fun q hq => ch.continuousAt (A.isOpen.mem_nhds (hsub hq)))
    (fun q hq => ck.continuousAt (A.isOpen.mem_nhds (hsub hq))) (fun q hq => (A.allocation_slack q (hsub hq)).1)

/-- A local maximum with respect to every relaxed state variation is stationary. -/
theorem stationary_of_local_max {lam : ℝ} (hp : Integrable m.payment quantileMeasure)
    (hS : Integrable (PayRule.onAllocation.secondAt m) quantileMeasure)
    (hmax : ∀ a b, a < b → Icc a b ⊆ U → ∀ η, InteriorTest η a b →
      IsLocalMax (fun τ => ((m.statePatch D a b η τ).moments .onAllocation).payoff lam) 0) :
    ModelBStationaryOn D m lam U := by
  intro a b hab hsub η hη
  have hd := A.payoff_patch_hasDerivAt (lam := lam) hab hsub hη hp hS
  exact hd.congr_deriv ((hmax a b hab hsub η hη).hasDerivAt_eq_zero hd)

end SmoothModelBArc

theorem InteriorTest.patch_components {D : Demand} {η : ℝ → ℝ} {a b : ℝ} (hη : InteriorTest η a b)
    (m : Schedule) (τ q : ℝ) :
    (m.statePatch D a b η τ).allocation q = m.allocation q + τ*stateAllocationDirection D η q ∧
    (m.statePatch D a b η τ).payment q = m.payment q + τ*statePaymentDirection D η q := by
  by_cases hq : q ∈ Ioc a b
  · simp [Schedule.statePatch,Schedule.intervalPatch,Set.piecewise,hq]
  · have hs : q ∉ tsupport η := fun h => hq (Ioo_subset_Ioc_self (hη.2 h))
    have hz := (notMem_tsupport_iff_eventuallyEq.mp hs).eq_of_nhds
    have hd := deriv_of_notMem_tsupport hs
    simp [Schedule.statePatch,Schedule.intervalPatch,Set.piecewise,hq,stateAllocationDirection,statePaymentDirection,hd,hz]

theorem InteriorTest.patch_utility {D : Demand} {η : ℝ → ℝ} {a b : ℝ} (hη : InteriorTest η a b)
    (m : Schedule) (τ q : ℝ) :
    (m.statePatch D a b η τ).truthfulUtility D q = m.truthfulUtility D q+τ*η q := by
  obtain ⟨hx,hp⟩ := hη.patch_components (D := D) m τ q
  unfold Schedule.truthfulUtility
  rw [hx,hp,statePaymentDirection]
  ring

theorem SmoothModelBArc.patch_state {D : Demand} {m : Schedule} {U : Set ℝ} (A : SmoothModelBArc D m U)
    {η : ℝ → ℝ} {a b : ℝ} (hη : InteriorTest η a b) (τ : ℝ) {q : ℝ} (hq : q ∈ U) :
    HasDerivAt ((m.statePatch D a b η τ).truthfulUtility D)
      ((m.statePatch D a b η τ).allocation q*deriv D.value q) q := by
  have hd := (A.state q hq).add (((hη.1.differentiable (by simp)) q).hasDerivAt.const_mul τ)
  apply (hd.congr_of_eventuallyEq (.of_forall (hη.patch_utility m τ))).congr_deriv
  rw [(hη.patch_components m τ q).1,stateAllocationDirection]
  field_simp [(D.deriv_neg q (A.interior hq)).ne]

/-- The slack bounds are preserved for both signs of a sufficiently small perturbation. -/
theorem SmoothModelBArc.patch_slack {D : Demand} {m : Schedule} {U : Set ℝ} (A : SmoothModelBArc D m U)
    {a b : ℝ} (hsub : Icc a b ⊆ U) {η : ℝ → ℝ} (hη : InteriorTest η a b) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ q ∈ Icc a b, (m.statePatch D a b η τ).allocation q ∈ Ioo 0 1 ∧
      (m.statePatch D a b η τ).conditionalPrice q ∈ Ioo 0 (D.value q) := by
  let X (w : ℝ × ℝ) := m.allocation w.2+w.1*stateAllocationDirection D η w.2
  let P (w : ℝ × ℝ) := m.payment w.2+w.1*statePaymentDirection D η w.2
  have H : ∀ᶠ τ in 𝓝 (0:ℝ), ∀ q ∈ Icc a b, X (τ,q) ∈ Ioo 0 1 ∧ P (τ,q)/X (τ,q) ∈ Ioo 0 (D.value q) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro q hq
    have hu := A.isOpen.mem_nhds (hsub hq)
    obtain ⟨had,hpd⟩ := A.direction_continuous hη.1
    have dh : ContinuousAt (stateAllocationDirection D η) q := had.continuousAt hu
    have dk : ContinuousAt (statePaymentDirection D η) q := hpd.continuousAt hu
    have hx : ContinuousAt X (0,q) := ((A.allocation.continuousOn.continuousAt hu).comp continuous_snd.continuousAt).add
      (continuous_fst.continuousAt.mul (ContinuousAt.comp' (f := Prod.snd) (g := stateAllocationDirection D η) (x := ((0:ℝ),q)) dh continuous_snd.continuousAt))
    have hp : ContinuousAt P (0,q) := ((A.payment.continuousOn.continuousAt hu).comp continuous_snd.continuousAt).add
      (continuous_fst.continuousAt.mul (ContinuousAt.comp' (f := Prod.snd) (g := statePaymentDirection D η) (x := ((0:ℝ),q)) dk continuous_snd.continuousAt))
    have ht : X (0,q) ∈ Ioo 0 1 := by simpa [X] using A.allocation_slack q (hsub hq)
    have hr : P (0,q)/X (0,q) ∈ Ioo 0 (D.value q) := by simpa [P,X,Schedule.conditionalPrice] using A.price_slack q (hsub hq)
    have hR := hp.div hx ht.1.ne'
    have hv := (A.value_regular.continuousOn.continuousAt hu).comp (continuous_snd.continuousAt (x := ((0:ℝ),q)))
    exact (hx.eventually (Ioo_mem_nhds ht.1 ht.2)).and
      ((hR.eventually (lt_mem_nhds hr.1)).and (hR.eventually_lt hv hr.2))
  filter_upwards [H] with τ hτ q hq
  simpa only [Schedule.conditionalPrice,(hη.patch_components (D := D) m τ q).1,(hη.patch_components (D := D) m τ q).2]
    using hτ q hq

end MV
