import MV.ScalarReduction
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Localized variations of the full Model B payoff -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Interval

namespace MV

def modelBRevenueWeight (m : Schedule) (lam : ℝ) : ℝ :=
  1+2*lam*(m.moments .onAllocation).mean

/-- Change the two interim schedules on one interval of quantiles. -/
def Schedule.intervalPatch (m : Schedule) (a b : ℝ) (h k : ℝ → ℝ) (τ : ℝ) : Schedule where
  allocation := (Ioc a b).piecewise (fun q => m.allocation q+τ*h q) m.allocation
  payment := (Ioc a b).piecewise (fun q => m.payment q+τ*k q) m.payment

@[simp] theorem Schedule.intervalPatch_zero (m : Schedule) (a b : ℝ) (h k : ℝ → ℝ) :
    m.intervalPatch a b h k 0 = m := by
  cases m
  simp [Schedule.intervalPatch]

private theorem integral_patch {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) (hg : Integrable g quantileMeasure) :
    (∫ q, (Ioc a b).piecewise f g q ∂quantileMeasure) =
      (∫ q in a..b, f q) + ∫ q in (Ioc a b)ᶜ, g q ∂quantileMeasure := by
  have hsub : Ioc a b ⊆ Icc (0:ℝ) 1 := fun _ h => ⟨ha.trans h.1.le,h.2.trans hb⟩
  have he : quantileMeasure.restrict (Ioc a b) = volume.restrict (Ioc a b) := by
    rw [quantileMeasure,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub]
  have hi : IntegrableOn f (Ioc a b) quantileMeasure := by
    unfold IntegrableOn
    rw [he]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf
  rw [integral_piecewise measurableSet_Ioc hi hg.integrableOn,he,intervalIntegral.integral_of_le hab]

private def moved (f h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := f z.2 + z.1*h z.2

private theorem continuousAt_moved {f h : ℝ → ℝ} {τ q : ℝ}
    (hf : ContinuousAt f q) (hh : ContinuousAt h q) : ContinuousAt (moved f h) (τ,q) :=
  (hf.comp (continuous_snd.continuousAt (x := (τ,q)))).add
    (continuous_fst.continuousAt.mul (hh.comp (continuous_snd.continuousAt (x := (τ,q)))))

/-- On a compact interval of positive service, the derivative of the perspective
is integrable. The uniform lower bound near zero follows from compactness. -/
private theorem second_variation {x p h k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (cx : ∀ q ∈ Icc a b, ContinuousAt x q) (cp : ∀ q ∈ Icc a b, ContinuousAt p q)
    (ch : ∀ q ∈ Icc a b, ContinuousAt h q) (ck : ∀ q ∈ Icc a b, ContinuousAt k q)
    (hx : ∀ q ∈ Icc a b, 0 < x q) :
    HasDerivAt (fun τ : ℝ => ∫ q in a..b, (p q+τ*k q)^2/(x q+τ*h q))
      (∫ q in a..b, 2*(p q/x q)*k q-(p q/x q)^2*h q) 0 ∧
    ∀ᶠ τ : ℝ in 𝓝 0, IntervalIntegrable (fun q => (p q+τ*k q)^2/(x q+τ*h q)) volume a b := by
  let X := moved x h
  let P := moved p k
  let F (z : ℝ × ℝ) := (P z)^2/X z
  let J (z : ℝ × ℝ) := 2*(P z/X z)*k z.2-(P z/X z)^2*h z.2
  have hX (τ q : ℝ) (hq : q ∈ Icc a b) : ContinuousAt X (τ,q) := continuousAt_moved (cx q hq) (ch q hq)
  have hP (τ q : ℝ) (hq : q ∈ Icc a b) : ContinuousAt P (τ,q) := continuousAt_moved (cp q hq) (ck q hq)
  have hx0 (q : ℝ) (hq : q ∈ Icc a b) : 0 < X (0,q) := by simpa [X,moved] using hx q hq
  have hJ (τ q : ℝ) (hq : q ∈ Icc a b) (ht : 0 < X (τ,q)) : ContinuousAt J (τ,q) := by
    have hr := (hP τ q hq).div (hX τ q hq) ht.ne'
    exact ((continuousAt_const.mul hr).mul ((ck _ hq).comp continuous_snd.continuousAt)).sub
      ((hr.pow 2).mul ((ch _ hq).comp continuous_snd.continuousAt))
  have ins (τ q : ℝ) : ContinuousAt (fun t : ℝ => (τ,t)) q := continuousAt_const.prodMk continuousAt_id
  have jc : ContinuousOn (fun q => J (0,q)) (Icc a b) :=
    fun q hq => ((hJ 0 q hq (hx0 q hq)).comp (ins 0 q)).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image jc.abs
  let good := {τ : ℝ | ∀ q ∈ Icc a b, 0 < X (τ,q) ∧ |J (τ,q)| ≤ C+1}
  have near : good ∈ 𝓝 (0:ℝ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro q hq
    have hlt : |J (0,q)| < C+1 := lt_of_le_of_lt (hC (mem_image_of_mem _ hq)) (lt_add_one C)
    exact ((hX 0 q hq).eventually (lt_mem_nhds (hx0 q hq))).and
      (((hJ 0 q hq (hx0 q hq)).abs.eventually (gt_mem_nhds hlt)).mono fun _ hz => hz.le)
  have fc (τ : ℝ) (ht : τ ∈ good) : ContinuousOn (fun q => F (τ,q)) (Icc a b) :=
    fun q hq => ((((hP τ q hq).pow 2).div (hX τ q hq) (ht q hq).1.ne').comp (ins τ q)).continuousWithinAt
  have derivF (τ q : ℝ) (ht : 0 < X (τ,q)) : HasDerivAt (fun t => F (t,q)) (J (τ,q)) τ := by
    have dp := ((hasDerivAt_id τ).mul_const (k q)).const_add (p q)
    have dx := ((hasDerivAt_id τ).mul_const (h q)).const_add (x q)
    apply (((dp.fun_pow 2).div dx ht.ne')).congr_deriv
    dsimp [J,X,P,moved] at *
    field_simp
  have goodEv : ∀ᶠ τ in 𝓝 (0:ℝ), τ ∈ good := near
  have hU : Ι a b = Ioc a b := uIoc_of_le hab
  obtain ⟨_,hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ q => F (τ,q)) (F' := fun τ q => J (τ,q)) (μ := volume) (a := a) (b := b) near
    (goodEv.mono fun τ ht => hU ▸ ((fc τ ht).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((fc 0 (mem_of_mem_nhds near)).intervalIntegrable_of_Icc hab)
    (hU ▸ (jc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (.of_forall fun q hq τ ht => by
      rw [hU] at hq
      exact (ht q (Ioc_subset_Icc_self hq)).2)
    (intervalIntegrable_const (c := C+1)) (.of_forall fun q hq τ ht => by
      rw [hU] at hq
      exact derivF τ q (ht q (Ioc_subset_Icc_self hq)).1)
  exact ⟨by simpa [F,J,P,X,moved] using hd,goodEv.mono fun τ ht => (fc τ ht).intervalIntegrable_of_Icc hab⟩

theorem hasDerivAt_modelB_intervalPatch {m : Schedule} {a b lam : ℝ} {h k : ℝ → ℝ}
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hp : Integrable m.payment quantileMeasure) (hS : Integrable (PayRule.onAllocation.secondAt m) quantileMeasure)
    (cx : ∀ q ∈ Icc a b, ContinuousAt m.allocation q) (cp : ∀ q ∈ Icc a b, ContinuousAt m.payment q)
    (ch : ∀ q ∈ Icc a b, ContinuousAt h q) (ck : ∀ q ∈ Icc a b, ContinuousAt k q)
    (hx : ∀ q ∈ Icc a b, 0 < m.allocation q) :
    HasDerivAt (fun τ => ((m.intervalPatch a b h k τ).moments .onAllocation).payoff lam)
      (modelBRevenueWeight m lam*(∫ q in a..b, k q) -
        lam*(∫ q in a..b, 2*m.conditionalPrice q*k q-(m.conditionalPrice q)^2*h q)) 0 := by
  let M (τ : ℝ) := (m.intervalPatch a b h k τ).moments .onAllocation
  have ip : IntervalIntegrable m.payment volume a b := (show ContinuousOn m.payment (Icc a b) from fun q hq => (cp q hq).continuousWithinAt).intervalIntegrable_of_Icc hab
  have ik : IntervalIntegrable k volume a b := (show ContinuousOn k (Icc a b) from fun q hq => (ck q hq).continuousWithinAt).intervalIntegrable_of_Icc hab
  have em (τ : ℝ) : (M τ).mean =
      ((∫ q in a..b, m.payment q)+τ*(∫ q in a..b, k q))+(∫ q in (Ioc a b)ᶜ, m.payment q ∂quantileMeasure) := by
    change (∫ q, (Ioc a b).piecewise (fun t => m.payment t+τ*k t) m.payment q ∂quantileMeasure) = _
    rw [integral_patch hab ha hb (ip.add (ik.const_mul τ)) hp,
      intervalIntegral.integral_add ip (ik.const_mul τ),intervalIntegral.integral_const_mul]
  have dm : HasDerivAt (fun τ => (M τ).mean) (∫ q in a..b, k q) 0 := by
    apply (HasDerivAt.congr_of_eventuallyEq _ (.of_forall em))
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (∫ q in a..b, k q)).const_add (∫ q in a..b, m.payment q)).add_const
      (∫ q in (Ioc a b)ᶜ, m.payment q ∂quantileMeasure))
  obtain ⟨ds,hi⟩ := second_variation hab cx cp ch ck hx
  let outside := ∫ q in (Ioc a b)ᶜ, PayRule.onAllocation.secondAt m q ∂quantileMeasure
  have es : (fun τ => (M τ).second) =ᶠ[𝓝 0] fun τ =>
      (∫ q in a..b, (m.payment q+τ*k q)^2/(m.allocation q+τ*h q))+outside := by
    filter_upwards [hi] with τ hτ
    have he : PayRule.onAllocation.secondAt (m.intervalPatch a b h k τ) =
        (Ioc a b).piecewise (fun q => (m.payment q+τ*k q)^2/(m.allocation q+τ*h q)) (PayRule.onAllocation.secondAt m) := by
      funext q
      by_cases hq : q ∈ Ioc a b <;> simp [PayRule.secondAt,Schedule.intervalPatch,hq,Set.piecewise]
    change (∫ q, PayRule.onAllocation.secondAt _ q ∂quantileMeasure) = _
    rw [he,integral_patch hab ha hb hτ hS]
  have dS := (ds.add_const outside).congr_of_eventuallyEq es
  have d := dm.sub ((dS.sub (dm.fun_pow 2)).const_mul lam)
  apply d.congr_deriv
  simp [M,modelBRevenueWeight,Schedule.conditionalPrice]
  ring

end MV
