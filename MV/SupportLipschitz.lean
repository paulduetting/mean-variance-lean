import MV.FullService
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Local Lipschitz regularity across gaps in the support

On support points the stationary score identifies the price with a smooth
function. On gaps the contract is constant. The endpoint argument below also
covers infinitely many accumulating gaps.
-/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

namespace MV

variable {D : Demand} {ν : CutoffLaw} {s : ℝ}

private theorem contract_eq_on_open_gap {U S : Set ℝ} {f : ℝ → ℝ}
    (hc : ∀ y ∈ U, ContinuousAt f y)
    (hg : ∀ a b : ℝ, a ≤ b → Disjoint (Ioc a b) S → f a = f b)
    {a b : ℝ} (hab : a ≤ b) (hb : b ∈ U) (hgap : Disjoint (Ioo a b) S) : f a = f b := by
  rcases hab.lt_or_eq with h | rfl
  · apply tendsto_nhds_unique (tendsto_const_nhds.congr' _) ((hc b hb).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with z hz ha
    exact hg a z (show a<z from ha).le (Set.disjoint_left.mpr fun _ hw => Set.disjoint_left.mp hgap ⟨hw.1,hw.2.trans_lt hz⟩)
  · rfl

private theorem lipschitz_from_contact {U S : Set ℝ} {f : ℝ → ℝ}
    (hS : IsClosed S) (hc : ∀ y ∈ U, ContinuousAt f y)
    (hg : ∀ a b : ℝ, a ≤ b → Disjoint (Ioc a b) S → f a = f b)
    {l u : ℝ} (hI : Ioo l u ⊆ U) {K : ℝ≥0} (hK : LipschitzOnWith K f (Ioo l u ∩ S)) :
    LipschitzOnWith K f (Ioo l u) := by
  have ordered (x y : ℝ) (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u) (hxy : x ≤ y) :
      dist (f x) (f y) ≤ K * dist x y := by
    let T := Icc x y ∩ S
    have hcomp : IsCompact T := isCompact_Icc.inter_right hS
    by_cases hn : T.Nonempty
    · obtain ⟨ha,hmin⟩ := hcomp.isLeast_sInf hn
      obtain ⟨hb,hmax⟩ := hcomp.isGreatest_sSup hn
      have haI : sInf T ∈ Ioo l u := ⟨hx.1.trans_le ha.1.1,ha.1.2.trans_lt hy.2⟩
      have hbI : sSup T ∈ Ioo l u := ⟨hx.1.trans_le hb.1.1,hb.1.2.trans_lt hy.2⟩
      have he₁ : f x = f (sInf T) := by
        apply contract_eq_on_open_gap hc hg ha.1.1 (hI haI)
        exact Set.disjoint_left.mpr fun z hz hs => hz.2.not_ge (hmin ⟨⟨hz.1.le,hz.2.le.trans ha.1.2⟩,hs⟩)
      have he₂ : f (sSup T) = f y := by
        apply contract_eq_on_open_gap hc hg hb.1.2 (hI hy)
        exact Set.disjoint_left.mpr fun z hz hs => hz.1.not_ge (hmax ⟨⟨hb.1.1.trans hz.1.le,hz.2.le⟩,hs⟩)
      rw [he₁,← he₂]
      refine (hK.dist_le_mul (sInf T) ⟨haI,ha.2⟩ (sSup T) ⟨hbI,hb.2⟩).trans (mul_le_mul_of_nonneg_left ?_ K.property)
      rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (sInf T),abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr (hmin hb)),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith only [ha.1.1,hb.1.2]
    · have he := hg x y hxy (Set.disjoint_left.mpr fun z hz hs => hn ⟨z,⟨hz.1.le,hz.2⟩,hs⟩)
      rw [he,dist_self]; positivity
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with h | h
  · exact ordered x y hx hy h
  · simpa only [dist_comm (f y) (f x),dist_comm y x] using ordered y x hy hx h

private theorem contract_locally_lipschitz {U : Set ℝ} (hU : IsOpen U) (ν : CutoffLaw) (f : ℝ → ℝ)
    (hc : ∀ y ∈ U, ContinuousAt f y)
    (hg : ∀ a b : ℝ, a ≤ b → Disjoint (Ioc a b) (cutoffSupport ν) → f a = f b)
    (hext : ∀ x ∈ U ∩ cutoffSupport ν, ∃ F : ℝ → ℝ, ContDiffAt ℝ 1 F x ∧ EqOn f F (U ∩ cutoffSupport ν)) :
    LocallyLipschitzOn U f := by
  intro x hx
  have hUn : U ∈ 𝓝 x := hU.mem_nhds hx
  by_cases hs : x ∈ cutoffSupport ν
  · obtain ⟨F,hF,hAgree⟩ := hext x ⟨hx,hs⟩
    obtain ⟨K,N,hN,hK⟩ := hF.exists_lipschitzOnWith
    obtain ⟨l,u,hi,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hUn hN)
    have hI : Ioo l u ⊆ U := hsub.trans inter_subset_left
    refine ⟨K,Ioo l u,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hi.1 hi.2),lipschitz_from_contact (isClosed_cutoffSupport ν) hc hg hI ?_⟩
    intro a ha b hb
    rw [hAgree ⟨hI ha.1,ha.2⟩,hAgree ⟨hI hb.1,hb.2⟩]
    exact hK (hsub ha.1).2 (hsub hb.1).2
  · obtain ⟨l,u,hi,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hUn ((isClosed_cutoffSupport ν).isOpen_compl.mem_nhds hs))
    refine ⟨0,Ioo l u,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hi.1 hi.2),
      lipschitz_from_contact (isClosed_cutoffSupport ν) hc hg (hsub.trans inter_subset_left) ?_⟩
    intro a ha
    exact False.elim ((hsub ha.1).2 ha.2)

private theorem contDiffOn_of_continuous_derivative {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hd : ∀ x ∈ U, HasDerivAt f (g x) x) (hc : ContinuousOn g U) : ContDiffOn ℝ 1 f U := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU).2
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact contDiffOn_zero.mpr (hc.congr (fun x hx => (hd x hx).deriv))

private theorem utility_contDiffOn (h : IsAuxiliaryOptimal D s (mixture D ν)) :
    ContDiffOn ℝ 1 ((mixture D ν).truthfulUtility D) (Ioo 0 (lastCutoff ν).val) := by
  let m := mixture D ν
  let g q := m.allocation q*deriv D.value q
  have hg := integrable_allocation_mul D.integrable_deriv h.1.allocation_integrable.aestronglyMeasurable h.1.allocation_mem
  have hsub : Ioo 0 (lastCutoff ν).val ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right (lastCutoff ν).property.2
  have hdv := D.smoothOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hxcont : ContinuousOn m.allocation (Ioo 0 (lastCutoff ν).val) :=
    fun _ hx => (optimal_allocation_continuousAt h hx).continuousWithinAt
  have hc : ContinuousOn g (Ioo 0 (lastCutoff ν).val) := hxcont.mul (hdv.mono hsub)
  apply contDiffOn_of_continuous_derivative isOpen_Ioo _ hc
  intro x hx
  let q : Quantile := ⟨x,(hsub hx).1.le,(hsub hx).2.le⟩
  have hd := intervalIntegral.integral_hasDerivAt_left (quantile_intervalIntegrable hg q ⊤ le_top)
    ⟨_,Icc_mem_nhds (hsub hx).1 (hsub hx).2,hg.aestronglyMeasurable⟩ (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hneg : HasDerivAt (fun y => -(∫ z in y..1, g z)) (g x) x := by
    simpa only [neg_neg] using hd.neg
  apply hneg.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (hsub hx).1 (hsub hx).2] with y hy
  let t : Quantile := ⟨y,hy⟩
  change D.value t*m.allocation t-m.payment t = -∫ z in t.val..1, g z
  rw [h.1.payment_identity t]
  dsimp [g,m]
  ring

/-- The smooth contact formula yields local Lipschitz continuity, even across a
nondiscrete support. This covers allocation, expected payment and the winning price. -/
theorem optimal_contract_locally_lipschitz (h : IsAuxiliaryOptimal D s (mixture D ν)) :
    let U := Ioo 0 (lastCutoff ν).val
    LocallyLipschitzOn U (mixture D ν).allocation ∧ LocallyLipschitzOn U (mixture D ν).payment ∧
      LocallyLipschitzOn U (mixture D ν).conditionalPrice := by
  let U := Ioo 0 (lastCutoff ν).val
  let m := mixture D ν
  let A := scorePricePrimitive m s
  let H q := (D.value q)^2 - 2*s*D.value q - A q*deriv D.value q
  let R q := D.value q-Real.sqrt (H q)
  let X q := m.truthfulUtility D q / (D.value q-R q)
  have hU : IsOpen U := isOpen_Ioo
  have hsub : U ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right (lastCutoff ν).property.2
  have hv : ContDiffOn ℝ 1 D.value U := (D.smoothOn.of_le (by norm_num)).mono hsub
  have hdv : ContDiffOn ℝ 1 (deriv D.value) U := (D.smoothOn.deriv_of_isOpen isOpen_Ioo (by norm_num)).mono hsub
  have hA : ContDiffOn ℝ 1 A U := contDiffOn_of_continuous_derivative hU
    (fun _ hx => hasDerivAt_scorePricePrimitive h hx)
    (continuousOn_const.mul (continuousOn_const.sub (fun _ hx => (optimal_price_continuousAt h hx).continuousWithinAt)))
  have hH : ContDiffOn ℝ 1 H U := ((hv.pow 2).sub (contDiffOn_const.mul hv)).sub (hA.mul hdv)
  have hsq {q : ℝ} (hq : q ∈ U ∩ cutoffSupport ν) : (D.value q-m.conditionalPrice q)^2 = H q := by
    obtain ⟨t,ht,rfl⟩ := hq.2
    have hf := optimal_contact_stationary h ht hq.1
    dsimp only [H,A,m]
    linarith only [hf]
  have hrEq : EqOn m.conditionalPrice R (U ∩ cutoffSupport ν) := by
    intro q hq
    dsimp only [R]
    rw [← hsq hq,Real.sqrt_sq (trading_value_gap_pos D ν hq.1).le]
    ring
  have hxEq : EqOn m.allocation X (U ∩ cutoffSupport ν) := fun q hq => by
    dsimp only [X]; rw [← hrEq hq]; exact trading_allocation_eq D ν hq.1
  have hrDiff {q : ℝ} (hq : q ∈ U ∩ cutoffSupport ν) : ContDiffAt ℝ 1 R q := by
    have hp : 0 < H q := (sq_pos_of_pos (trading_value_gap_pos D ν hq.1)).trans_eq (hsq hq)
    exact (hv.contDiffAt (hU.mem_nhds hq.1)).sub
      ((Real.contDiffAt_sqrt hp.ne').comp q (hH.contDiffAt (hU.mem_nhds hq.1)))
  have hxDiff {q : ℝ} (hq : q ∈ U ∩ cutoffSupport ν) : ContDiffAt ℝ 1 X q := by
    apply ((utility_contDiffOn h).contDiffAt (hU.mem_nhds hq.1)).div
      ((hv.contDiffAt (hU.mem_nhds hq.1)).sub (hrDiff hq))
    rw [← hrEq hq]; exact (trading_value_gap_pos D ν hq.1).ne'
  have hpEq {q : ℝ} (hq : q ∈ U) : m.payment q = m.conditionalPrice q*m.allocation q :=
    (h.1.conditionalPrice_mul_allocation ⟨q,Ioo_subset_Icc_self (hsub hq)⟩).symm
  have hpCont {q : ℝ} (hq : q ∈ U) : ContinuousAt m.payment q := by
    apply ((optimal_price_continuousAt h hq).mul (optimal_allocation_continuousAt h hq)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hq] with y hy
    exact hpEq hy
  refine ⟨contract_locally_lipschitz hU ν _ (fun _ hx => optimal_allocation_continuousAt h hx)
    (fun _ _ hab hg => (mixture_eq_on_gap D ν hab hg).1) (fun _ hx => ⟨X,hxDiff hx,hxEq⟩),?_,?_⟩
  · apply contract_locally_lipschitz hU ν _ (fun _ hx => hpCont hx) (fun _ _ hab hg => (mixture_eq_on_gap D ν hab hg).2)
    intro q hq
    refine ⟨fun z => R z*X z,(hrDiff hq).mul (hxDiff hq),?_⟩
    intro z hz
    rw [hpEq hz.1,hrEq hz,hxEq hz]
  · apply contract_locally_lipschitz hU ν _ (fun _ hx => optimal_price_continuousAt h hx) _ (fun _ hx => ⟨R,hrDiff hx,hrEq⟩)
    intro a b hab hg
    have he := mixture_eq_on_gap D ν hab hg
    exact congrArg₂ (· / ·) he.2 he.1

end MV
