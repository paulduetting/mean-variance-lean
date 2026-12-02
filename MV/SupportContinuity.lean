import MV.SupportBoundaries
import Mathlib.Topology.Order.LeftRightLim

/-! # One-sided score derivatives and the absence of interior jumps -/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {ν : CutoffLaw} {m : Schedule} {s : ℝ}

/-- Twice the manuscript's primitive A, with a real endpoint for ordinary differentiation. -/
def scorePricePrimitive (m : Schedule) (s t : ℝ) : ℝ := ∫ q in (0:ℝ)..t, 2*(s-m.conditionalPrice q)

def realCutoffScore (D : Demand) (m : Schedule) (s t : ℝ) : ℝ :=
  scorePricePrimitive m s t * D.value t + ∫ q in (0:ℝ)..t, (m.conditionalPrice q)^2

theorem realCutoffScore_eq (hm : Feasible D m) (s : ℝ) (t : Quantile) :
    realCutoffScore D m s t = cutoffScore D s m.conditionalPrice t := by
  rw [cutoffScore_eq_primitives D s hm.integrable_prices.1 hm.integrable_prices.2,
    integral_before_cutoff,integral_before_cutoff]
  rfl

theorem localMax_score_of_support (h : IsAuxiliaryOptimal D s (mixture D ν)) {t : Quantile}
    (hc : t ∈ (ν : Measure Quantile).support) (ht : t.val ∈ Ioo 0 (lastCutoff ν).val) :
    IsLocalMax (realCutoffScore D (mixture D ν) s) t.val := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  let q : Quantile := ⟨y,hy.1.le,hy.2.le.trans (lastCutoff ν).property.2⟩
  change realCutoffScore D (mixture D ν) s q.val ≤ realCutoffScore D (mixture D ν) s t.val
  rw [realCutoffScore_eq h.1 s q,realCutoffScore_eq h.1 s t,auxiliary_cutoffScore_contact h hc]
  exact auxiliary_cutoffScore_le h hy.2.le

private theorem score_deriv_side (hm : Feasible D m) (s : ℝ) {t L : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    {U V : Set ℝ} [intervalIntegral.FTCFilter t (𝓝[U] t) (𝓝[V] t)]
    (hr : Tendsto m.conditionalPrice (𝓝[V] t ⊓ ae volume) (𝓝 L)) :
    HasDerivWithinAt (realCutoffScore D m s)
      (2*(s-L)*D.value t+scorePricePrimitive m s t*deriv D.value t+L^2) U t := by
  let q : Quantile := ⟨t,ht.1.le,ht.2.le⟩
  have hunit : Icc (0:ℝ) 1 ∈ 𝓝[V] t := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hg : Integrable (fun y => 2*(s-m.conditionalPrice y)) quantileMeasure :=
    ((integrable_const _).sub hm.integrable_prices.1).const_mul _
  have hA := intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (s := U) (t := V)
    (quantile_intervalIntegrable hg ⊥ q bot_le) ⟨_,hunit,hg.aestronglyMeasurable⟩
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hr))
  have hB := intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (s := U) (t := V)
    (quantile_intervalIntegrable hm.integrable_prices.2 ⊥ q bot_le)
    ⟨_,hunit,hm.integrable_prices.2.aestronglyMeasurable⟩ (hr.pow 2)
  exact (hA.mul (D.differentiableAt_value ht).hasDerivAt.hasDerivWithinAt).add hB

private theorem Feasible.exists_left_price (hm : Feasible D m) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ L, Tendsto m.conditionalPrice (𝓝[<] t) (𝓝 L) ∧ m.conditionalPrice t ≤ L ∧ L ≤ D.value t := by
  let f (y : ℝ) := m.conditionalPrice (projIcc 0 1 zero_le_one y)
  have hanti : Antitone f := fun _ _ h => hm.conditionalPrice_antitoneOn (projIcc ..).property
    (projIcc ..).property (monotone_projIcc zero_le_one h)
  have he : m.conditionalPrice =ᶠ[𝓝[<] t] f := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with y hy
    simp only [f,projIcc_of_mem _ hy]
  have hl := (hanti.tendsto_leftLim t).congr' he.symm
  refine ⟨_,hl,ge_of_tendsto hl ?_,le_of_tendsto_of_tendsto hl
    ((D.differentiableAt_value ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with y hy hunit
    exact hm.conditionalPrice_antitoneOn hunit ⟨ht.1.le,ht.2.le⟩ (show y < t from hy).le
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with y hunit
    exact hm.conditionalPrice_le_value ⟨y,hunit⟩

theorem trading_value_gap_pos (D : Demand) (ν : CutoffLaw) {t : ℝ} (ht : t ∈ Ioo 0 (lastCutoff ν).val) :
    0 < D.value t-(mixture D ν).conditionalPrice t := by
  let q : Quantile := ⟨t,ht.1.le,ht.2.le.trans (lastCutoff ν).property.2⟩
  have hm := mixture_feasible D ν
  have hx := (mixture_allocation_pos_iff D ν q).2 ht.2
  have hu := hm.truthfulUtility_pos_of_rightContinuous ⟨ht.1.le,ht.2.trans_le (lastCutoff ν).property.2⟩
    (mixture_allocation_rightContinuous D ν t) hx
  change 0 < D.value q*(mixture D ν).allocation q-(mixture D ν).payment q at hu
  exact sub_pos.mpr ((div_lt_iff₀ hx).2 (sub_pos.mp hu))

theorem optimal_price_continuousAt (h : IsAuxiliaryOptimal D s (mixture D ν))
    {t : ℝ} (ht : t ∈ Ioo 0 (lastCutoff ν).val) : ContinuousAt (mixture D ν).conditionalPrice t := by
  let m := mixture D ν
  have ht1 : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le (lastCutoff ν).property.2⟩
  let q : Quantile := ⟨t,ht1.1.le,ht1.2.le⟩
  by_cases hc : t ∈ cutoffSupport ν
  · obtain ⟨z,hz,hzt⟩ := hc
    have hq : q ∈ (ν : Measure Quantile).support := (Subtype.ext hzt : z=q) ▸ hz
    have hmax := localMax_score_of_support h hq ht
    have hx := (mixture_allocation_pos_iff D ν q).2 ht.2
    have hright : ContinuousWithinAt m.conditionalPrice (Ioi t) t :=
      ((mixture_payment_rightContinuous D ν t).div (mixture_allocation_rightContinuous D ν t) hx.ne').mono Ioi_subset_Ici_self
    obtain ⟨L,hL,hrL,hLv⟩ := h.1.exists_left_price ht1
    have hlfilter : 𝓝[≤] t ⊓ ae (volume : Measure ℝ) ≤ 𝓝[<] t := by
      apply le_inf (inf_le_left.trans nhdsWithin_le_nhds)
      apply Filter.le_principal_iff.mpr
      filter_upwards [Filter.Eventually.filter_mono inf_le_left (self_mem_nhdsWithin : Iic t ∈ 𝓝[≤] t),
        Filter.Eventually.filter_mono inf_le_right (volume.ae_ne t)] with y hy hn
      exact lt_of_le_of_ne hy hn
    have dl := score_deriv_side h.1 s ht1 (U := Iic t) (V := Iic t) (hL.mono_left hlfilter)
    have dr := score_deriv_side h.1 s ht1 (U := Ici t) (V := Ioi t) (hright.tendsto.mono_left inf_le_left)
    rw [hasDerivWithinAt_iff_tendsto_slope,Iic_diff_right] at dl
    rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left] at dr
    have hl := ge_of_tendsto dl (b := 0) (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hmax] with y hy hmy
      rw [slope_def_field]
      exact (div_nonneg_iff).2 (Or.inr ⟨sub_nonpos.mpr hmy,sub_nonpos.mpr (show y<t from hy).le⟩))
    have hr := le_of_tendsto dr (b := 0) (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hmax] with y hy hmy
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmy) (sub_nonneg.mpr (show t<y from hy).le))
    have hEq : L = m.conditionalPrice t := by
      apply le_antisymm _ hrL
      by_contra! hstrict
      have hgap := trading_value_gap_pos D ν ht
      have hp := mul_pos (sub_pos.mpr hstrict)
        (show 0 < 2*D.value t-L-m.conditionalPrice t by change 0 < D.value t-m.conditionalPrice t at hgap; linarith)
      change 0 ≤ 2*(s-L)*D.value t+scorePricePrimitive m s t*deriv D.value t+L^2 at hl
      change 2*(s-m.conditionalPrice t)*D.value t+scorePricePrimitive m s t*deriv D.value t+(m.conditionalPrice t)^2 ≤ 0 at hr
      linarith only [hp,hl,hr]
    rw [hEq] at hL
    exact continuousAt_iff_continuous_left'_right'.2 ⟨hL,hright⟩
  · apply continuousAt_const.congr_of_eventuallyEq
    exact (mixture_locally_constant_off_support D ν hc).mono fun y hy => congrArg₂ (· / ·) hy.2 hy.1

theorem trading_allocation_eq (D : Demand) (ν : CutoffLaw) {t : ℝ} (ht : t ∈ Ioo 0 (lastCutoff ν).val) :
    (mixture D ν).allocation t = (mixture D ν).truthfulUtility D t / (D.value t-(mixture D ν).conditionalPrice t) := by
  let q : Quantile := ⟨t,ht.1.le,ht.2.le.trans (lastCutoff ν).property.2⟩
  apply (eq_div_iff (trading_value_gap_pos D ν ht).ne').2
  change (mixture D ν).allocation q*(D.value q-(mixture D ν).conditionalPrice q) =
    D.value q*(mixture D ν).allocation q-(mixture D ν).payment q
  rw [← (mixture_feasible D ν).conditionalPrice_mul_allocation q]
  ring

theorem optimal_allocation_continuousAt (h : IsAuxiliaryOptimal D s (mixture D ν))
    {t : ℝ} (ht : t ∈ Ioo 0 (lastCutoff ν).val) : ContinuousAt (mixture D ν).allocation t := by
  have ht1 := ht.2.trans_le (lastCutoff ν).property.2
  have hc := (h.1.continuousOn_truthfulUtility.continuousAt (Icc_mem_nhds ht.1 ht1)).div
    ((D.differentiableAt_value ⟨ht.1,ht1⟩).continuousAt.sub (optimal_price_continuousAt h ht)) (trading_value_gap_pos D ν ht).ne'
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  exact trading_allocation_eq D ν hy

end MV
