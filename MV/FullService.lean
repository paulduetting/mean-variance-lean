import MV.SupportContinuity
import MV.RightRecord
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The full-service price and the first-boundary equation -/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {ν : CutoffLaw} {s : ℝ}

def fullServicePrice (D : Demand) (ν : CutoffLaw) : ℝ := ∫ t : Quantile, D.value t ∂(ν : Measure Quantile)

theorem conditionalPrice_before_first (D : Demand) (ν : CutoffLaw) {q : Quantile} (hq : q < firstCutoff ν) :
    (mixture D ν).conditionalPrice q = fullServicePrice D ν := by
  obtain ⟨hx,hp⟩ := mixture_before_first D ν hq
  dsimp only [Schedule.conditionalPrice,fullServicePrice]
  rw [hp,hx,div_one]

theorem fullServicePrice_le_first (D : Demand) (ν : CutoffLaw) :
    fullServicePrice D ν ≤ D.value (firstCutoff ν) := by
  have hi := D.continuousOn.restrict.integrable_of_hasCompactSupport (μ := (ν : Measure Quantile)) (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ _ : Quantile, D.value (firstCutoff ν) ∂(ν : Measure Quantile) := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Quantile))] with t ht
      exact D.strictAntiOn.antitoneOn (firstCutoff ν).property t.property ((firstCutoff_isLeast ν).2 ht)
    _ = _ := by simp

theorem cutoffLaw_ae_eq_of_singleton (ν : CutoffLaw) (he : firstCutoff ν = lastCutoff ν) :
    ∀ᵐ t ∂(ν : Measure Quantile), t = firstCutoff ν := by
  filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Quantile))] with t ht
  exact le_antisymm (((lastCutoff_isGreatest ν).2 ht).trans_eq he.symm) ((firstCutoff_isLeast ν).2 ht)

theorem mixture_eq_posted_of_singleton (D : Demand) (ν : CutoffLaw) (he : firstCutoff ν = lastCutoff ν) :
    mixture D ν = posted D (firstCutoff ν) := by
  have eqint (f : Quantile → ℝ) : (∫ t, f t ∂(ν : Measure Quantile)) = f (firstCutoff ν) :=
    (integral_congr_ae ((cutoffLaw_ae_eq_of_singleton ν he).mono fun _ h => congrArg f h)).trans (by simp)
  exact congrArg₂ Schedule.mk (funext fun q => eqint (fun t => (posted D t).allocation q))
    (funext fun q => eqint (fun t => (posted D t).payment q))

theorem hasDerivAt_scorePricePrimitive (h : IsAuxiliaryOptimal D s (mixture D ν)) {x : ℝ}
    (hx : x ∈ Ioo 0 (lastCutoff ν).val) :
    HasDerivAt (scorePricePrimitive (mixture D ν) s) (2*(s-(mixture D ν).conditionalPrice x)) x := by
  let t : Quantile := ⟨x,hx.1.le,hx.2.le.trans (lastCutoff ν).property.2⟩
  have hg : Integrable (fun q => 2*(s-(mixture D ν).conditionalPrice q)) quantileMeasure :=
    ((integrable_const _).sub h.1.integrable_prices.1).const_mul _
  exact intervalIntegral.integral_hasDerivAt_right (quantile_intervalIntegrable hg ⊥ t bot_le)
    ⟨_,Icc_mem_nhds hx.1 (hx.2.trans_le (lastCutoff ν).property.2),hg.aestronglyMeasurable⟩
    (continuousAt_const.mul (continuousAt_const.sub (optimal_price_continuousAt h hx)))

theorem optimal_contact_stationary (h : IsAuxiliaryOptimal D s (mixture D ν)) {t : Quantile}
    (hc : t ∈ (ν : Measure Quantile).support) (ht : t.val ∈ Ioo 0 (lastCutoff ν).val) :
    2*(s-(mixture D ν).conditionalPrice t)*D.value t +
      scorePricePrimitive (mixture D ν) s t * deriv D.value t + ((mixture D ν).conditionalPrice t)^2 = 0 := by
  have ht1 := ht.2.trans_le (lastCutoff ν).property.2
  have hB := intervalIntegral.integral_hasDerivAt_right (quantile_intervalIntegrable h.1.integrable_prices.2 ⊥ t bot_le)
    ⟨_,Icc_mem_nhds ht.1 ht1,h.1.integrable_prices.2.aestronglyMeasurable⟩ ((optimal_price_continuousAt h ht).pow 2)
  exact (localMax_score_of_support h hc ht).hasDerivAt_eq_zero
    (((hasDerivAt_scorePricePrimitive h ht).mul (D.differentiableAt_value ⟨ht.1,ht1⟩).hasDerivAt).add hB)

/-- The first-boundary equation, both for a posted mechanism and for a nondegenerate support. -/
theorem optimal_full_boundary (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν)) :
    2*(s-fullServicePrice D ν)*deriv D.revenue (firstCutoff ν) + (fullServicePrice D ν)^2 = 0 := by
  let a := firstCutoff ν
  let m := mixture D ν
  let P := fullServicePrice D ν
  have ha : 0 < a.val := optimal_firstCutoff_pos hs h
  have ha1 : a.val < 1 := lt_of_le_of_lt (firstCutoff_le_lastCutoff ν) (optimal_lastCutoff_lt_one hs h)
  have hR := (D.hasDerivAt_revenue (q := a.val) ⟨ha,ha1⟩).deriv
  change 2*(s-P)*deriv D.revenue a + P^2 = 0
  rw [hR]
  rcases (firstCutoff_le_lastCutoff ν).lt_or_eq with hab | he
  · have hcont := optimal_price_continuousAt h (t := a.val) ⟨ha,hab⟩
    have hp : m.conditionalPrice a = P := by
      apply tendsto_nhds_unique (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio a.val))) (tendsto_const_nhds.congr' _)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)] with x hx h0
      exact (conditionalPrice_before_first D ν (q := ⟨x,(show 0 < x from h0).le,(show x<a.val from hx).le.trans a.property.2⟩) hx).symm
    have hpA : scorePricePrimitive m s a = a.val*(2*(s-P)) := by
      calc
        _ = ∫ _ in (0:ℝ)..a.val, 2*(s-P) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le ha.le]
          intro x hx
          have hxP : m.conditionalPrice x = P := by
            rcases hx.2.lt_or_eq with hx' | he'
            · exact conditionalPrice_before_first D ν (q := ⟨x,hx.1,hx.2.trans a.property.2⟩) hx'
            · exact he' ▸ hp
          simp only [hxP]
        _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    have hf := optimal_contact_stationary h (firstCutoff_isLeast ν).1 ⟨ha,hab⟩
    change 2*(s-m.conditionalPrice a)*D.value a+scorePricePrimitive m s a*deriv D.value a+(m.conditionalPrice a)^2=0 at hf
    rw [hp,hpA] at hf
    linarith only [hf]
  · have hp : P = D.value a := (integral_congr_ae ((cutoffLaw_ae_eq_of_singleton ν he).mono
      fun _ ht => congrArg (fun t : Quantile => D.value t) ht)).trans (by simp [a])
    let f x := x*(2*s*D.value x-(D.value x)^2)
    have hpost (t : Quantile) : ((posted D t).moments .onAllocation).auxiliary s = f t := by
      rw [Moments.auxiliary,posted_mean,posted_second]; dsimp [f,Demand.revenue]; ring
    have hmax : IsMaxOn f (Icc 0 1) a.val := by
      intro x hx
      have hv := h.2 _ (posted_feasible D ⟨x,hx⟩)
      rw [mixture_eq_posted_of_singleton D ν he,hpost,hpost] at hv
      exact hv
    have hv := (D.differentiableAt_value (q := a.val) ⟨ha,ha1⟩).hasDerivAt
    have hf := (hmax.isLocalMax (Icc_mem_nhds ha ha1)).hasDerivAt_eq_zero
      ((hasDerivAt_id a.val).mul ((hv.const_mul (2*s)).sub (hv.fun_pow 2)))
    rw [hp]
    norm_num [id_eq] at hf
    linarith only [hf]

/-- The full-service price is strictly below the benchmark; the first cutoff is strictly
to the right of the rightmost monopoly quantile. -/
theorem optimal_full_service (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν)) :
    0 < fullServicePrice D ν ∧ fullServicePrice D ν ≤ D.value (firstCutoff ν) ∧ fullServicePrice D ν < s ∧
    deriv D.revenue (firstCutoff ν) < 0 ∧ D.monopolyQuantile < firstCutoff ν ∧
    D.value (firstCutoff ν) < D.value D.monopolyQuantile := by
  have ha : (⊥ : Quantile) < firstCutoff ν := optimal_firstCutoff_pos hs h
  have hx := (mixture_allocation_pos_iff D ν ⊥).2 (ha.trans_le (firstCutoff_le_lastCutoff ν))
  have hp := optimal_trading_price_mem hs h hx
  rw [conditionalPrice_before_first D ν ha] at hp
  have hf := optimal_full_boundary hs h
  have hlt := lt_of_le_of_ne hp.2 (fun e => by
    rw [e,sub_self,mul_zero,zero_mul,zero_add] at hf
    exact (sq_pos_of_pos hs).ne' hf)
  have hd : deriv D.revenue (firstCutoff ν) < 0 := by
    by_contra! hn
    linarith only [hf,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (sub_nonneg.mpr hlt.le)) hn,sq_pos_of_pos hp.1]
  have hmon := monopoly_le_optimal_firstCutoff hs h
  have hstrict := lt_of_le_of_ne hmon (fun he => by
    have ha1 : (firstCutoff ν).val < 1 := lt_of_le_of_lt (firstCutoff_le_lastCutoff ν) (optimal_lastCutoff_lt_one hs h)
    have hm : IsMaxOn D.revenue (Icc 0 1) (firstCutoff ν).val := fun x h => he ▸ D.monopolyQuantile_spec.1 ⟨x,h⟩
    exact hd.ne ((hm.isLocalMax (Icc_mem_nhds (optimal_firstCutoff_pos hs h) ha1)).hasDerivAt_eq_zero
      (D.hasDerivAt_revenue ⟨optimal_firstCutoff_pos hs h,ha1⟩).differentiableAt.hasDerivAt))
  exact ⟨hp.1,fullServicePrice_le_first D ν,hlt,hd,hstrict,
    D.strictAntiOn D.monopolyQuantile.property (firstCutoff ν).property hstrict⟩

end MV
