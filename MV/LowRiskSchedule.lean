import MV.OptimalCutoffLimits
import MV.PostedUniqueness

/-! # L¹ convergence to the risk-neutral post

For a law whose cutoffs lie at or above a, the two L¹ distances to the post at a
are exactly expressible in terms of mean trade, mean revenue, and the mean
posted price. These three functionals are continuous in the cutoff law.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

/-- Exact uniform-buyer L¹ errors when all cutoff mass lies weakly above the comparison cutoff. -/
theorem mixture_l1_errors_to_post (D : Demand) (ν : CutoffLaw) (a : Quantile) (ha : a ≤ firstCutoff ν) :
    (∫ q, |(mixture D ν).allocation q-(posted D a).allocation q| ∂quantileMeasure) =
      (mixture D ν).tradeProbability-a.val ∧
    (∫ q, |(mixture D ν).payment q-(posted D a).payment q| ∂quantileMeasure) =
      ((mixture D ν).moments .onAllocation).mean+a.val*(D.value a-2*fullServicePrice D ν) := by
  let n := mixture D ν
  let P := fullServicePrice D ν
  have hm := mixture_feasible D ν
  have hq := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc (0:ℝ) 1) measurableSet_Icc
  have hprice : P ≤ D.value a := (fullServicePrice_le_first D ν).trans
    (D.strictAntiOn.antitoneOn a.property (firstCutoff ν).property ha)
  constructor
  · calc
      _ = ∫ q, n.allocation q-(posted D a).allocation q ∂quantileMeasure := by
        apply integral_congr_ae
        filter_upwards [hq] with q hu
        apply abs_of_nonneg
        by_cases hb : q < a.val
        · have hx := (mixture_before_first D ν (q := ⟨q,hu⟩) (lt_of_lt_of_le hb ha)).1
          change 0 ≤ (mixture D ν).allocation q-(if q<a.val then 1 else 0)
          rw [if_pos hb,show (mixture D ν).allocation q = 1 from hx,sub_self]
        · simpa [posted,hb,n] using (hm.allocation_mem ⟨q,hu⟩).1
      _ = n.tradeProbability-(posted D a).tradeProbability := integral_sub hm.allocation_integrable (posted_feasible D a).allocation_integrable
      _ = _ := by rw [posted_tradeProbability]
  · let c := D.value a-2*P
    let g (q : ℝ) := if q < a.val then c else 0
    have hg : Integrable g quantileMeasure := (integrable_const c).indicator measurableSet_Iio
    calc
      _ = ∫ q, n.payment q+g q ∂quantileMeasure := by
        apply integral_congr_ae
        filter_upwards [hq] with q hu
        by_cases hb : q < a.val
        · have hp : n.payment q = P := (mixture_before_first D ν (q := ⟨q,hu⟩) (lt_of_lt_of_le hb ha)).2
          change |n.payment q-(if q<a.val then D.value a else 0)| = n.payment q+g q
          rw [hp,if_pos hb,abs_of_nonpos (sub_nonpos.mpr hprice)]
          simp only [g,if_pos hb,c]; ring
        · simpa [posted,hb,g,n] using abs_of_nonneg (hm.payment_nonneg ⟨q,hu⟩)
      _ = ((mixture D ν).moments .onAllocation).mean+a.val*c := by
        rw [integral_add hm.payment_integrable hg,show (∫ q, g q ∂quantileMeasure) = _ from integral_on_sale a c]
        rfl

theorem continuous_fullServicePrice (D : Demand) : Continuous (fullServicePrice D) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨_,D.continuousOn.restrict⟩ : C(Quantile,ℝ))

theorem fullServicePrice_dirac (D : Demand) (a : Quantile) : fullServicePrice D (diracCutoff a) = D.value a := by
  simp [fullServicePrice,diracCutoff]

variable {D : Demand} {m : ℝ → Schedule}

theorem IsModelBOptimalSelection.tradeProbability_at_zero (h : IsModelBOptimalSelection D m) :
    Tendsto (fun k => (m k).tradeProbability) (𝓝[>] (0:ℝ)) (𝓝 D.monopolyQuantile.val) := by
  let A (ν : CutoffLaw) := ∫ t : Quantile, t.val ∂(ν : Measure Quantile)
  have hc : Continuous A := ProbabilityMeasure.continuous_integral_continuousMap (⟨_,continuous_subtype_val⟩ : C(Quantile,ℝ))
  have hid : A (diracCutoff D.monopolyQuantile) = D.monopolyQuantile.val := by simp [A,diracCutoff]
  rw [← hid]
  apply ((hc.tendsto _).comp h.cutoffLaw_at_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (mixture_tradeProbability D (h.cutoffLaw k)).symm.trans (h.represents hk).tradeProbability.symm

/-- Convergence of the two integrals of absolute error, for arbitrary optimal representatives. -/
theorem IsModelBOptimalSelection.integral_errors_at_zero (h : IsModelBOptimalSelection D m) :
    let n := posted D D.monopolyQuantile
    Tendsto (fun k => ∫ q, |(m k).allocation q-n.allocation q| ∂quantileMeasure) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun k => ∫ q, |(m k).payment q-n.payment q| ∂quantileMeasure) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let a := D.monopolyQuantile
  have hp : Tendsto (fun k => fullServicePrice D (h.cutoffLaw k)) (𝓝[>] (0:ℝ)) (𝓝 (D.value a)) := by
    simpa only [fullServicePrice_dirac] using ((continuous_fullServicePrice D).tendsto _).comp h.cutoffLaw_at_zero
  constructor
  · have ht := h.tradeProbability_at_zero.sub_const a.val
    have hz : D.monopolyQuantile.val-a.val = 0 := sub_self _
    rw [hz] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [(h.represents hk).tradeProbability,← (mixture_l1_errors_to_post D _ a (h.monopoly_lt_first hk).le).1]
    exact integral_congr_ae ((h.represents hk).allocation.mono fun q he =>
      congrArg (fun x => |x-(posted D a).allocation q|) he.symm)
  · have ht := h.mean_at_zero.add ((tendsto_const_nhds (x := D.value a)).sub (hp.const_mul 2) |>.const_mul a.val)
    have hz : D.revenue D.monopolyQuantile+a.val*(D.value a-2*D.value a) = 0 := by dsimp [a,Demand.revenue]; ring
    rw [hz] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [(h.represents hk).moments,← (mixture_l1_errors_to_post D _ a (h.monopoly_lt_first hk).le).2]
    exact integral_congr_ae ((h.represents hk).payment.mono fun q he =>
      congrArg (fun x => |x-(posted D a).payment q|) he.symm)

/-- The small-risk assertion in mathlib's L¹ seminorm on the unit buyer interval. -/
theorem IsModelBOptimalSelection.l1_at_zero (h : IsModelBOptimalSelection D m) :
    let n := posted D D.monopolyQuantile
    Tendsto (fun k => eLpNorm ((m k).allocation-n.allocation) 1 quantileMeasure) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun k => eLpNorm ((m k).payment-n.payment) 1 quantileMeasure) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let n := posted D D.monopolyQuantile
  have lift {g : ℝ → ℝ → ℝ} (hi : ∀ k : ℝ, 0<k → Integrable (g k) quantileMeasure)
      (ht : Tendsto (fun k => ∫ q, |g k q| ∂quantileMeasure) (𝓝[>] (0:ℝ)) (𝓝 0)) :
      Tendsto (fun k => eLpNorm (g k) 1 quantileMeasure) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_zero] at he
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (hi k hk)]
    simp only [Function.comp_apply,Real.norm_eq_abs]
  obtain ⟨hx,hp⟩ := h.integral_errors_at_zero
  exact ⟨lift (fun k hk => ((show Feasible D (m k) from (h k hk).1).allocation_integrable.sub
    (posted_feasible D D.monopolyQuantile).allocation_integrable)) hx,
    lift (fun k hk => ((show Feasible D (m k) from (h k hk).1).payment_integrable.sub
    (posted_feasible D D.monopolyQuantile).payment_integrable)) hp⟩

end MV
