import MV.ModelACutoffLimits
import MV.TwoCutoffs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Limiting Model A allocations, revenue and the supremum of fees -/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV

/-- The supremum of the interim fee over the closed report interval. -/
def Schedule.feeSup (m : Schedule) : ℝ := sSup (m.payment '' Icc 0 1)

theorem Feasible.feeSup_eq {D : Demand} {m : Schedule} (hf : Feasible D m) : m.feeSup = m.payment 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hf.payment_antitoneOn (left_mem_Icc.mpr zero_le_one) hq hq.1

namespace Demand
variable (D : Demand)

theorem modelAContract_feeSup {k : ℝ} (hk : 0 < k) : (D.modelAContract k).feeSup = D.fullAllocationFee k :=
  (D.modelAContract_feasible hk).feeSup_eq.trans (D.modelAContract_full hk ⟨le_rfl,D.monopolyQuantile.property.1⟩).2

theorem fullAllocationFee_at_zero : Tendsto D.fullAllocationFee (𝓝[>] (0:ℝ)) (𝓝 (D.value D.monopolyQuantile)) := by
  have ha := D.monopolyQuantile_mem_Ioo
  have hv := (D.continuousOn.continuousAt (Icc_mem_nhds ha.1 ha.2)).tendsto.comp D.modelAExclusion_at_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hv tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hb := (D.modelAExclusion_mem hk).1
    have h := (D.slopePrimitive_value_bounds D.monopolyQuantile.property.1 hb.1.le hb.2).1
    rw [D.slopePrimitive_initial (right_mem_Icc.mpr D.monopolyQuantile.property.1),
      D.envelopeSlope_initial le_rfl,sub_zero] at h
    exact (le_div_iff₀ (D.slopePrimitive_pos hb)).mpr h
  · filter_upwards [self_mem_nhdsWithin] with k hk
    exact (D.modelACandidate_fee_bounds (D.modelAExclusion_mem hk)).le.trans (min_le_left _ _)

/-- Pointwise convergence to the strict-sale posted schedule at every report except its cutoff. -/
theorem modelAContract_at_zero {q : Quantile} (hne : q.val ≠ D.monopolyQuantile.val) :
    Tendsto (fun k => (D.modelAContract k).allocation q) (𝓝[>] (0:ℝ))
      (𝓝 ((posted D D.monopolyQuantile).allocation q)) ∧
    Tendsto (fun k => (D.modelAContract k).payment q) (𝓝[>] (0:ℝ))
      (𝓝 ((posted D D.monopolyQuantile).payment q)) := by
  rcases lt_or_gt_of_ne hne with hq | hq
  · simp only [posted,if_pos hq]
    have both : ∀ᶠ k in 𝓝[>] (0:ℝ), (D.modelAContract k).allocation q = 1 ∧
        (D.modelAContract k).payment q = D.fullAllocationFee k := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      exact D.modelAContract_full hk ⟨q.property.1,hq.le⟩
    exact ⟨tendsto_const_nhds.congr' (both.mono fun _ h => h.1.symm),
      D.fullAllocationFee_at_zero.congr' (both.mono fun _ h => h.2.symm)⟩
  · simp only [posted,if_neg hq.not_gt]
    have both := (D.modelAExclusion_at_zero.eventually (Iio_mem_nhds hq)).mono
      fun k h => D.modelACandidate_excluded (show D.modelAExclusion k < q.val from h).le
    exact ⟨tendsto_const_nhds.congr' (both.mono fun _ h => h.1.symm),
      tendsto_const_nhds.congr' (both.mono fun _ h => h.2.symm)⟩

theorem modelAContract_ae_at_zero : ∀ᵐ q ∂quantileMeasure,
    Tendsto (fun k => (D.modelAContract k).allocation q) (𝓝[>] (0:ℝ)) (𝓝 ((posted D D.monopolyQuantile).allocation q)) ∧
    Tendsto (fun k => (D.modelAContract k).payment q) (𝓝[>] (0:ℝ)) (𝓝 ((posted D D.monopolyQuantile).payment q)) := by
  filter_upwards [ae_quantile_interior,(volume.restrict (Icc (0:ℝ) 1)).ae_ne D.monopolyQuantile.val] with q hq hne
  exact D.modelAContract_at_zero (q := ⟨q,hq.1.le,hq.2.le⟩) hne

theorem modelA_mean_at_zero : Tendsto (fun k => ((D.modelAContract k).moments .unconditional).mean)
    (𝓝[>] (0:ℝ)) (𝓝 (D.revenue D.monopolyQuantile)) := by
  rw [← posted_mean D D.monopolyQuantile .unconditional]
  apply tendsto_integral_filter_of_dominated_convergence D.value _ _ D.continuousOn.integrableOn_Icc
    (D.modelAContract_ae_at_zero.mono fun _ h => h.2)
  · filter_upwards [self_mem_nhdsWithin] with k hk
    exact (D.modelAContract_feasible hk).payment_integrable.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hf := D.modelAContract_feasible hk
    filter_upwards [ae_quantile_interior] with x hx
    let q : Quantile := ⟨x,hx.1.le,hx.2.le⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (hf.payment_nonneg q)]
    exact (hf.payment_le q).trans (mul_le_of_le_one_right (D.value_nonneg q) (hf.allocation_mem q).2)

private theorem modelAExclusion_tendsto_left_one : Tendsto D.modelAExclusion atTop (𝓝[<] (1:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr ⟨D.modelAExclusion_atTop,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  exact (D.modelAExclusion_mem hk).1.2

theorem modelA_normalizer_atTop : Tendsto (fun k => D.slopePrimitive (D.modelAExclusion k)) atTop atTop := by
  have ht := D.modelAExclusion_tendsto_left_one
  apply ((D.primitive_div_slope_at_one.comp ht).atTop_mul_atTop₀ (D.envelopeSlope_at_one.comp ht)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  exact div_mul_cancel₀ _ (D.envelopeSlope_pos (D.modelAExclusion_mem hk).1.2).ne'

theorem modelA_allocation_atTop (q : Quantile) (hq : q.val < 1) :
    Tendsto (fun k => (D.modelAContract k).allocation q) atTop (𝓝 1) := by
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub
    (D.modelA_normalizer_atTop.inv_tendsto_atTop.const_mul (D.slopePrimitive q))
  rw [mul_zero,sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),D.modelAExclusion_atTop.eventually (Ioi_mem_nhds hq)] with k hk hqk
  change 1 - D.slopePrimitive q * (D.slopePrimitive (D.modelAExclusion k))⁻¹ =
    (D.slopePrimitive (D.modelAExclusion k)-D.slopePrimitive (min q.val (D.modelAExclusion k))) /
      D.slopePrimitive (D.modelAExclusion k)
  rw [min_eq_left (show q.val < D.modelAExclusion k from hqk).le,sub_div,
    div_self (D.slopePrimitive_pos (D.modelAExclusion_mem hk).1).ne',div_eq_mul_inv]

theorem modelA_trade_atTop : Tendsto (fun k => (D.modelAContract k).tradeProbability) atTop (𝓝 1) := by
  have hlim : ∀ᵐ q ∂quantileMeasure, Tendsto (fun k => (D.modelAContract k).allocation q) atTop (𝓝 1) :=
    ae_quantile_interior.mono fun q hq => D.modelA_allocation_atTop ⟨q,hq.1.le,hq.2.le⟩ hq.2
  have he : (∫ _ : ℝ, (1:ℝ) ∂quantileMeasure) = 1 := by simp
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) _ _ (integrable_const _) hlim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact (D.modelAContract_feasible hk).allocation_integrable.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    filter_upwards [ae_quantile_interior] with q hq
    have hx := (D.modelAContract_feasible hk).allocation_mem ⟨q,hq.1.le,hq.2.le⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2

theorem fullAllocationFee_atTop : Tendsto D.fullAllocationFee atTop (𝓝 0) := by
  have ht := (D.primitive_div_slope_at_one.inv_tendsto_atTop).comp D.modelAExclusion_tendsto_left_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact div_nonneg (sub_nonneg.mpr (D.envelopeSlope_strict_after_monopoly (D.modelAExclusion_mem hk).1).le)
      (D.slopePrimitive_pos (D.modelAExclusion_mem hk).1).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    change D.fullAllocationFee k ≤ (D.slopePrimitive (D.modelAExclusion k)/D.envelopeSlope (D.modelAExclusion k))⁻¹
    rw [inv_div]
    exact (D.modelACandidate_fee_bounds (D.modelAExclusion_mem hk)).le.trans (min_le_right _ _)

theorem modelA_feeSup_atTop : Tendsto (fun k => (D.modelAContract k).feeSup) atTop (𝓝 0) := by
  apply D.fullAllocationFee_atTop.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  exact (D.modelAContract_feeSup hk).symm

theorem modelA_payment_atTop (q : Quantile) : Tendsto (fun k => (D.modelAContract k).payment q) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds D.fullAllocationFee_atTop
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact (D.modelAContract_feasible hk).payment_nonneg q
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact ((D.modelAContract_feasible hk).payment_antitoneOn (left_mem_Icc.mpr zero_le_one) q.property q.property.1).trans_eq
      (D.modelAContract_full hk ⟨le_rfl,D.monopolyQuantile.property.1⟩).2

end Demand
end MV
