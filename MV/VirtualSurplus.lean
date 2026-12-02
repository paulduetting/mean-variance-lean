import MV.PaymentIdentity
import MV.ModelBExistence

/-! # The virtual-surplus identity and the fixed-trade bound

A cutoff primitive of marginal revenue equals its posted revenue, including
at the endpoints. Fubini proves the identity for every feasible schedule.
Under regularity, sorting any bounded measurable allocation at fixed trade
probability maximizes virtual surplus (Lemma 2).
-/

noncomputable section
open MeasureTheory Set

namespace MV

theorem Demand.integrable_marginalRevenue (D : Demand) : Integrable (deriv D.revenue) quantileMeasure := by
  have hv : Integrable D.value quantileMeasure := D.continuousOn.integrableOn_Icc
  have hq := integrable_allocation_mul D.integrable_deriv (x := id) measurable_id.aestronglyMeasurable (fun q => q.property)
  apply (hv.add hq).congr
  exact ae_quantile_interior.mono fun q hq => (D.hasDerivAt_revenue hq).deriv.symm

theorem integral_before_cutoff (g : ℝ → ℝ) (a : Quantile) :
    (∫ q in Iio a.1, g q ∂quantileMeasure) = ∫ q in (0 : ℝ)..a.1, g q := by
  have hs : Iio a.1 ∩ Icc (0 : ℝ) 1 = Ico 0 a.1 := by
    ext q
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans a.property.2⟩⟩
  rw [quantileMeasure,Measure.restrict_restrict measurableSet_Iio,hs,
    integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le a.property.1]

theorem Demand.integral_marginalRevenue (D : Demand) (a : Quantile) :
    ∫ q in (0 : ℝ)..a.1, deriv D.revenue q = D.revenue a := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a.property.1
    (D.continuousOn_revenue.mono (Icc_subset_Icc_right a.property.2))
    (fun x (hx : x ∈ Ioo 0 a.1) => (D.hasDerivAt_revenue ⟨hx.1,hx.2.trans_le a.property.2⟩).differentiableAt.hasDerivAt)
    (quantile_intervalIntegrable D.integrable_marginalRevenue ⊥ a bot_le)
  simpa only [Demand.revenue,zero_mul,sub_zero] using he

/-- Section 2, equation (2). No regularity assumption is needed. -/
theorem Feasible.mean_eq_virtualSurplus {D : Demand} {m : Schedule} (h : Feasible D m) (rule : PayRule) :
    (m.moments rule).mean = ∫ q, m.allocation q*deriv D.revenue q ∂quantileMeasure := by
  let ν := h.cutoffLaw
  calc
    _ = ((mixture D ν).moments rule).mean := congrArg Moments.mean (h.cutoffLaw_represents.moments rule)
    _ = ∫ t : Quantile, (∫ q in Iio t.1, deriv D.revenue q ∂quantileMeasure) ∂(ν : Measure Quantile) := by
      rw [mixture_mean]
      exact integral_congr_ae (.of_forall fun t => ((integral_before_cutoff _ t).trans (D.integral_marginalRevenue t)).symm)
    _ = ∫ q, deriv D.revenue q*(mixture D ν).allocation q ∂quantileMeasure :=
      (integral_weighted_allocation D ν D.integrable_marginalRevenue).symm
    _ = _ := integral_congr_ae (h.cutoffLaw_represents.allocation.mono fun q hq => by rw [hq]; exact mul_comm _ _)

/-- Lemma 2 covers every measurable allocation of the given mass, including nonmonotone ones. -/
theorem virtualSurplus_le_posted (D : Demand) (hreg : D.Regular) (a : Quantile) {x : ℝ → ℝ}
    (hx : AEStronglyMeasurable x quantileMeasure) (hb : ∀ q : Quantile, x q ∈ Icc (0 : ℝ) 1)
    (hmass : (∫ q, x q ∂quantileMeasure) = a.1) :
    (∫ q, x q*deriv D.revenue q ∂quantileMeasure) ≤ D.revenue a := by
  let y := (posted D a).allocation
  let ψ := deriv D.revenue
  have hy := posted_feasible D a
  have hiy := hy.allocation_integrable
  have hix : Integrable x quantileMeasure := (integrable_const (1 : ℝ)).mono' hx
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono
      fun q hq => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb ⟨q,hq⟩).1] using (hb ⟨q,hq⟩).2)
  have hyMass : (∫ q, y q ∂quantileMeasure) = a.1 := (integral_on_sale a 1).trans (mul_one _)
  have hequal : (∫ q, x q ∂quantileMeasure) = ∫ q, y q ∂quantileMeasure := hmass.trans hyMass.symm
  have hvalue : (∫ q, y q*ψ q ∂quantileMeasure) = D.revenue a :=
    (hy.mean_eq_virtualSurplus .onAllocation).symm.trans (posted_mean D a .onAllocation)
  rw [← hvalue]
  change (∫ q, x q*ψ q ∂quantileMeasure) ≤ _
  have equal_case (hxy : x =ᵐ[quantileMeasure] y) : (∫ q, x q*ψ q ∂quantileMeasure) ≤ ∫ q, y q*ψ q ∂quantileMeasure :=
    (integral_congr_ae (hxy.mul (Filter.EventuallyEq.rfl (f := ψ)))).le
  rcases a.property.1.eq_or_lt with h0 | h0
  · apply equal_case
    apply Filter.EventuallyEq.symm ((integral_eq_iff_of_ae_le hiy hix ?_).mp hequal.symm)
    filter_upwards [ae_quantile_interior] with q hq
    simpa [y,posted,← h0,not_lt.mpr hq.1.le] using (hb ⟨q,Ioo_subset_Icc_self hq⟩).1
  rcases a.property.2.eq_or_lt with h1 | h1
  · apply equal_case
    apply (integral_eq_iff_of_ae_le hix hiy ?_).mp hequal
    filter_upwards [ae_quantile_interior] with q hq
    simpa [y,posted,h1,hq.2] using (hb ⟨q,Ioo_subset_Icc_self hq⟩).2
  have hfx := integrable_allocation_mul D.integrable_marginalRevenue hx hb
  have hfy := integrable_allocation_mul D.integrable_marginalRevenue hiy.aestronglyMeasurable hy.allocation_mem
  have hsort : ∀ᵐ q ∂quantileMeasure, x q*ψ q - ψ a*x q ≤ y q*ψ q - ψ a*y q := by
    filter_upwards [ae_quantile_interior] with q hq
    by_cases hh : q < a.1
    · have hpsi : ψ a ≤ ψ q := hreg hq ⟨h0,h1⟩ hh.le
      have hle := mul_nonneg (sub_nonneg.mpr (hb ⟨q,Ioo_subset_Icc_self hq⟩).2) (sub_nonneg.mpr hpsi)
      simp [y,posted,hh]; linarith only [hle]
    · have hpsi : ψ q ≤ ψ a := hreg ⟨h0,h1⟩ hq (le_of_not_gt hh)
      have hle := mul_nonneg (hb ⟨q,Ioo_subset_Icc_self hq⟩).1 (sub_nonneg.mpr hpsi)
      simp [y,posted,hh]; linarith only [hle]
  have H := integral_mono_ae (hfx.sub (hix.const_mul (ψ a))) (hfy.sub (hiy.const_mul (ψ a))) hsort
  change (∫ q, x q*ψ q - ψ a*x q ∂quantileMeasure) ≤ ∫ q, y q*ψ q - ψ a*y q ∂quantileMeasure at H
  rw [integral_sub hfx (hix.const_mul _),integral_sub hfy (hiy.const_mul _),integral_const_mul,integral_const_mul,hequal] at H
  linarith only [H]

end MV
