import MV.TwoCutoffs
import MV.MomentBound

/-! # Participation and random conditional transfers (Corollary 6)

The nonnegative second moment is computed before conversion to the reals.
Finiteness is required only for the realized transfer, so an infinite
conditional second moment on a null set or at zero allocation is harmless.
-/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

namespace MV

variable {m : Schedule} {D : Demand}

/-- With zero payment on no trade, interim and ex post participation coincide for deterministic conditional prices. -/
theorem interimIR_iff_exPostIR (D : Demand) (m : Schedule)
    (hx : ∀ q : Quantile, 0 ≤ m.allocation q)
    (hz : ∀ q : Quantile, m.allocation q = 0 → m.payment q = 0) :
    (∀ q : Quantile, 0 ≤ m.utility D q q) ↔ ExPostIR D m := by
  constructor
  · exact fun h q hp => (div_le_iff₀ hp).mpr (sub_nonneg.mp (h q))
  · intro h q
    rcases (hx q).eq_or_lt with he | hp
    · simp [Schedule.utility,← he,hz q he.symm]
    · exact sub_nonneg.mpr ((div_le_iff₀ hp).mp (h q hp))

/-- The extended, allocation-weighted second moment of the realized transfer. -/
def ConditionalTransfers.secondMoment (K : ConditionalTransfers m) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (m.allocation q) * (∫⁻ z : ℝ≥0, ENNReal.ofReal ((z : ℝ)^2) ∂(K.law q)) ∂quantileMeasure

def ConditionalTransfers.realizedMoments (K : ConditionalTransfers m) : Moments where
  mean := ∫ q, m.allocation q * (∫ z : ℝ≥0, (z : ℝ) ∂(K.law q)) ∂quantileMeasure
  second := K.secondMoment.toReal

theorem ConditionalTransfers.realized_mean (K : ConditionalTransfers m) (h : Feasible D m) :
    K.realizedMoments.mean = (m.moments .onAllocation).mean := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
  let t : Quantile := ⟨q,hq⟩
  rcases (h.allocation_mem t).1.eq_or_lt with hz | hpos
  · change m.allocation t * _ = m.payment t
    simp [← hz,h.payment_zero_of_no_allocation t hz.symm]
  · rw [K.mean_on_trade t hpos,mul_comm]
    exact h.conditionalPrice_mul_allocation t

private theorem conditional_square_bound (K : ConditionalTransfers m) (q : Quantile) (hx : 0 < m.allocation q) :
    ENNReal.ofReal (m.conditionalPrice q)^2 ≤ ∫⁻ z : ℝ≥0, ENNReal.ofReal ((z : ℝ)^2) ∂(K.law q) := by
  let r := m.conditionalPrice q
  let μ := K.law q
  by_cases hinf : (∫⁻ z : ℝ≥0, ENNReal.ofReal ((z : ℝ)^2) ∂μ) = ⊤
  · exact hinf ▸ le_top
  have hf : Integrable (fun z : ℝ≥0 => (z : ℝ)^2) μ := by
    refine ⟨(NNReal.continuous_coe.pow 2).aestronglyMeasurable,?_⟩
    change (∫⁻ z : ℝ≥0, ‖(z : ℝ)^2‖ₑ ∂μ) < ⊤
    simpa only [Real.enorm_of_nonneg (sq_nonneg _)] using lt_top_iff_ne_top.mpr hinf
  have hi := ((K.finiteMean q hx).const_mul (2*r)).sub (integrable_const (r^2))
  have hle : (∫ z : ℝ≥0, 2*r*z-r^2 ∂μ) ≤ ∫ z : ℝ≥0, (z : ℝ)^2 ∂μ :=
    integral_mono hi hf (fun z => by nlinarith only [sq_nonneg ((z : ℝ)-r)])
  rw [integral_sub ((K.finiteMean q hx).const_mul _) (integrable_const _), integral_const_mul,
    K.mean_on_trade q hx, integral_const, probReal_univ, one_smul] at hle
  have hr : 0 ≤ r := by
    change 0 ≤ m.conditionalPrice q
    rw [← K.mean_on_trade q hx]
    exact integral_nonneg fun z : ℝ≥0 => z.property
  rw [← ENNReal.ofReal_pow hr, ← ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun z => sq_nonneg (z : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  change r^2 ≤ _
  change 2*r*r-r^2 ≤ _ at hle
  linarith only [hle]

theorem ConditionalTransfers.secondMoment_ge (K : ConditionalTransfers m) (h : Feasible D m) :
    ENNReal.ofReal (m.moments .onAllocation).second ≤ K.secondMoment := by
  have hi := h.contingent_second_integrable h.allocation_integrable h.payment_integrable
  have hnn : 0 ≤ᵐ[quantileMeasure] PayRule.onAllocation.secondAt m :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
      div_nonneg (sq_nonneg _) (h.allocation_mem ⟨q,hq⟩).1
  change ENNReal.ofReal (∫ q, PayRule.onAllocation.secondAt m q ∂quantileMeasure) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
  let t : Quantile := ⟨q,hq⟩
  rw [h.secondAt_eq_allocation_mul_sq t, ENNReal.ofReal_mul (h.allocation_mem t).1]
  rcases (h.allocation_mem t).1.eq_or_lt with hz | hpos
  · simp [← hz,show m.allocation q = 0 from hz.symm]
  · rw [ENNReal.ofReal_pow (h.conditionalPrice_mem t).1]
    exact mul_le_mul_right (conditional_square_bound K t hpos) _

theorem Feasible.deterministic_secondMoment (h : Feasible D m) :
    h.deterministicTransfers.secondMoment = ENNReal.ofReal (m.moments .onAllocation).second := by
  have hi := h.contingent_second_integrable h.allocation_integrable h.payment_integrable
  have hnn : 0 ≤ᵐ[quantileMeasure] PayRule.onAllocation.secondAt m :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
      div_nonneg (sq_nonneg _) (h.allocation_mem ⟨q,hq⟩).1
  change _ = ENNReal.ofReal (∫ q, PayRule.onAllocation.secondAt m q ∂quantileMeasure)
  rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
  let t : Quantile := ⟨q,hq⟩
  rw [h.deterministicTransfers_law t,lintegral_dirac,h.secondAt_eq_allocation_mul_sq t,ENNReal.ofReal_mul (h.allocation_mem t).1]
  rfl

/-- The deterministic conditional-price implementation has exactly the modeled two moments. -/
theorem Feasible.deterministic_realizedMoments (h : Feasible D m) :
    h.deterministicTransfers.realizedMoments = m.moments .onAllocation := by
  have hpos : 0 ≤ (m.moments .onAllocation).second := integral_nonneg_of_ae
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
      div_nonneg (sq_nonneg _) (h.allocation_mem ⟨q,hq⟩).1)
  cases he : m.moments .onAllocation with
  | mk μ S =>
    apply congrArg₂ Moments.mk
    · exact (h.deterministicTransfers.realized_mean h).trans (congrArg Moments.mean he)
    · change h.deterministicTransfers.secondMoment.toReal = S
      rw [h.deterministic_secondMoment,ENNReal.toReal_ofReal hpos,he]

/-- Corollary 6 for every nonnegative risk weight and every finite-second-moment implementation. -/
theorem deterministic_conditional_price_dominates (h : Feasible D m) (K : ConditionalTransfers m)
    (hfin : K.secondMoment ≠ ⊤) {lam : ℝ} (hl : 0 ≤ lam) :
    ExPostIR D m ∧ K.realizedMoments.mean = h.deterministicTransfers.realizedMoments.mean ∧
      K.realizedMoments.payoff lam ≤ h.deterministicTransfers.realizedMoments.payoff lam := by
  rw [h.deterministic_realizedMoments]
  have hmean := K.realized_mean h
  have hs := ENNReal.toReal_mono hfin (K.secondMoment_ge h)
  have hnon : 0 ≤ (m.moments .onAllocation).second := integral_nonneg_of_ae
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
      div_nonneg (sq_nonneg _) (h.allocation_mem ⟨q,hq⟩).1)
  rw [ENNReal.toReal_ofReal hnon] at hs
  refine ⟨h.conditionalPrice_le,hmean,?_⟩
  unfold Moments.payoff Moments.variance
  rw [hmean]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hs _) hl) _

end MV
