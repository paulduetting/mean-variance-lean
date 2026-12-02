import MV.Representation
import MV.ModelB

/-! # Lemma 1, including the equality case and zero trade

The gap above each supporting line of `p²/x` is `x(r − c)²`. Its integral vanishes
exactly when every trading type pays the same conditional price, up to a buyer-null set.
-/

noncomputable section

open Set MeasureTheory

namespace MV

variable {D : Demand} {m : Schedule}

theorem Feasible.conditionalPrice_mul_allocation (h : Feasible D m) (q : Quantile) : m.conditionalPrice q * m.allocation q = m.payment q := by
  by_cases hz : m.allocation q = 0
  · simp [hz, h.payment_zero_of_no_allocation q hz]
  · exact div_mul_cancel₀ _ hz

theorem Feasible.secondAt_support_gap (h : Feasible D m) (q : Quantile) (c : ℝ) :
    PayRule.onAllocation.secondAt m q - (2 * c * m.payment q - c ^ 2 * m.allocation q) =
      m.allocation q * (m.conditionalPrice q - c) ^ 2 := by
  rcases (h.allocation_mem q).1.eq_or_lt with hz | hx
  · simp [PayRule.secondAt, ← hz, h.payment_zero_of_no_allocation q hz.symm]
  · unfold PayRule.secondAt Schedule.conditionalPrice
    field_simp
    ring

theorem Feasible.secondAt_eq_allocation_mul_sq (h : Feasible D m) (q : Quantile) :
    PayRule.onAllocation.secondAt m q = m.allocation q * m.conditionalPrice q^2 := by
  have he := h.secondAt_support_gap q (m.conditionalPrice q)
  rw [sub_self, zero_pow (by decide),mul_zero] at he
  linarith only [he,congrArg (· * (2*m.conditionalPrice q)) (h.conditionalPrice_mul_allocation q)]

/-- Equality in the affine second-moment bound characterizes a specified winning price. -/
theorem Feasible.second_moment_support_eq_iff (h : Feasible D m) (c : ℝ) :
    (m.moments .onAllocation).second = 2 * c * (m.moments .onAllocation).mean - c ^ 2 * m.tradeProbability ↔
      ∀ᵐ q ∂quantileMeasure, 0 < m.allocation q → m.conditionalPrice q = c := by
  let g q := PayRule.onAllocation.secondAt m q - (2 * c * m.payment q - c ^ 2 * m.allocation q)
  have hs := h.contingent_second_integrable h.allocation_integrable h.payment_integrable
  have hl : Integrable (fun q => 2 * c * m.payment q - c ^ 2 * m.allocation q) quantileMeasure :=
    (h.payment_integrable.const_mul (2 * c)).sub (h.allocation_integrable.const_mul (c ^ 2))
  have hi : Integrable g quantileMeasure := hs.sub hl
  have hidentity : (∫ q, g q ∂quantileMeasure) = (m.moments .onAllocation).second -
      (2 * c * (m.moments .onAllocation).mean - c ^ 2 * m.tradeProbability) := by
    calc
      _ = (∫ q, PayRule.onAllocation.secondAt m q ∂quantileMeasure) -
          ∫ q, 2 * c * m.payment q - c ^ 2 * m.allocation q ∂quantileMeasure := integral_sub hs hl
      _ = _ := by
        rw [integral_sub (h.payment_integrable.const_mul _) (h.allocation_integrable.const_mul _),
          integral_const_mul, integral_const_mul]; rfl
  have hpos : 0 ≤ᵐ[quantileMeasure] g := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
    exact (mul_nonneg (h.allocation_mem ⟨q, hq⟩).1 (sq_nonneg _)).trans_eq (h.secondAt_support_gap ⟨q, hq⟩ c).symm
  rw [← sub_eq_zero, ← hidentity, integral_eq_zero_iff_of_nonneg_ae hpos hi]
  constructor
  · intro h0
    filter_upwards [h0, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hz hq
    intro hx
    have he := (h.secondAt_support_gap ⟨q, hq⟩ c).symm.trans hz
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hx.ne'))
  · intro hc
    filter_upwards [hc, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hqC hq
    change g q = 0
    rw [show g q = _ from h.secondAt_support_gap ⟨q, hq⟩ c]
    rcases (h.allocation_mem ⟨q, hq⟩).1.eq_or_lt with hz | hpos
    · simp [← hz]
    · simp [hqC hpos]

/-- At positive trade the second-moment bound is tight iff the conditional price is constant on trade. -/
theorem Feasible.second_moment_bound (h : Feasible D m) (hA : 0 < m.tradeProbability) :
    (m.moments .onAllocation).mean ^ 2 / m.tradeProbability ≤ (m.moments .onAllocation).second ∧
    ((m.moments .onAllocation).second = (m.moments .onAllocation).mean ^ 2 / m.tradeProbability ↔
      ∃ c : ℝ, ∀ᵐ q ∂quantileMeasure, 0 < m.allocation q → m.conditionalPrice q = c) := by
  refine ⟨second_moment_ge_mean_sq_div_trade h h.allocation_integrable h.payment_integrable hA, ?_⟩
  let μ := (m.moments .onAllocation).mean
  let a := m.tradeProbability
  have ha : 0 < a := hA
  have he : 2 * (μ / a) * μ - (μ / a) ^ 2 * a = μ ^ 2 / a := by field_simp; ring
  change (m.moments .onAllocation).second = μ ^ 2 / a ↔ _
  rw [← he, h.second_moment_support_eq_iff (μ / a)]
  constructor
  · exact fun hprice => ⟨_, hprice⟩
  · rintro ⟨c, hc⟩
    have hpay : m.payment =ᵐ[quantileMeasure] fun q => c * m.allocation q := by
      filter_upwards [hc, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hqc hq
      rcases (h.allocation_mem ⟨q, hq⟩).1.eq_or_lt with hz | hpos
      · simp [← hz, h.payment_zero_of_no_allocation ⟨q, hq⟩ hz.symm]
      · exact (div_eq_iff hpos.ne').mp (hqc hpos)
    have hμ : μ = c * a := (integral_congr_ae hpay).trans (integral_const_mul _ _)
    simpa only [(div_eq_iff ha.ne').2 hμ] using hc

/-- Without trade, both the mean and the realized second moment vanish. -/
theorem Feasible.moments_zero_of_no_trade (h : Feasible D m) (hA : m.tradeProbability = 0) (rule : PayRule) :
    m.moments rule = ⟨0, 0⟩ := by
  have hxpos : 0 ≤ᵐ[quantileMeasure] m.allocation :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq => (h.allocation_mem ⟨q, hq⟩).1
  have hx := (integral_eq_zero_iff_of_nonneg_ae hxpos h.allocation_integrable).mp hA
  have hp : m.payment =ᵐ[quantileMeasure] 0 := by
    filter_upwards [hx, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q h0 hq
    exact h.payment_zero_of_no_allocation ⟨q, hq⟩ h0
  apply congrArg₂ Moments.mk (integral_eq_zero_of_ae hp)
  apply integral_eq_zero_of_ae
  filter_upwards [hp] with q hq
  have hzero : m.payment q = 0 := hq
  cases rule <;> simp [PayRule.secondAt, hzero]

end MV
