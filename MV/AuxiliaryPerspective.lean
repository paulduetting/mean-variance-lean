import MV.ScalarReduction
import MV.ModelAPooling

/-! # Equality for the allocation-contingent perspective

At positive auxiliary benchmarks a post earns strictly positive value. At any
benchmark two optimal interim schedules have an optimal midpoint. Equality
in the pointwise perspective inequality then identifies the conditional prices
on their common sales, with zero allocations included by cross multiplication.
-/

noncomputable section
open Set MeasureTheory

namespace MV

theorem auxiliaryValue_pos (D : Demand) {s : ℝ} (hs : 0 < s) : 0 < auxiliaryValue D s := by
  let P := min s (D.value 0 / 2)
  have hp : 0 < P := lt_min hs (half_pos D.top_pos)
  have hV : P < D.value 0 := (min_le_right _ _).trans_lt (half_lt_self D.top_pos)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one D.continuousOn
    (show P ∈ Icc (D.value 1) (D.value 0) from ⟨D.bottom ▸ hp.le,hV.le⟩)
  let q : Quantile := ⟨t,ht⟩
  have hq : 0 < q.1 := lt_of_le_of_ne ht.1 (fun h => hV.ne (he ▸ congrArg D.value h.symm))
  have h2 : 0 < 2*s-P := by linarith only [show P ≤ s from min_le_left _ _, hs]
  refine lt_of_lt_of_le ?_ ((posted_feasible D q).auxiliary_le_value s)
  rw [Moments.auxiliary, posted_mean, posted_second, Demand.revenue, show D.value q = P from he]
  linarith only [mul_pos (mul_pos hq hp) h2]

/-- The optimal midpoint and the equality case of the perspective, with no division by zero. -/
theorem auxiliary_midpoint_equality {D : Demand} {s : ℝ} {m n : Schedule}
    (hm : IsAuxiliaryOptimal D s m) (hn : IsAuxiliaryOptimal D s n) :
    IsAuxiliaryOptimal D s (m.mix n (1/2)) ∧
    ∀ᵐ q ∂quantileMeasure,
      m.payment q * (m.mix n (1/2)).allocation q = (m.mix n (1/2)).payment q * m.allocation q := by
  let j := m.mix n (1/2)
  have hj : Feasible D j := hm.1.mix hn.1 (by constructor <;> norm_num)
  let S (k : Schedule) (q : ℝ) := PayRule.onAllocation.secondAt k q
  let gap (q : ℝ) := S m q + S n q - 2*S j q
  have hi {k : Schedule} (hk : Feasible D k) : Integrable (S k) quantileMeasure :=
    hk.contingent_second_integrable hk.allocation_integrable hk.payment_integrable
  have hig : Integrable gap quantileMeasure := ((hi hm.1).add (hi hn.1)).sub ((hi hj).const_mul 2)
  have identity (q : Quantile) : gap q = m.allocation q*(m.conditionalPrice q-j.conditionalPrice q)^2 +
      n.allocation q*(n.conditionalPrice q-j.conditionalPrice q)^2 := by
    have e := hj.secondAt_support_gap q (j.conditionalPrice q)
    rw [sub_self, zero_pow (by decide), mul_zero] at e
    have em := hm.1.secondAt_support_gap q (j.conditionalPrice q)
    have en := hn.1.secondAt_support_gap q (j.conditionalPrice q)
    have hA : 2*j.allocation q = m.allocation q+n.allocation q := by dsimp [j,Schedule.mix]; ring
    have hP : 2*j.payment q = m.payment q+n.payment q := by dsimp [j,Schedule.mix]; ring
    unfold gap S
    linarith only [e,em,en,congrArg (· * (j.conditionalPrice q)^2) hA,congrArg (· * (2*j.conditionalPrice q)) hP]
  have hnon : 0 ≤ᵐ[quantileMeasure] gap :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
      (identity ⟨q,hq⟩) ▸ add_nonneg (mul_nonneg (hm.1.allocation_mem ⟨q,hq⟩).1 (sq_nonneg _))
        (mul_nonneg (hn.1.allocation_mem ⟨q,hq⟩).1 (sq_nonneg _))
  have hG : (∫ q, gap q ∂quantileMeasure) =
      (m.moments .onAllocation).second + (n.moments .onAllocation).second - 2*(j.moments .onAllocation).second := by
    dsimp only [gap]
    rw [integral_sub (show Integrable (fun q => S m q + S n q) quantileMeasure from (hi hm.1).add (hi hn.1)) ((hi hj).const_mul 2),
      integral_add (hi hm.1) (hi hn.1), integral_const_mul]
    rfl
  have hmean : 2*(j.moments .onAllocation).mean = (m.moments .onAllocation).mean + (n.moments .onAllocation).mean := by
    change 2*(∫ q, (1-1/2)*m.payment q + (1/2)*n.payment q ∂quantileMeasure) = _
    rw [integral_add (hm.1.payment_integrable.const_mul _) (hn.1.payment_integrable.const_mul _),
      integral_const_mul, integral_const_mul]
    change _ = (∫ q, m.payment q ∂quantileMeasure)+(∫ q, n.payment q ∂quantileMeasure)
    ring
  have hsum := congrArg (· * (2*s)) hmean
  have hle := hm.2 j hj
  have he := hm.value_eq.symm.trans hn.value_eq
  unfold Moments.auxiliary at hle he
  have hzero : (∫ q, gap q ∂quantileMeasure) = 0 := le_antisymm (by linarith only [hG,hsum,hle,he]) (integral_nonneg_of_ae hnon)
  have hopt : IsAuxiliaryOptimal D s j := by
    refine ⟨hj, fun k hk => (hm.2 k hk).trans ?_⟩
    unfold Moments.auxiliary
    linarith only [hG,hzero,hsum,he]
  refine ⟨hopt, ?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnon hig).mp hzero,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq0 hq
  let t : Quantile := ⟨q,hq⟩
  have heq : m.allocation t*(m.conditionalPrice t-j.conditionalPrice t)^2 = 0 := by
    apply le_antisymm _ (mul_nonneg (hm.1.allocation_mem t).1 (sq_nonneg _))
    exact (le_add_of_nonneg_right (mul_nonneg (hn.1.allocation_mem t).1 (sq_nonneg _))).trans_eq ((identity t).symm.trans hq0)
  rcases mul_eq_zero.mp heq with h | h
  · change m.payment t*j.allocation t = j.payment t*m.allocation t
    simp [h,hm.1.payment_zero_of_no_allocation t h]
  · have hp := sub_eq_zero.mp (sq_eq_zero_iff.mp h)
    change m.payment t*j.allocation t = j.payment t*m.allocation t
    rw [← hm.1.conditionalPrice_mul_allocation t, ← hj.conditionalPrice_mul_allocation t, hp]
    ring

end MV
