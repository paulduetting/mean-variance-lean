import MV.Primitives
import Mathlib.Tactic.Linarith

/-! # Incentive compatibility and payment uniqueness

On a fine grid of equally spaced valuations, IC bounds successive changes in truthful
utility by the allocations at the two ends. The bounds below also compare two schedules
whose allocations can disagree at jumps. No density bound at the endpoints is needed.
-/

noncomputable section

open Set

namespace MV

variable {D : Demand} {m n : Schedule}

/-- The allocation of an incentive-compatible schedule decreases in the buyer quantile. -/
theorem Feasible.allocation_antitoneOn (h : Feasible D m) : AntitoneOn m.allocation (Icc 0 1) := by
  intro q hq t ht hqt
  rcases hqt.eq_or_lt with rfl | hqt
  · exact le_rfl
  have hqIC := h.ic ⟨q, hq⟩ ⟨t, ht⟩
  have htIC := h.ic ⟨t, ht⟩ ⟨q, hq⟩
  change D.value q * m.allocation t - m.payment t ≤ D.value q * m.allocation q - m.payment q at hqIC
  change D.value t * m.allocation q - m.payment q ≤ D.value t * m.allocation t - m.payment t at htIC
  by_contra! hbad
  nlinarith only [hqIC, htIC, mul_pos (sub_pos.mpr (D.strictAntiOn hq ht hqt)) (sub_pos.mpr hbad)]

/-- The lowest valuation pins down truthful utility. -/
theorem Feasible.utility_zero_of_value_zero (h : Feasible D m) (q : Quantile)
    (hq : D.value q = 0) : m.utility D q q = 0 := by
  apply le_antisymm _ (h.ir q)
  simpa [Schedule.utility, hq] using h.payment_nonneg q

/-- The two IC inequalities compare utilities without assuming continuity of the allocation. -/
theorem Feasible.utility_bounds (h : Feasible D m) (q t : Quantile) :
    (D.value q - D.value t) * m.allocation t ≤ m.utility D q q - m.utility D t t ∧
    m.utility D q q - m.utility D t t ≤ (D.value q - D.value t) * m.allocation q := by
  have hl := h.ic q t
  have hu := h.ic t q
  unfold Schedule.utility at *
  constructor <;> linarith

private theorem utility_grid_bound (hm : Feasible D m) (hn : Feasible D n)
    (hcross : ∀ q t : Quantile, q < t → m.allocation t ≤ n.allocation q)
    {d : ℝ} (hd : 0 < d) (k : ℕ) (q : Quantile) (hq : D.value q = (k : ℝ) * d) :
    m.utility D q q - n.utility D q q ≤ d * (m.allocation q + n.allocation q) := by
  induction k generalizing q with
  | zero =>
    have hz : D.value q = 0 := by simpa using hq
    rw [hm.utility_zero_of_value_zero q hz, hn.utility_zero_of_value_zero q hz, sub_self]
    exact mul_nonneg hd.le (add_nonneg (hm.allocation_mem q).1 (hn.allocation_mem q).1)
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hq
    obtain ⟨t, ht, hvt⟩ := intermediate_value_Icc' q.property.2
      (D.continuousOn.mono (Icc_subset_Icc_left q.property.1))
      (show (k : ℝ) * d ∈ Icc (D.value 1) (D.value q) by
        rw [D.bottom, hq]; exact ⟨by positivity, le_add_of_nonneg_right hd.le⟩)
    let s : Quantile := ⟨t, q.property.1.trans ht.1, ht.2⟩
    have hvs : D.value s = (k : ℝ) * d := hvt
    have hqs : q < s := by
      apply lt_of_le_of_ne (show q ≤ s from ht.1)
      intro heq
      rw [← heq, hq] at hvs
      linarith
    have hstep : D.value q - D.value s = d := by rw [hq, hvs]; ring
    have hmStep := (hm.utility_bounds q s).2
    have hnStep := (hn.utility_bounds q s).1
    rw [hstep] at hmStep hnStep
    nlinarith only [ih s hvs, hmStep, hnStep, mul_le_mul_of_nonneg_left (hcross q s hqs) hd.le]

private theorem utility_le_of_cross (hm : Feasible D m) (hn : Feasible D n)
    (hcross : ∀ q t : Quantile, q < t → m.allocation t ≤ n.allocation q) (q : Quantile) :
    m.utility D q q ≤ n.utility D q q := by
  rcases (D.value_nonneg q).eq_or_lt with hz | hv
  · rw [hm.utility_zero_of_value_zero q hz.symm, hn.utility_zero_of_value_zero q hz.symm]
  by_contra! hbad
  let gap := m.utility D q q - n.utility D q q
  have hgap : 0 < gap := sub_pos.mpr hbad
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * D.value q / gap)
  have hkpos : 0 < (k : ℝ) := (div_pos (by positivity) hgap).trans hk
  let d := D.value q / (k : ℝ)
  have hd : 0 < d := div_pos hv hkpos
  have hq : D.value q = (k : ℝ) * d := by dsimp [d]; field_simp
  have hgrid := utility_grid_bound hm hn hcross hd k q hq
  have hsum := add_le_add (hm.allocation_mem q).2 (hn.allocation_mem q).2
  have hle : gap ≤ 2 * d := hgrid.trans (by
    linarith only [mul_le_mul_of_nonneg_left hsum hd.le])
  have hkbig := (div_lt_iff₀ hgap).mp hk
  nlinarith only [mul_le_mul_of_nonneg_left hle hkpos.le, hkbig, hq]

/-- Two feasible schedules with interlacing allocations give identical truthful utilities at
*every* type. The chosen allocations and transfers at an indifferent type can differ. -/
theorem Feasible.utility_eq_of_interlacing (hm : Feasible D m) (hn : Feasible D n)
    (hmn : ∀ q t : Quantile, q < t → m.allocation t ≤ n.allocation q)
    (hnm : ∀ q t : Quantile, q < t → n.allocation t ≤ m.allocation q) (q : Quantile) :
    m.utility D q q = n.utility D q q :=
  le_antisymm (utility_le_of_cross hm hn hmn q) (utility_le_of_cross hn hm hnm q)

end MV
