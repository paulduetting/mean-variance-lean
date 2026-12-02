import MV.GuaranteeBenchmark
import Mathlib.MeasureTheory.Function.L2Space

/-! # Permissible variations of Model A schedules

Pooling the highest valuations at a lower type's contract preserves all IC/IR constraints.
Optimality along a line segment of feasible schedules gives a first-order integral inequality.
-/

noncomputable section

open Set MeasureTheory

namespace MV

variable {D : Demand} {m n : Schedule}

/-- Mix interim schedules using a probability independent of the buyer's report. -/
def Schedule.mix (m n : Schedule) (w : ℝ) : Schedule where
  allocation q := (1 - w) * m.allocation q + w * n.allocation q
  payment q := (1 - w) * m.payment q + w * n.payment q

theorem Feasible.mix (hm : Feasible D m) (hn : Feasible D n) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    Feasible D (m.mix n w) := by
  have hw' := sub_nonneg.mpr hw.2
  have hu (q t : Quantile) : (m.mix n w).utility D q t =
      (1 - w) * m.utility D q t + w * n.utility D q t := by
    unfold Schedule.utility Schedule.mix; ring
  constructor
  · intro q
    refine ⟨add_nonneg (mul_nonneg hw' (hm.allocation_mem q).1) (mul_nonneg hw.1 (hn.allocation_mem q).1), ?_⟩
    have hh := add_le_add (mul_le_mul_of_nonneg_left (hm.allocation_mem q).2 hw')
      (mul_le_mul_of_nonneg_left (hn.allocation_mem q).2 hw.1)
    simpa [Schedule.mix] using hh
  · intro q; exact add_nonneg (mul_nonneg hw' (hm.payment_nonneg q)) (mul_nonneg hw.1 (hn.payment_nonneg q))
  · intro q t; rw [hu, hu]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm.ic q t) hw') (mul_le_mul_of_nonneg_left (hn.ic q t) hw.1)
  · intro q; rw [hu]; exact add_nonneg (mul_nonneg hw' (hm.ir q)) (mul_nonneg hw.1 (hn.ir q))

/-- Give buyers with valuations above the cutoff type's value that type's contract. -/
def Schedule.poolTop (m : Schedule) (d : Quantile) : Schedule where
  allocation q := m.allocation (max q d.1)
  payment q := m.payment (max q d.1)

theorem Feasible.poolTop (h : Feasible D m) (d : Quantile) : Feasible D (m.poolTop d) := by
  have hu (q t : Quantile) : (m.poolTop d).utility D q t = m.utility D q (max t d) := rfl
  have hdiff (q t : Quantile) : m.utility D q t = m.utility D d t + (D.value q - D.value d) * m.allocation t := by
    unfold Schedule.utility; ring
  constructor
  · intro q; exact h.allocation_mem (max q d)
  · intro q; exact h.payment_nonneg (max q d)
  · intro q t; rw [hu, hu]
    rcases le_total d q with hd | hq
    · rw [max_eq_left hd]; exact h.ic q (max t d)
    · rw [max_eq_right hq, hdiff q (max t d), hdiff q d]
      exact add_le_add (h.ic d (max t d)) (mul_le_mul_of_nonneg_left
        (h.allocation_antitoneOn d.property (max t d).property (le_max_right t d))
        (sub_nonneg.mpr (D.strictAntiOn.antitoneOn q.property d.property hq)))
  · intro q; rw [hu]
    rcases le_total d q with hd | hq
    · rw [max_eq_left hd]; exact h.ir q
    · rw [max_eq_right hq, hdiff q d]
      exact add_nonneg (h.ir d) (mul_nonneg (sub_nonneg.mpr
        (D.strictAntiOn.antitoneOn q.property d.property hq)) (h.allocation_mem d).1)

private theorem inner_optimal {lam : ℝ} (hl : 0 < lam)
    (ho : OptimalAt {b | Feasible D b} (fun b => b.moments .unconditional) lam m)
    (hn : Feasible D n) :
    2 * ((m.moments .unconditional).mean + 1 / (2 * lam)) * (n.moments .unconditional).mean -
      (n.moments .unconditional).second ≤
    2 * ((m.moments .unconditional).mean + 1 / (2 * lam)) * (m.moments .unconditional).mean -
      (m.moments .unconditional).second := by
  have hh := ho.2 n hn
  change (n.moments .unconditional).payoff lam ≤ (m.moments .unconditional).payoff lam at hh
  unfold Moments.payoff Moments.variance at hh
  have hscale : 2 * lam * (1 / (2 * lam)) = 1 := by field_simp
  apply (mul_le_mul_iff_right₀ hl).mp
  nlinarith only [hh, mul_nonneg hl.le (sq_nonneg ((m.moments .unconditional).mean - (n.moments .unconditional).mean)),
    congrArg (· * (m.moments .unconditional).mean) hscale, congrArg (· * (n.moments .unconditional).mean) hscale]

theorem Feasible.payment_memLp_two (h : Feasible D m) : MemLp m.payment 2 quantileMeasure :=
  (memLp_two_iff_integrable_sq h.payment_integrable.aestronglyMeasurable).2 h.payment_sq_integrable

theorem Feasible.payment_variation_integrable (hm : Feasible D m) (hn : Feasible D n) (s : ℝ) :
    Integrable (fun q => (m.payment q - s) * (m.payment q - n.payment q)) quantileMeasure :=
  (hm.payment_memLp_two.sub (memLp_const s)).integrable_mul (hm.payment_memLp_two.sub hn.payment_memLp_two)

/-- The first-order condition for changing a Model A optimal schedule toward any feasible schedule. -/
theorem modelA_first_order {lam : ℝ} (hl : 0 < lam)
    (ho : OptimalAt {b | Feasible D b} (fun b => b.moments .unconditional) lam m)
    (hn : Feasible D n) :
    (∫ q, (m.payment q - ((m.moments .unconditional).mean + 1 / (2 * lam))) *
      (m.payment q - n.payment q) ∂quantileMeasure) ≤ 0 := by
  have hm : Feasible D m := ho.1
  let s := (m.moments .unconditional).mean + 1 / (2 * lam)
  let z q := m.payment q - n.payment q
  let gain q := (m.payment q - s) * z q
  have hz : MemLp z 2 quantileMeasure := hm.payment_memLp_two.sub hn.payment_memLp_two
  have hg : Integrable gain quantileMeasure := hm.payment_variation_integrable hn s
  let G := ∫ q, gain q ∂quantileMeasure
  let B := ∫ q, z q ^ 2 ∂quantileMeasure
  have hB : 0 ≤ B := integral_nonneg fun q => sq_nonneg _
  have hscore (b : Schedule) (hb : Feasible D b) :
      (∫ q, 2 * s * b.payment q - b.payment q ^ 2 ∂quantileMeasure) =
        2 * s * (b.moments .unconditional).mean - (b.moments .unconditional).second := by
    rw [integral_sub (hb.payment_integrable.const_mul _) hb.payment_sq_integrable, integral_const_mul]; rfl
  have hbound (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : (2 * w) * G - w ^ 2 * B ≤ 0 := by
    let b := m.mix n w
    have hb : Feasible D b := hm.mix hn hw
    have hdiff (q : ℝ) : 2 * w * gain q - w ^ 2 * z q ^ 2 =
        (2 * s * b.payment q - b.payment q ^ 2) - (2 * s * m.payment q - m.payment q ^ 2) := by
      dsimp [b, Schedule.mix, gain, z]; ring
    have hscoreI (b : Schedule) (hf : Feasible D b) :
        Integrable (fun q => 2 * s * b.payment q - b.payment q ^ 2) quantileMeasure :=
      (hf.payment_integrable.const_mul _).sub hf.payment_sq_integrable
    have hid : (2 * w) * G - w ^ 2 * B =
        (2 * s * (b.moments .unconditional).mean - (b.moments .unconditional).second) -
        (2 * s * (m.moments .unconditional).mean - (m.moments .unconditional).second) := by
      calc
        _ = ∫ q, 2 * w * gain q - w ^ 2 * z q ^ 2 ∂quantileMeasure := by
          rw [integral_sub (hg.const_mul _) (hz.integrable_sq.const_mul _), integral_const_mul, integral_const_mul]
        _ = _ := by simp_rw [hdiff]; rw [integral_sub (hscoreI b hb) (hscoreI m hm), hscore b hb, hscore m hm]
    exact hid ▸ sub_nonpos.mpr (inner_optimal hl ho hb)
  change G ≤ 0
  by_contra! hpos
  let w := G / (B + G)
  have hden := add_pos_of_nonneg_of_pos hB hpos
  have hw : 0 < w := div_pos hpos hden
  have hw1 : w ≤ 1 := (div_le_one hden).2 (le_add_of_nonneg_left hB)
  have he : w * (B + G) = G := div_mul_cancel₀ _ hden.ne'
  have hsmall : w * B ≤ G := by nlinarith only [he, mul_nonneg hw.le hpos.le]
  have hh := hbound w ⟨hw.le, hw1⟩
  nlinarith only [hh, mul_le_mul_of_nonneg_left hsmall hw.le, mul_pos hw hpos]

end MV
