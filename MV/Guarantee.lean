import MV.Cutoffs
import Mathlib.Tactic.Linarith

/-! # The quantitative reduction in Proposition 3

The estimate compares a posted price to the mean revenue of a cutoff law with
bounded average price. `MV.PostedGuarantee` proves this input for an optimal
benchmark and derives both inequalities of Proposition 3.
-/

noncomputable section

open Set MeasureTheory

namespace MV

private theorem low_price_boundary (D : Demand) {s : ℝ} (hs : 0 ≤ s) :
    ∃ d : Quantile, 3 * D.value d ≤ s ∧ d.1 * s ≤ 3 * D.revenue d := by
  by_cases htop : D.value 0 ≤ s / 3
  · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · change 3 * D.value 0 ≤ s
      linarith
    · simp [Demand.revenue]
  · have hK : s / 3 ∈ Icc (D.value 1) (D.value 0) := by
      rw [D.bottom]
      exact ⟨by positivity, (le_of_not_ge htop)⟩
    obtain ⟨d, hd, hv⟩ := intermediate_value_Icc' zero_le_one D.continuousOn hK
    refine ⟨⟨d, hd⟩, ?_, ?_⟩
    · change 3 * D.value d ≤ s
      rw [hv]
      linarith
    · change d * s ≤ 3 * (d * D.value d)
      rw [hv]
      exact le_of_eq (by ring)

/-- The quantitative step in Proposition 3, with an explicit average-cutoff-price cap. -/
theorem posted_guarantee_of_price_cap (D : Demand) (ν : CutoffLaw) {lam : ℝ} (hlam : 0 < lam)
    (hcap : (∫ t : Quantile, D.value t ∂(ν : Measure Quantile)) ≤
      ((mixture D ν).moments .unconditional).mean + 1 / (2 * lam)) :
    ∃ t : Quantile, ∀ rule : PayRule,
      (3 / 16 : ℝ) * ((mixture D ν).moments .unconditional).mean ≤
        ((posted D t).moments rule).payoff lam := by
  let μ := ((mixture D ν).moments .unconditional).mean
  let s := μ + 1 / (2 * lam)
  have hμeq : μ = ∫ w : Quantile, D.revenue w ∂(ν : Measure Quantile) := mixture_mean _ _ _
  have hμ : 0 ≤ μ := hμeq ▸ integral_nonneg (fun w : Quantile => mul_nonneg w.property.1 (D.value_nonneg w))
  have hprice : (∫ w : Quantile, D.value w ∂(ν : Measure Quantile)) ≤ s := hcap
  have hVi : Integrable (fun w : Quantile => D.value w) (ν : Measure Quantile) :=
    D.continuousOn.restrict.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRi : Integrable (fun w : Quantile => D.revenue w) (ν : Measure Quantile) :=
    D.continuousOn_revenue.restrict.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨d, hdCheap, hdCover⟩ := low_price_boundary D (show 0 ≤ s by dsimp [s]; positivity)
  have hsub : Icc d.1 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left d.property.1
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr d.property.2)
    (D.continuousOn_revenue.mono hsub)
  let t : Quantile := ⟨u, hsub hu⟩
  have ht : d ≤ t := hu.1
  have hRt : 0 ≤ D.revenue t := mul_nonneg t.property.1 (D.value_nonneg t)

  -- Split the revenue of each cutoff at d, then average the pointwise bound.
  have hsplit (w : Quantile) : D.revenue w ≤ D.revenue t + d.1 * D.value w := by
    rcases le_total d.1 w.1 with h | h
    · exact (hmax ⟨h, w.property.2⟩).trans
        (le_add_of_nonneg_right (mul_nonneg d.property.1 (D.value_nonneg w)))
    · exact (mul_le_mul_of_nonneg_right h (D.value_nonneg w)).trans
        (le_add_of_nonneg_left hRt)
  have hbound := integral_mono hRi ((integrable_const (D.revenue t)).add (hVi.const_mul d.1)) hsplit
  simp only [Pi.add_apply, integral_add (integrable_const (D.revenue t)) (hVi.const_mul d.1),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← hμeq] at hbound
  have hfour : μ ≤ 4 * D.revenue t := by
    have hdR : D.revenue d ≤ D.revenue t := hmax ⟨le_rfl, d.property.2⟩
    linarith only [hbound, mul_le_mul_of_nonneg_left hprice d.property.1, hdCover, hdR]

  -- If w exceeds t, the extra buyers pay v(w) ≤ v(t). The estimate also holds at t = 1.
  have hlow (w : Quantile) : D.revenue w ≤ t.1 * D.value w + (1 - t.1) * D.value t := by
    rcases le_total w.1 t.1 with h | h
    · exact (mul_le_mul_of_nonneg_right h (D.value_nonneg w)).trans
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr t.property.2) (D.value_nonneg t)))
    · have hv := D.strictAntiOn.antitoneOn t.property w.property h
      unfold Demand.revenue
      nlinarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hv),
        mul_nonneg (sub_nonneg.mpr w.property.2) (D.value_nonneg w)]
  have hlowMean := integral_mono hRi ((hVi.const_mul t.1).add (integrable_const _)) hlow
  simp only [Pi.add_apply, integral_add (hVi.const_mul t.1) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← hμeq] at hlowMean
  have hcheap : 3 * D.value t ≤ s := by
    linarith only [D.strictAntiOn.antitoneOn d.property t.property ht, hdCheap]
  have hpenalty : lam * (1 - t.1) * D.value t ≤ 1 / 4 := by
    have hsm : s - μ = 1 / (2 * lam) := by dsimp [s]; ring
    have htwo : 2 * (1 - t.1) * D.value t ≤ 1 / (2 * lam) := by
      nlinarith only [hlowMean, mul_le_mul_of_nonneg_left hprice t.property.1, hsm,
        mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hcheap)]
    linarith only [(le_div_iff₀ (show 0 < 2 * lam by positivity)).mp htwo]
  refine ⟨t, fun rule => ?_⟩
  change (3 / 16 : ℝ) * μ ≤ _
  calc
    _ ≤ (3 / 4 : ℝ) * D.revenue t := by linarith only [hfour]
    _ ≤ (1 - lam * (1 - t.1) * D.value t) * D.revenue t := by
      apply mul_le_mul_of_nonneg_right _ hRt
      linarith only [hpenalty]
    _ = _ := by rw [posted_payoff]; unfold Demand.revenue; ring

end MV
