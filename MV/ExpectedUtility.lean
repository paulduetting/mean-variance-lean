import MV.Cutoffs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The fixed-mean binary comparison in Proposition 4

Utilities are real functions restricted to nonnegative transfers. No value
for the arbitrary utility baseline at zero is imposed.
-/

noncomputable section

open Set MeasureTheory

namespace MV

structure AdmissibleUtility (U : ℝ → ℝ) : Prop where
  monotoneOn : MonotoneOn U (Ici 0)
  concaveOn : ConcaveOn ℝ (Ici 0) U
  continuousAtZero : ContinuousWithinAt U (Ici 0) 0

theorem AdmissibleUtility.continuousOn {U : ℝ → ℝ} (hU : AdmissibleUtility U) :
    ContinuousOn U (Ici 0) := by
  have hi : ContinuousOn U (Ioi 0) := by
    simpa only [interior_Ici] using hU.concaveOn.continuousOn_interior
  intro z hz
  rcases (show 0 ≤ z from hz).eq_or_lt with h | h
  · subst z
    exact hU.continuousAtZero
  · exact (hi.continuousAt (Ioi_mem_nhds h)).continuousWithinAt

def binaryEU (U : ℝ → ℝ) (mean trade : ℝ) : ℝ :=
  trade * U (mean / trade) + (1 - trade) * U 0

/-- If sale pays a constant and the mean stays fixed, more frequent sales improve EU. -/
theorem binaryEU_mono_trade {U : ℝ → ℝ} (hU : ConcaveOn ℝ (Ici 0) U)
    {μ a b : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (hab : a ≤ b) :
    binaryEU U μ a ≤ binaryEU U μ b := by
  have hbpos := lt_of_lt_of_le ha hab
  have hr : 0 ≤ a / b := div_nonneg ha.le hbpos.le
  have hr' : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hbpos).mpr hab)
  have hj := hU.2 (show μ / a ∈ Ici (0 : ℝ) from div_nonneg hμ ha.le)
    (show (0 : ℝ) ∈ Ici 0 by simp) hr hr' (by ring)
  have hm : a / b * (μ / a) = μ / b := by field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, hm] at hj
  have hscale := mul_le_mul_of_nonneg_left hj hbpos.le
  have ht : b * (a / b) = a := by field_simp
  rw [mul_add, ← mul_assoc, ht, ← mul_assoc, mul_sub, mul_one, ht] at hscale
  unfold binaryEU
  linarith only [hscale]

/-- Expected utility under deterministic sale-contingent payments. The no-trade
baseline is kept outside the integral, using the unit mass of buyer quantiles. -/
def Schedule.expectedUtilityB (m : Schedule) (U : ℝ → ℝ) : ℝ :=
  U 0 + ∫ q, m.allocation q * (U (m.conditionalPrice q) - U 0) ∂quantileMeasure

theorem posted_expectedUtilityB (D : Demand) (b : Quantile) (U : ℝ → ℝ) :
    (posted D b).expectedUtilityB U = U 0 + b.1 * (U (D.value b) - U 0) := by
  have h (q : ℝ) : (posted D b).allocation q * (U ((posted D b).conditionalPrice q) - U 0) =
      if q < b.1 then U (D.value b) - U 0 else 0 := by
    by_cases hq : q < b.1 <;> simp [posted, Schedule.conditionalPrice, hq]
  unfold Schedule.expectedUtilityB
  simp_rw [h]
  rw [show (∫ q, (if q < b.1 then U (D.value b) - U 0 else 0) ∂quantileMeasure) = _
    from integral_on_sale b (U (D.value b) - U 0)]

/-- A finite affine upper support at every positive payment. -/
theorem utility_supporting_slope {U : ℝ → ℝ} (hU : ConcaveOn ℝ (Ici 0) U)
    {c : ℝ} (hc : 0 < c) :
    ∃ k : ℝ, ∀ y, 0 ≤ y → U y ≤ U c + k * (y - c) := by
  let rightSlopes := (fun z => (U z - U c) / (z - c)) '' Ioi c
  have hne : rightSlopes.Nonempty := nonempty_Ioi.image _
  have hbd : BddAbove rightSlopes := by
    refine ⟨(U c - U 0) / (c - 0), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hU.slope_anti_adjacent (x := 0) (by simp) (hc.trans hz).le hc hz
  refine ⟨sSup rightSlopes, fun y hy => ?_⟩
  rcases lt_trichotomy y c with h | rfl | h
  · have hk : sSup rightSlopes ≤ (U c - U y) / (c - y) := by
      apply csSup_le hne
      rintro _ ⟨z, hz, rfl⟩
      exact hU.slope_anti_adjacent hy (hc.trans hz).le h hz
    linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hk]
  · simp
  · exact (sub_le_iff_le_add'.mp ((div_le_iff₀ (sub_pos.mpr h)).mp
      (le_csSup hbd (show (U y - U c) / (y - c) ∈ rightSlopes from ⟨y, h, rfl⟩))))

theorem Feasible.conditionalPrice_mem {D : Demand} {m : Schedule} (h : Feasible D m)
    (q : Quantile) : m.conditionalPrice q ∈ Icc 0 (D.value 0) := by
  refine ⟨div_nonneg (h.payment_nonneg q) (h.allocation_mem q).1, ?_⟩
  rcases (h.allocation_mem q).1.eq_or_lt with hz | hpos
  · simp [Schedule.conditionalPrice, ← hz, D.top_pos.le]
  · exact (h.conditionalPrice_le q hpos).trans
      (D.strictAntiOn.antitoneOn ⟨le_rfl, zero_le_one⟩ q.property q.property.1)

theorem Feasible.utility_gain_integrable {D : Demand} {m : Schedule} (h : Feasible D m)
    (hx : Integrable m.allocation quantileMeasure) (hp : Integrable m.payment quantileMeasure)
    {U : ℝ → ℝ} (hU : AdmissibleUtility U) :
    Integrable (fun q => m.allocation q * (U (m.conditionalPrice q) - U 0)) quantileMeasure := by
  have hc : Continuous (fun y : ℝ => U (max y 0)) :=
    hU.continuousOn.comp_continuous (continuous_id.max continuous_const) (fun y => le_max_right y 0)
  have hm : AEMeasurable (fun q => U (m.conditionalPrice q)) quantileMeasure := by
    refine (hc.measurable.comp_aemeasurable (hp.aemeasurable.div hx.aemeasurable)).congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
    exact congrArg U (max_eq_left (h.conditionalPrice_mem ⟨q, hq⟩).1)
  refine (integrable_const (U (D.value 0) - U 0)).mono'
    ((hx.aemeasurable.mul (hm.sub aemeasurable_const)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
  have hr := h.conditionalPrice_mem ⟨q, hq⟩
  have hl := hU.monotoneOn (by simp : (0 : ℝ) ∈ Ici 0) hr.1 hr.1
  have hh := hU.monotoneOn hr.1 D.top_pos.le hr.2
  have ha := h.allocation_mem ⟨q, hq⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hl))]
  calc
    _ ≤ 1 * (U (m.conditionalPrice q) - U 0) :=
      mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hl)
    _ ≤ _ := by simpa using sub_le_sub_right hh (U 0)

/-- A same-mean posted price that sells at least as often improves every admissible EU.
An affine support at the posted price proves the comparison directly. -/
theorem posted_eu_dominates_of_matching_mean {D : Demand} {m : Schedule} (h : Feasible D m)
    (hx : Integrable m.allocation quantileMeasure) (hp : Integrable m.payment quantileMeasure)
    (b : Quantile) (hA : m.tradeProbability ≤ b.1)
    (hmean : D.revenue b = (m.moments .onAllocation).mean) {U : ℝ → ℝ} (hU : AdmissibleUtility U) :
    m.expectedUtilityB U ≤ (posted D b).expectedUtilityB U := by
  rw [posted_expectedUtilityB]
  unfold Schedule.expectedUtilityB
  apply add_le_add_right
  rcases (D.value_nonneg b).eq_or_lt with hz | hz
  · have h0 : (m.moments .onAllocation).mean = 0 := by simp [← hmean, Demand.revenue, ← hz]
    have hnonneg : 0 ≤ᵐ[quantileMeasure] m.payment :=
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono
        fun q hq => h.payment_nonneg ⟨q, hq⟩
    have hp0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hp).mp h0
    have hi : (∫ q, m.allocation q * (U (m.conditionalPrice q) - U 0) ∂quantileMeasure) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hp0] with q hq
      simp [Schedule.conditionalPrice, show m.payment q = 0 from hq]
    simp [hi, ← hz]
  · obtain ⟨k, hk⟩ := utility_supporting_slope hU.concaveOn hz
    let c := U (D.value b) - k * D.value b - U 0
    have hc : 0 ≤ c := by dsimp [c]; linarith only [hk 0 le_rfl]
    have hpoint (q : Quantile) : m.allocation q * (U (m.conditionalPrice q) - U 0) ≤
        c * m.allocation q + k * m.payment q := by
      have ha := h.allocation_mem q
      have hlink : m.allocation q * m.conditionalPrice q = m.payment q := by
        rcases ha.1.eq_or_lt with heq | hpos
        · simp [← heq, h.payment_zero_of_no_allocation q heq.symm]
        · unfold Schedule.conditionalPrice
          field_simp
      calc
        _ ≤ m.allocation q * (U (D.value b) + k * (m.conditionalPrice q - D.value b) - U 0) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (hk _ (h.conditionalPrice_mem q).1) _) ha.1
        _ = _ := by dsimp [c]; rw [← hlink]; ring
    have hi := integral_mono_ae (h.utility_gain_integrable hx hp hU) ((hx.const_mul c).add (hp.const_mul k))
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono
        fun q hq => hpoint ⟨q, hq⟩)
    have bound : (∫ q, m.allocation q * (U (m.conditionalPrice q) - U 0) ∂quantileMeasure) ≤
        c * m.tradeProbability + k * (m.moments .onAllocation).mean := by
      simpa only [Pi.add_apply, integral_add (hx.const_mul c) (hp.const_mul k), integral_const_mul,
        Schedule.tradeProbability, Schedule.moments] using hi
    calc
      _ ≤ c * m.tradeProbability + k * (m.moments .onAllocation).mean := bound
      _ ≤ c * b.1 + k * (m.moments .onAllocation).mean := by gcongr
      _ = _ := by rw [← hmean]; dsimp [c, Demand.revenue]; ring

/-- Proposition 4, sufficiency on the canonical domain of (3). The cutoff depends on `U`. -/
theorem tail_posted_eu_optimal_for_mixtures (D : Demand) (r : Quantile)
    (hleft : ∀ t : Quantile, t ≤ r → D.revenue t ≤ D.revenue r)
    (htail : ConcaveOn ℝ (Icc r.1 1) D.revenue) (U : ℝ → ℝ) (hU : AdmissibleUtility U) :
    ∃ t : Quantile, ExPostIR D (posted D t) ∧ ∀ ν : CutoffLaw, (mixture D ν).expectedUtilityB U ≤
      (posted D t).expectedUtilityB U := by
  let g (t : ℝ) := U 0 + t * (U (D.value t) - U 0)
  have huv : ContinuousOn (U ∘ D.value) (Icc 0 1) :=
    hU.continuousOn.comp D.continuousOn (fun q hq => D.value_nonneg ⟨q, hq⟩)
  have hg : ContinuousOn g (Icc 0 1) :=
    continuousOn_const.add (continuousOn_id.mul (huv.sub continuousOn_const))
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg
  refine ⟨⟨t, ht⟩, (posted_feasible D ⟨t, ht⟩).conditionalPrice_le, fun ν => ?_⟩
  obtain ⟨b, hA, hmean⟩ := mixture_matching_cutoff D ν r hleft htail
  refine (posted_eu_dominates_of_matching_mean (mixture_feasible D ν)
    (mixture_allocation_integrable D ν) (mixture_payment_integrable D ν) b hA hmean hU).trans ?_
  rw [posted_expectedUtilityB, posted_expectedUtilityB]
  exact hmax b.property

end MV
