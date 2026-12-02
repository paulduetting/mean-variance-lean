import MV.AuxiliaryMenu

/-! # Right variations of the Model B auxiliary objective

The perspective gap along a line segment gives an exact difference quotient.
The correction vanishes wherever the original allocation is zero, even if the
deviation serves those buyers. A uniform bound permits dominated convergence.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {m n : Schedule}

/-- The gain from pooling the conditional prices, per unit of deviation weight.
At zero weight the ratio is one on trade and zero elsewhere. -/
def priceMixCorrection (m n : Schedule) (w q : ℝ) : ℝ :=
  ((1-w)*m.allocation q / (m.mix n w).allocation q) *
    n.allocation q * (m.conditionalPrice q-n.conditionalPrice q)^2

private theorem auxiliaryAt_mix (hm : Feasible D m) (hn : Feasible D n) {w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) (s : ℝ) (q : Quantile) :
    auxiliaryAt s (m.mix n w) q = (1-w)*auxiliaryAt s m q + w*auxiliaryAt s n q +
      w*priceMixCorrection m n w q := by
  let x := m.allocation q
  let y := n.allocation q
  let r := m.conditionalPrice q
  let u := n.conditionalPrice q
  have hx : 0 ≤ x := (hm.allocation_mem q).1
  have hy : 0 ≤ y := (hn.allocation_mem q).1
  have hxw := mul_nonneg (sub_nonneg.mpr hw.2.le) hx
  have hyw := mul_nonneg hw.1.le hy
  unfold auxiliaryAt priceMixCorrection
  rw [hm.secondAt_eq_allocation_mul_sq q, hn.secondAt_eq_allocation_mul_sq q]
  simp only [PayRule.secondAt, Schedule.mix]
  rw [← hm.conditionalPrice_mul_allocation q, ← hn.conditionalPrice_mul_allocation q]
  change 2*s*((1-w)*(r*x)+w*(u*y)) - ((1-w)*(r*x)+w*(u*y))^2 / ((1-w)*x+w*y) =
    (1-w)*(2*s*(r*x)-x*r^2) + w*(2*s*(u*y)-y*u^2) +
      w*((1-w)*x/((1-w)*x+w*y)*y*(r-u)^2)
  by_cases hz : (1-w)*x+w*y = 0
  · have ex : x = 0 := (mul_eq_zero.mp (show (1-w)*x=0 by linarith)).resolve_left (sub_pos.mpr hw.2).ne'
    have ey : y = 0 := (mul_eq_zero.mp (show w*y=0 by linarith)).resolve_left hw.1.ne'
    simp [ex,ey]
  · field_simp [hz]
    ring

theorem Feasible.aemeasurable_conditionalPrice (hm : Feasible D m) :
    AEMeasurable m.conditionalPrice quantileMeasure :=
  hm.payment_integrable.aemeasurable.div hm.allocation_integrable.aemeasurable

private theorem correction_measurable (hm : Feasible D m) (hn : Feasible D n) (w : ℝ) :
    AEStronglyMeasurable (priceMixCorrection m n w) quantileMeasure := by
  have hx := hm.allocation_integrable.aemeasurable
  have hy := hn.allocation_integrable.aemeasurable
  exact ((((aemeasurable_const.mul hx).div ((aemeasurable_const.mul hx).add (aemeasurable_const.mul hy))).mul
    hy).mul ((hm.aemeasurable_conditionalPrice.sub hn.aemeasurable_conditionalPrice).pow_const 2)).aestronglyMeasurable

private theorem correction_bound (hm : Feasible D m) (hn : Feasible D n) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) (q : Quantile) :
    ‖priceMixCorrection m n w q‖ ≤ (D.value 0)^2 := by
  let a := (1-w)*m.allocation q
  let b := w*n.allocation q
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hw.2) (hm.allocation_mem q).1
  have hb : 0 ≤ b := mul_nonneg hw.1 (hn.allocation_mem q).1
  have hab : a / (a+b) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg ha (add_nonneg ha hb), ?_⟩
    by_cases hz : a+b = 0
    · simp [hz]
    · exact (div_le_one ((add_nonneg ha hb).lt_of_ne' hz)).2 (le_add_of_nonneg_right hb)
  have hr := hm.conditionalPrice_mem q
  have hu := hn.conditionalPrice_mem q
  let d := m.conditionalPrice q-n.conditionalPrice q
  have hd : |d| ≤ D.value 0 := abs_le.mpr ⟨by dsimp [d]; linarith [hu.2,hr.1],
    by dsimp [d]; linarith [hr.2,hu.1]⟩
  have hc := mul_le_mul hab.2 (hn.allocation_mem q).2 (hn.allocation_mem q).1 zero_le_one
  change ‖a/(a+b)*n.allocation q*d^2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hab.1 (hn.allocation_mem q).1) (sq_nonneg _))]
  calc
    _ ≤ 1 * d^2 := mul_le_mul_of_nonneg_right (by simpa using hc) (sq_nonneg _)
    _ ≤ _ := by simpa using pow_le_pow_left₀ (abs_nonneg d) hd 2

private theorem correction_bound_ae (hm : Feasible D m) (hn : Feasible D n) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ q ∂quantileMeasure, ‖priceMixCorrection m n w q‖ ≤ (D.value 0)^2 :=
  (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
    correction_bound hm hn hw ⟨q,hq⟩

theorem integrable_priceMixCorrection (hm : Feasible D m) (hn : Feasible D n) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) : Integrable (priceMixCorrection m n w) quantileMeasure :=
  (integrable_const _).mono' (correction_measurable hm hn w) (correction_bound_ae hm hn hw)

private theorem correction_continuousAt_zero (m n : Schedule) (q : ℝ) :
    ContinuousAt (fun w => priceMixCorrection m n w q) 0 := by
  by_cases hx : m.allocation q = 0
  · simpa [priceMixCorrection,hx] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0)
  · unfold priceMixCorrection Schedule.mix
    fun_prop (disch := simpa using hx)

theorem auxiliary_mix_eq (hm : Feasible D m) (hn : Feasible D n) {w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    ((m.mix n w).moments .onAllocation).auxiliary s =
      (1-w)*(m.moments .onAllocation).auxiliary s + w*(n.moments .onAllocation).auxiliary s +
      w*∫ q, priceMixCorrection m n w q ∂quantileMeasure := by
  have hc := integrable_priceMixCorrection hm hn (Ioo_subset_Icc_self hw)
  have hir : Integrable (fun q => (1-w)*auxiliaryAt s m q + w*auxiliaryAt s n q) quantileMeasure :=
    ((integrable_auxiliaryAt hm s).const_mul _).add ((integrable_auxiliaryAt hn s).const_mul _)
  rw [← integral_auxiliaryAt (hm.mix hn (Ioo_subset_Icc_self hw)), ← integral_auxiliaryAt hm,
    ← integral_auxiliaryAt hn, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_auxiliaryAt hm s).const_mul _) ((integrable_auxiliaryAt hn s).const_mul _),
    ← integral_add hir (hc.const_mul _)]
  apply integral_congr_ae
  exact (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
    auxiliaryAt_mix hm hn hw s ⟨q,hq⟩

/-- The true right derivative, including deviations that open a new allocation region. -/
theorem hasDerivWithinAt_auxiliary_mix (hm : Feasible D m) (hn : Feasible D n) (s : ℝ) :
    HasDerivWithinAt (fun w => ((m.mix n w).moments .onAllocation).auxiliary s)
      ((n.moments .onAllocation).auxiliary s - (m.moments .onAllocation).auxiliary s +
        ∫ q, priceMixCorrection m n 0 q ∂quantileMeasure) (Ici 0) 0 := by
  have he : ∀ᶠ w in 𝓝[>] (0:ℝ), w ∈ Ioo (0:ℝ) 1 :=
    by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with w h₁ h₂
       exact ⟨h₁,h₂⟩
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (D.value 0)^2)
    (.of_forall (correction_measurable hm hn))
    (he.mono fun w hw => correction_bound_ae hm hn (Ioo_subset_Icc_self hw)) (integrable_const _)
    (.of_forall fun q => (correction_continuousAt_zero m n q).continuousWithinAt.tendsto)
  have hm0 : m.mix n 0 = m := by cases m; simp [Schedule.mix]
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_diff_left]
  apply (tendsto_const_nhds.add ht).congr'
  filter_upwards [he] with w hw
  rw [slope_def_field, hm0, auxiliary_mix_eq hm hn hw, sub_zero]
  field_simp [hw.1.ne']
  ring

/-- A one-sided maximum along a single feasible segment has nonpositive variation. -/
theorem auxiliary_variation_nonpos_of_segment {s : ℝ} (hm : Feasible D m) (hn : Feasible D n)
    (hmax : ∀ w ∈ Icc (0 : ℝ) 1, ((m.mix n w).moments .onAllocation).auxiliary s ≤
      (m.moments .onAllocation).auxiliary s) :
    (n.moments .onAllocation).auxiliary s - (m.moments .onAllocation).auxiliary s +
      (∫ q, priceMixCorrection m n 0 q ∂quantileMeasure) ≤ 0 := by
  have hd := hasDerivWithinAt_auxiliary_mix hm hn s
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_diff_left] at hd
  apply le_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with w hw hlt
  rw [slope_def_field, sub_zero, show m.mix n 0 = m by cases m; simp [Schedule.mix]]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _ ⟨hw.le,hlt.le⟩)) hw.le

theorem IsAuxiliaryOptimal.variation_nonpos {s : ℝ} (h : IsAuxiliaryOptimal D s m) (hn : Feasible D n) :
    (n.moments .onAllocation).auxiliary s - (m.moments .onAllocation).auxiliary s +
      (∫ q, priceMixCorrection m n 0 q ∂quantileMeasure) ≤ 0 :=
  auxiliary_variation_nonpos_of_segment h.1 hn (fun _ hw => h.2 _ (h.1.mix hn hw))

end MV
