import MV.ApproximationGrid

/-! # Rounding a cutoff law and bounding the change in the induced schedule -/

noncomputable section
open Set MeasureTheory

namespace MV.IntervalGrid

variable (G : IntervalGrid 1)

def Supported (ν : CutoffLaw) : Prop := ∀ᵐ t ∂(ν : Measure Quantile), t.val ∈ G.nodes

def roundedLaw (ν : CutoffLaw) : CutoffLaw := ν.map G.roundUp_mono.measurable.aemeasurable

theorem roundedLaw_supported (ν : CutoffLaw) : G.Supported (G.roundedLaw ν) :=
  (ae_map_iff G.roundUp_mono.measurable.aemeasurable
    (G.nodes.finite_toSet.measurableSet.preimage measurable_subtype_coe)).mpr
    (.of_forall fun t => (G.upper_spec t).1)

private theorem integral_rounded {ν : CutoffLaw} {g : Quantile → ℝ}
    (hg : Integrable g (G.roundedLaw ν : Measure Quantile)) :
    (∫ t, g t ∂(G.roundedLaw ν : Measure Quantile)) = ∫ t, g (G.roundUp t) ∂(ν : Measure Quantile) :=
  integral_map G.roundUp_mono.measurable.aemeasurable hg.aestronglyMeasurable

private theorem rounded_integrable {ν : CutoffLaw} {g : Quantile → ℝ}
    (hg : Integrable g (G.roundedLaw ν : Measure Quantile)) :
    Integrable (fun t => g (G.roundUp t)) (ν : Measure Quantile) :=
  (integrable_map_measure hg.aestronglyMeasurable G.roundUp_mono.measurable.aemeasurable).mp hg

private theorem sale_integrable (ν : CutoffLaw) {w : Quantile → ℝ} (hw : Continuous w) (q : ℝ) :
    Integrable (fun t : Quantile => if q < t.val then w t else 0) (ν : Measure Quantile) :=
  (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (measurableSet_lt measurable_const measurable_subtype_coe)

private theorem allocation_le_rounded (D : Demand) (ν : CutoffLaw) (q : ℝ) :
    (mixture D ν).allocation q ≤ (mixture D (G.roundedLaw ν)).allocation q := by
  let X (t : Quantile) := (posted D t).allocation q
  have hX (ρ : CutoffLaw) : Integrable X (ρ : Measure Quantile) := sale_integrable ρ continuous_const q
  change (∫ t, X t ∂(ν : Measure Quantile)) ≤ ∫ t, X t ∂(G.roundedLaw ν : Measure Quantile)
  rw [G.integral_rounded (hX _)]
  apply integral_mono (hX _) (G.rounded_integrable (hX _))
  intro t
  by_cases h : q < t.val
  · have hr : q < (G.roundUp t).val := h.trans_le (G.upper_spec t).2
    simp [X,posted,h,hr]
  · by_cases h' : q < (G.roundUp t).val <;> simp [X,posted,h,h']

theorem rounded_allocation_L1 (D : Demand) (ν : CutoffLaw) :
    (∫ q, |(mixture D (G.roundedLaw ν)).allocation q-(mixture D ν).allocation q| ∂quantileMeasure) ≤ G.mesh := by
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (G.allocation_le_rounded D ν _))]
  rw [integral_sub (mixture_allocation_integrable _ _) (mixture_allocation_integrable _ _)]
  change (mixture _ _).tradeProbability-(mixture _ _).tradeProbability ≤ _
  rw [mixture_tradeProbability,mixture_tradeProbability]
  have hi (ρ : CutoffLaw) : Integrable (fun t : Quantile => t.val) (ρ : Measure Quantile) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [G.integral_rounded (hi _), ← integral_sub (G.rounded_integrable (hi _)) (hi _)]
  simpa using integral_mono ((G.rounded_integrable (hi _)).sub (hi ν)) (integrable_const G.mesh)
    (fun t => (le_abs_self ((G.roundUp t).val-t.val)).trans (G.roundUp_dist t))

private theorem payment_error_at (D : Demand) (ν : CutoffLaw) (q : ℝ) :
    |(mixture D (G.roundedLaw ν)).payment q-(mixture D ν).payment q| ≤
      D.valueModulus G.mesh+D.value 0*((mixture D (G.roundedLaw ν)).allocation q-(mixture D ν).allocation q) := by
  let P (t : Quantile) := (posted D t).payment q
  let X (t : Quantile) := (posted D t).allocation q
  have hP (ρ : CutoffLaw) : Integrable P (ρ : Measure Quantile) := sale_integrable ρ D.continuousOn.restrict q
  have hX (ρ : CutoffLaw) : Integrable X (ρ : Measure Quantile) := sale_integrable ρ continuous_const q
  have bound (t : Quantile) : |P (G.roundUp t)-P t| ≤ D.valueModulus G.mesh+D.value 0*(X (G.roundUp t)-X t) := by
    have ht : t.val ≤ (G.roundUp t).val := (G.upper_spec t).2
    have hω := D.valueModulus_nonneg G.mesh_nonneg
    by_cases h : q < t.val
    · simpa [P,X,posted,h,h.trans_le ht] using D.le_valueModulus (G.roundUp_dist t)
    · by_cases hr : q < (G.roundUp t).val
      · have htop := D.strictAntiOn.antitoneOn (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
            (G.roundUp t).property (G.roundUp t).property.1
        simpa [P,X,posted,h,hr,abs_of_nonneg (D.value_nonneg _)] using htop.trans (le_add_of_nonneg_left hω)
      · simpa [P,X,posted,h,hr] using hω
  change |(∫ t, P t ∂(G.roundedLaw ν : Measure Quantile))-(∫ t, P t ∂(ν : Measure Quantile))| ≤
    _+_*((∫ t, X t ∂(G.roundedLaw ν : Measure Quantile))-(∫ t, X t ∂(ν : Measure Quantile)))
  rw [G.integral_rounded (hP _),G.integral_rounded (hX _),← integral_sub (G.rounded_integrable (hP _)) (hP ν),
    ← integral_sub (G.rounded_integrable (hX _)) (hX ν)]
  have ix : Integrable (fun t => D.value 0*(X (G.roundUp t)-X t)) (ν : Measure Quantile) :=
    ((G.rounded_integrable (hX _)).sub (hX ν)).const_mul _
  refine abs_integral_le_integral_abs.trans ((integral_mono ((G.rounded_integrable (hP _)).sub (hP ν)).abs
    ((integrable_const (D.valueModulus G.mesh)).add ix) bound).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (D.valueModulus G.mesh)) ix, integral_const_mul]
  simp

theorem rounded_payment_L1 (D : Demand) (ν : CutoffLaw) :
    (∫ q, |(mixture D (G.roundedLaw ν)).payment q-(mixture D ν).payment q| ∂quantileMeasure) ≤
      D.valueModulus G.mesh+D.value 0*G.mesh := by
  have ix := (mixture_allocation_integrable D (G.roundedLaw ν)).sub (mixture_allocation_integrable D ν)
  have ip := ((mixture_payment_integrable D (G.roundedLaw ν)).sub (mixture_payment_integrable D ν)).abs
  have h := integral_mono ip ((integrable_const (D.valueModulus G.mesh)).add (ix.const_mul (D.value 0)))
    (G.payment_error_at D ν)
  have ha := G.rounded_allocation_L1 D ν
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (G.allocation_le_rounded D ν _))] at ha
  refine h.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (D.valueModulus G.mesh)) (ix.const_mul (D.value 0)), integral_const_mul]
  simpa using add_le_add_left (mul_le_mul_of_nonneg_left ha D.top_pos.le) (D.valueModulus G.mesh)

end MV.IntervalGrid
