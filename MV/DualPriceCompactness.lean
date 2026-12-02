import MV.DualScore

/-! # A compact family containing the optimal dual price

Every bounded nonincreasing price agrees almost everywhere with the scaled
tail of a cutoff law. Tangents to the square give continuous affine lower
bounds for each score as a function of that law.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {z : ℝ → ℝ}

/-- The cutoff law in this definition parameterizes a dual price profile. -/
def tailPrice (D : Demand) (ρ : CutoffLaw) (q : ℝ) : ℝ := D.value 0*(mixture D ρ).allocation q

theorem antitone_tailPrice (D : Demand) (ρ : CutoffLaw) : Antitone (tailPrice D ρ) := by
  intro a b hab
  apply mul_le_mul_of_nonneg_left _ D.top_pos.le
  have hi (q : ℝ) : Integrable (fun t : Quantile => (posted D t).allocation q) (ρ : Measure Quantile) :=
    (integrable_const 1).indicator (measurableSet_lt measurable_const measurable_subtype_coe)
  apply integral_mono (hi b) (hi a)
  intro t
  by_cases h : b < t.1
  · simp [posted,h,hab.trans_lt h]
  · simp [posted,h]
    split <;> norm_num

theorem tailPrice_admissible (D : Demand) (ρ : CutoffLaw) : DualPrice D (tailPrice D ρ) := by
  refine ⟨(antitone_tailPrice D ρ).measurable.aemeasurable, fun q => ?_⟩
  obtain ⟨hx,hu⟩ := (mixture_feasible D ρ).allocation_mem q
  exact ⟨mul_nonneg D.top_pos.le hx, by simpa [tailPrice] using mul_le_mul_of_nonneg_left hu D.top_pos.le⟩

theorem exists_tailPrice_of_antitone (hz : DualPrice D z) (ha : AntitoneOn z (Icc 0 1)) :
    ∃ ρ, z =ᵐ[quantileMeasure] tailPrice D ρ := by
  let x q := z q / D.value 0
  let n : Schedule := ⟨x, fun q => D.value q*x q + ∫ y in q..1, x y*deriv D.value y⟩
  have hn : Feasible D n := by
    apply (feasible_iff_payment_identity D n (fun q => ⟨div_nonneg (hz.bounds q).1 D.top_pos.le,
      (div_le_one D.top_pos).2 (hz.bounds q).2⟩)).2
    exact ⟨fun _ ha' _ hb h => div_le_div_of_nonneg_right (ha ha' hb h) D.top_pos.le, fun _ => rfl⟩
  refine ⟨hn.cutoffLaw, ?_⟩
  filter_upwards [hn.cutoffLaw_represents.allocation] with q hq
  change z q / D.value 0 = _ at hq
  rw [tailPrice, ← hq]
  field_simp [D.top_pos.ne']

private theorem continuous_weighted_tail (D : Demand) {g : ℝ → ℝ} (hg : Integrable g quantileMeasure) :
    Continuous (fun ρ : CutoffLaw => ∫ q, g q*tailPrice D ρ q ∂quantileMeasure) := by
  have hc : Continuous (fun ρ : CutoffLaw => ∫ q, g q*(mixture D ρ).allocation q ∂quantileMeasure) := by
    simp_rw [integral_weighted_allocation D _ hg]
    exact ProbabilityMeasure.continuous_integral_continuousMap (⟨_,continuous_cutoff_primitive hg⟩ : C(Quantile,ℝ))
  apply (continuous_const.mul hc : Continuous (fun ρ : CutoffLaw =>
    D.value 0 * ∫ q, g q*(mixture D ρ).allocation q ∂quantileMeasure)).congr
  intro ρ
  change D.value 0*(∫ q, g q*(mixture D ρ).allocation q ∂quantileMeasure) = _
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun q => by dsimp [tailPrice]; ring)

/-- At a fixed cutoff and reference price, the tangent to the squared price is exact. -/
private theorem cutoffScore_lower_support (D : Demand) (s : ℝ) (t : Quantile) (ρ : CutoffLaw) :
    ∃ f : CutoffLaw → ℝ, Continuous f ∧ f ρ = cutoffScore D s (tailPrice D ρ) t ∧
      ∀ σ, f σ ≤ cutoffScore D s (tailPrice D σ) t := by
  let r := tailPrice D ρ
  let v := D.value t
  let c q := 2*s*v-(r q)^2
  let a q := 2*(r q-v)
  let g := (Iio t.val).indicator a
  have hr := (tailPrice_admissible D ρ).integrable
  have hc : Integrable c quantileMeasure := (integrable_const _).sub hr.2
  have ha : Integrable a quantileMeasure := (hr.1.sub (integrable_const v)).const_mul _
  have hg : Integrable g quantileMeasure := ha.indicator measurableSet_Iio
  let f (σ : CutoffLaw) := (∫ q in Iio t.val, c q ∂quantileMeasure) + ∫ q, g q*tailPrice D σ q ∂quantileMeasure
  have hi (σ : CutoffLaw) : Integrable (fun q => a q*tailPrice D σ q) quantileMeasure := by
    apply ((integrable_allocation_mul ha (mixture_feasible D σ).allocation_integrable.aestronglyMeasurable
      (mixture_feasible D σ).allocation_mem).const_mul (D.value 0)).congr
    exact .of_forall fun q => by dsimp [tailPrice]; ring
  have form (σ : CutoffLaw) : f σ = ∫ q in Iio t.val, c q + a q*tailPrice D σ q ∂quantileMeasure := by
    rw [integral_add hc.integrableOn (hi σ).integrableOn]
    apply congrArg (_ + ·)
    rw [← integral_indicator measurableSet_Iio]
    exact integral_congr_ae (.of_forall fun q => by by_cases h : q ∈ Iio t.val <;> simp [g,h])
  refine ⟨f, continuous_const.add (continuous_weighted_tail D hg), ?_, ?_⟩
  · rw [form, cutoffScore]
    apply integral_congr_ae (.of_forall fun q => ?_)
    dsimp [c,a,r,v]
    ring
  · intro σ
    rw [form, cutoffScore]
    have hu := (tailPrice_admissible D σ).integrable
    apply integral_mono (hc.add (hi σ)).integrableOn
      (((((integrable_const s).sub hu.1).const_mul 2).mul_const (D.value t)).add hu.2).integrableOn
    intro q
    dsimp [c,a,v]
    nlinarith [sq_nonneg (tailPrice D σ q-r q)]

/-- The maximum over cutoffs attains its minimum on the family of scaled tails. -/
theorem exists_min_tail_dualBound (D : Demand) (s : ℝ) :
    ∃ ρ : CutoffLaw, ∀ σ, dualBound D s (tailPrice D ρ) ≤ dualBound D s (tailPrice D σ) := by
  have hl : LowerSemicontinuous (fun ρ : CutoffLaw => dualBound D s (tailPrice D ρ)) := by
    intro ρ y hy
    obtain ⟨t, ht⟩ := ((tailPrice_admissible D ρ).maximum s).1
    obtain ⟨f, hc, he, hall⟩ := cutoffScore_lower_support D s t ρ
    have hfy : y < f ρ := by rwa [he, ht]
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hfy)] with σ hσ
    exact hσ.trans_le ((hall σ).trans ((tailPrice_admissible D σ).score_le s t))
  obtain ⟨ρ, _, hρ⟩ := LowerSemicontinuousOn.exists_isMinOn
    (show (univ : Set CutoffLaw).Nonempty from ⟨diracCutoff ⊥, mem_univ _⟩) isCompact_univ (hl.lowerSemicontinuousOn univ)
  exact ⟨ρ, fun σ => hρ (mem_univ σ)⟩

end MV
