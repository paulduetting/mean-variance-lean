import MV.Representation
import MV.TailGeometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Truthful utility and right-continuous cutoff schedules

IC bounds the difference quotient by the allocations at the two reports.
On a canonical schedule this gives the right derivative even at an allocation jump.
A cutoff law is identified by the allocation almost everywhere, including the mass
at either endpoint.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace MV

def Schedule.truthfulUtility (m : Schedule) (D : Demand) (q : ℝ) : ℝ :=
  D.value q * m.allocation q - m.payment q

variable {D : Demand} {m : Schedule}

theorem Feasible.truthfulUtility_antitoneOn (h : Feasible D m) :
    AntitoneOn (m.truthfulUtility D) (Icc 0 1) := by
  intro x hx y hy hxy
  apply sub_nonneg.mp
  exact (mul_nonneg (sub_nonneg.mpr (D.strictAntiOn.antitoneOn hx hy hxy))
    (h.allocation_mem ⟨y,hy⟩).1).trans (h.utility_bounds ⟨x,hx⟩ ⟨y,hy⟩).1

theorem Feasible.continuousOn_truthfulUtility (h : Feasible D m) :
    ContinuousOn (m.truthfulUtility D) (Icc 0 1) := by
  have upper (q t : Quantile) :
      m.truthfulUtility D q - m.truthfulUtility D t ≤ |D.value q - D.value t| := by
    refine (h.utility_bounds q t).2.trans ?_
    rcases le_total 0 (D.value q - D.value t) with hd | hd
    · exact (mul_le_of_le_one_right hd (h.allocation_mem q).2).trans (le_abs_self _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hd (h.allocation_mem q).1).trans (abs_nonneg _)
  intro q hq
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp (D.continuousOn q hq) ε he
  refine ⟨δ,hδ,fun {t} ht hqt => lt_of_le_of_lt ?_ (hh ht hqt)⟩
  simp only [Real.dist_eq]
  refine abs_le.mpr ⟨?_, upper ⟨t,ht⟩ ⟨q,hq⟩⟩
  rw [abs_sub_comm (D.value t)]
  linarith only [upper ⟨q,hq⟩ ⟨t,ht⟩]

private theorem rightContinuous_cutoffIntegral (ν : CutoffLaw) (v : Quantile → ℝ) (hv : Continuous v) (q : ℝ) :
    ContinuousWithinAt (fun x : ℝ => ∫ t : Quantile, if x < t.1 then v t else 0 ∂(ν : Measure Quantile))
      (Ici q) q := by
  have hi := hv.integrable_of_hasCompactSupport (μ := (ν : Measure Quantile)) (HasCompactSupport.of_compactSpace v)
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖v t‖) ?_ ?_ hi.norm ?_
  · exact .of_forall fun x => (hi.indicator (measurableSet_lt measurable_const measurable_subtype_coe)).aestronglyMeasurable
  · exact .of_forall fun x => .of_forall fun t => by split_ifs <;> simp
  · refine .of_forall fun t => ?_
    apply tendsto_const_nhds.congr'
    by_cases h : q < t.1
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with x hx
      simp [h, show x < t.1 from hx]
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp [h, not_lt.mpr ((le_of_not_gt h).trans hx)]

theorem mixture_allocation_rightContinuous (D : Demand) (ν : CutoffLaw) (q : ℝ) :
    ContinuousWithinAt (mixture D ν).allocation (Ici q) q :=
  rightContinuous_cutoffIntegral ν (fun _ => 1) continuous_const q

theorem mixture_payment_rightContinuous (D : Demand) (ν : CutoffLaw) (q : ℝ) :
    ContinuousWithinAt (mixture D ν).payment (Ici q) q :=
  rightContinuous_cutoffIntegral ν (fun t => D.value t) D.continuousOn.restrict q

/-- Right limits identify versions at every type below one, including the top valuation. -/
theorem eq_of_ae_eq_rightContinuous {f g : ℝ → ℝ} (h : f =ᵐ[quantileMeasure] g)
    {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hf : ContinuousWithinAt f (Ici q) q)
    (hg : ContinuousWithinAt g (Ici q) q) : f q = g q := by
  apply tendsto_nhds_unique_of_frequently_eq (hf.mono Ioi_subset_Ici_self).tendsto (hg.mono Ioi_subset_Ici_self).tendsto
  intro hn
  obtain ⟨b,hqb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have hd := (volume : Measure ℝ).dense_of_ae (ae_imp_of_ae_restrict h)
  obtain ⟨x,hp,hx⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (lt_min hqb hq.2))
  exact hsub ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩ (hp ⟨hq.1.trans hx.1.le,hx.2.le.trans (min_le_right _ _)⟩)

/-- The buyer's envelope derivative at every interior type for a right-continuous allocation. -/
theorem Feasible.hasDerivWithinAt_truthfulUtility (h : Feasible D m) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hx : ContinuousWithinAt m.allocation (Ici q) q) :
    HasDerivWithinAt (m.truthfulUtility D) (deriv D.value q * m.allocation q) (Ici q) q := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_diff_left]
  have hv := ((D.differentiableAt_value hq).hasDerivAt.tendsto_slope).mono_left (nhdsGT_le_nhdsNE q)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hv.mul tendsto_const_nhds) (hv.mul (hx.mono Ioi_subset_Ici_self).tendsto)
  all_goals
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hq.2)] with t hqt ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le.trans (show q < t from hqt).le, le_of_lt ht⟩
    have H := h.utility_bounds ⟨t,ht'⟩ ⟨q,Ioo_subset_Icc_self hq⟩
    change (D.value t-D.value q)*m.allocation q ≤ m.truthfulUtility D t-m.truthfulUtility D q ∧
      m.truthfulUtility D t-m.truthfulUtility D q ≤ (D.value t-D.value q)*m.allocation t at H
    simp only [slope_def_field, div_mul_eq_mul_div]
    first | exact (div_le_div_iff_of_pos_right (sub_pos.mpr hqt)).mpr H.1
          | exact (div_le_div_iff_of_pos_right (sub_pos.mpr hqt)).mpr H.2

/-- Positive allocation gives strictly positive truthful utility below the highest cutoff. -/
theorem Feasible.truthfulUtility_pos_of_rightContinuous (h : Feasible D m) {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (hc : ContinuousWithinAt m.allocation (Ici q) q) (hx : 0 < m.allocation q) : 0 < m.truthfulUtility D q := by
  have ha := (hc.mono Ioi_subset_Ici_self).tendsto.eventually (lt_mem_nhds hx)
  have he : ∀ᶠ t in 𝓝[>] q, q < t ∧ 0 < m.allocation t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin, ha, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hq.2)] with t ht hx ht1
    exact ⟨ht,hx,ht1⟩
  obtain ⟨t,ht,hxt,ht1⟩ := he.exists
  let r : Quantile := ⟨q,hq.1,hq.2.le⟩
  let u : Quantile := ⟨t,hq.1.trans (show q < t from ht).le,le_of_lt ht1⟩
  have hv := D.strictAntiOn r.property u.property ht
  have hh := (mul_pos (sub_pos.mpr hv) hxt).trans_le (h.utility_bounds r u).1
  exact (h.ir u).trans_lt (sub_pos.mp hh)

theorem ae_quantile_interior : ∀ᵐ q ∂quantileMeasure, q ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,
    (volume.restrict (Icc (0 : ℝ) 1)).ae_ne 0, (volume.restrict (Icc (0 : ℝ) 1)).ae_ne 1] with q hq h0 h1
  exact ⟨lt_of_le_of_ne hq.1 h0.symm,lt_of_le_of_ne hq.2 h1⟩

theorem cutoffLaw_eq_of_allocation_ae (D : Demand) {ν ρ : CutoffLaw}
    (ha : (mixture D ν).allocation =ᵐ[quantileMeasure] (mixture D ρ).allocation) : ν = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_Iic (ν : Measure Quantile) (ρ : Measure Quantile)
  intro q
  by_cases ht : q = ⊤
  · simp [ht]
  have hq : q.1 < 1 := lt_of_le_of_ne q.property.2 (fun he => ht (Subtype.ext he))
  have h := eq_of_ae_eq_rightContinuous ha ⟨q.property.1,hq⟩
    (mixture_allocation_rightContinuous D ν q) (mixture_allocation_rightContinuous D ρ q)
  rw [mixture_allocation_eq_tail, mixture_allocation_eq_tail, measureReal_def, measureReal_def] at h
  have he := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_compl measurableSet_Ioi (measure_ne_top _ _), he]
  simp

end MV
