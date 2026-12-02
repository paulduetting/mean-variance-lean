import MV.TruthfulEnvelope
import Mathlib.MeasureTheory.Measure.Support

/-! # Allocation regions of a cutoff law

The first and last cutoffs are the extrema of the topological support. The
strict-sale convention fixes the value of the allocation at the last cutoff.
-/

noncomputable section
open Set MeasureTheory Topology

namespace MV

def firstCutoff (ν : CutoffLaw) : Quantile := sInf (ν : Measure Quantile).support
def lastCutoff (ν : CutoffLaw) : Quantile := sSup (ν : Measure Quantile).support

theorem firstCutoff_isLeast (ν : CutoffLaw) : IsLeast (ν : Measure Quantile).support (firstCutoff ν) :=
  Measure.isClosed_support.isCompact.isLeast_sInf (Measure.nonempty_support (NeZero.ne _))

theorem lastCutoff_isGreatest (ν : CutoffLaw) : IsGreatest (ν : Measure Quantile).support (lastCutoff ν) :=
  Measure.isClosed_support.isCompact.isGreatest_sSup (Measure.nonempty_support (NeZero.ne _))

theorem firstCutoff_le_lastCutoff (ν : CutoffLaw) : firstCutoff ν ≤ lastCutoff ν :=
  (firstCutoff_isLeast ν).2 (lastCutoff_isGreatest ν).1

/-- Strictly positive trade occurs exactly before the last support point. -/
theorem mixture_allocation_pos_iff (D : Demand) (ν : CutoffLaw) (q : Quantile) :
    0 < (mixture D ν).allocation q ↔ q < lastCutoff ν := by
  rw [mixture_allocation_eq_tail, measureReal_def, ENNReal.toReal_pos_iff]
  constructor
  · rintro ⟨hp,_⟩
    obtain ⟨t, ht, hs⟩ := Measure.nonempty_inter_support_of_pos hp
    exact ht.trans_le ((lastCutoff_isGreatest ν).2 hs)
  · intro hq
    exact ⟨(Measure.mem_support_iff_forall _).mp (lastCutoff_isGreatest ν).1 _ (Ioi_mem_nhds hq),
      measure_lt_top _ _⟩

theorem mixture_allocation_zero_iff (D : Demand) (ν : CutoffLaw) (q : Quantile) :
    (mixture D ν).allocation q = 0 ↔ lastCutoff ν ≤ q := by
  rw [← not_lt, ← mixture_allocation_pos_iff D ν q, not_lt]
  exact ⟨fun he => he.le, fun he => le_antisymm he ((mixture_feasible D ν).allocation_mem q).1⟩

/-- Every buyer strictly before the first cutoff pays the mean posted price and trades surely. -/
theorem mixture_before_first (D : Demand) (ν : CutoffLaw) {q : Quantile} (hq : q < firstCutoff ν) :
    (mixture D ν).allocation q = 1 ∧
      (mixture D ν).payment q = ∫ t : Quantile, D.value t ∂(ν : Measure Quantile) := by
  have hs : ∀ᵐ t ∂(ν : Measure Quantile), q < t :=
    Filter.Eventually.mono (Measure.support_mem_ae (μ := (ν : Measure Quantile))) fun _ ht =>
      hq.trans_le ((firstCutoff_isLeast ν).2 ht)
  constructor
  · change (∫ t : Quantile, if q.val < t.val then 1 else (0 : ℝ) ∂(ν : Measure Quantile)) = 1
    calc
      _ = ∫ _ : Quantile, (1 : ℝ) ∂(ν : Measure Quantile) :=
        integral_congr_ae (hs.mono fun _ ht => if_pos ht)
      _ = _ := by simp
  · exact integral_congr_ae (hs.mono fun _ ht => if_pos ht)

/-- Strictly between the extremal cutoffs, trade is genuinely fractional. -/
theorem mixture_between_cutoffs (D : Demand) (ν : CutoffLaw) {q : Quantile}
    (ha : firstCutoff ν < q) (hb : q < lastCutoff ν) :
    (mixture D ν).allocation q ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨(mixture_allocation_pos_iff D ν q).2 hb, ?_⟩
  have hp : 0 < (ν : Measure Quantile) (Iic q) :=
    ((Measure.mem_support_iff_forall _).mp (firstCutoff_isLeast ν).1 _ (Iio_mem_nhds ha)).trans_le
      (measure_mono Iio_subset_Iic_self)
  have he := measure_compl (μ := (ν : Measure Quantile)) measurableSet_Iic (measure_ne_top _ (Iic q))
  rw [compl_Iic, measure_univ] at he
  rw [mixture_allocation_eq_tail, measureReal_def, he, ENNReal.toReal_sub_of_le
    (prob_le_one) (by simp), ENNReal.toReal_one]
  linarith only [ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)]

/-- A trading buyer pays at least the valuation of the last cutoff. -/
theorem mixture_conditionalPrice_ge_last (D : Demand) (ν : CutoffLaw) {q : Quantile}
    (hq : q < lastCutoff ν) : D.value (lastCutoff ν) ≤ (mixture D ν).conditionalPrice q := by
  apply (le_div_iff₀ ((mixture_allocation_pos_iff D ν q).2 hq)).2
  change D.value (lastCutoff ν) * (∫ t, (posted D t).allocation q ∂(ν : Measure Quantile)) ≤ _
  rw [← integral_const_mul]
  have hi {v : Quantile → ℝ} (hv : Continuous v) :
      Integrable (fun t : Quantile => if (q : ℝ) < t.val then v t else 0) (ν : Measure Quantile) :=
    (hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      (measurableSet_lt measurable_const measurable_subtype_coe)
  apply integral_mono_ae ((hi (v := fun _ => 1) continuous_const).const_mul _) (hi D.continuousOn.restrict)
  filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Quantile))] with t ht
  by_cases h : q.val < t.val
  · simpa [posted,h] using D.strictAntiOn.antitoneOn t.property (lastCutoff ν).property ((lastCutoff_isGreatest ν).2 ht)
  · simp [h]

/-- The same support as a closed subset of the real quantile line. -/
def cutoffSupport (ν : CutoffLaw) : Set ℝ := Subtype.val '' (ν : Measure Quantile).support

theorem isClosed_cutoffSupport (ν : CutoffLaw) : IsClosed (cutoffSupport ν) :=
  (Measure.isClosed_support.isCompact.image continuous_subtype_val).isClosed

/-- Moving the report through an interval with no intervening cutoff preserves its contract. -/
theorem mixture_eq_on_gap (D : Demand) (ν : CutoffLaw) {x y : ℝ} (hxy : x ≤ y)
    (hg : Disjoint (Ioc x y) (cutoffSupport ν)) :
    (mixture D ν).allocation x = (mixture D ν).allocation y ∧
      (mixture D ν).payment x = (mixture D ν).payment y := by
  have he : ∀ᵐ t ∂(ν : Measure Quantile), x < t.val ↔ y < t.val := by
    filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Quantile))] with t ht
    refine ⟨fun h => ?_, fun h => hxy.trans_lt h⟩
    by_contra! h'
    exact Set.disjoint_left.mp hg ⟨h,h'⟩ ⟨t,ht,rfl⟩
  refine ⟨integral_congr_ae (he.mono fun t h => ?_),integral_congr_ae (he.mono fun t h => ?_)⟩ <;>
    simp only [posted,h]

theorem mixture_locally_constant_off_support (D : Demand) (ν : CutoffLaw) {x : ℝ} (hx : x ∉ cutoffSupport ν) :
    ∀ᶠ y in 𝓝 x, (mixture D ν).allocation y = (mixture D ν).allocation x ∧
      (mixture D ν).payment y = (mixture D ν).payment x := by
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((isClosed_cutoffSupport ν).isOpen_compl.mem_nhds hx)
  filter_upwards [Ioo_mem_nhds ha hb] with y hy
  rcases le_total y x with h | h
  · apply mixture_eq_on_gap D ν h
    exact Set.disjoint_left.mpr fun z hz => hsub ⟨hy.1.trans hz.1,hz.2.trans_lt hb⟩
  · have he := mixture_eq_on_gap D ν h (Set.disjoint_left.mpr fun z hz => hsub ⟨ha.trans hz.1,hz.2.trans_lt hy.2⟩)
    exact ⟨he.1.symm,he.2.symm⟩

end MV
