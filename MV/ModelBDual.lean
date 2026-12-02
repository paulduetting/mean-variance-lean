import MV.DualBounds
import MV.DualComplementarity
import MV.DualPriceCompactness
import MV.DualRegularization
import MV.ValuationDistribution

/-! # Lemma 5: the attained convex dual for Model B

The minimum runs over all measurable bounded prices. A nonincreasing
representative attains it. The equality conditions characterize any
pair of primal and dual optimizers.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

theorem dualBound_congr_ae {u z : ℝ → ℝ} (h : u =ᵐ[quantileMeasure] z) (D : Demand) (s : ℝ) :
    dualBound D s u = dualBound D s z :=
  congrArg (fun M : Quantile → ℝ => ⨆ t, M t) (funext (cutoffScore_congr_ae h D s))

/-- One bounded, measurable and nonincreasing price attains the exact primal value. -/
theorem exists_antitone_dual_optimizer (D : Demand) (s : ℝ) :
    ∃ z, Measurable z ∧ DualPrice D z ∧ Antitone z ∧ dualBound D s z = auxiliaryValue D s := by
  obtain ⟨ρ,hmin⟩ := exists_min_tail_dualBound D s
  let z := tailPrice D ρ
  let B := dualBound D s z
  have hz : DualPrice D z := tailPrice_admissible D ρ
  refine ⟨z,(antitone_tailPrice D ρ).measurable,hz,antitone_tailPrice D ρ,
    le_antisymm ?_ (auxiliaryValue_le_dualBound hz s)⟩
  have hε (ε : ℝ) (he : ε ∈ Ioo (0:ℝ) 1) : (1-ε)*B ≤ auxiliaryValue D s := by
    obtain ⟨u,hu,ha,hb⟩ := exists_approximate_dualPrice D s he
    obtain ⟨σ,hσ⟩ := exists_tailPrice_of_antitone hu ha
    rw [dualBound_congr_ae hσ D s] at hb
    exact (mul_le_mul_of_nonneg_left (hmin σ) (sub_nonneg.mpr he.2.le)).trans hb
  have hc : Continuous (fun ε : ℝ => (1-ε)*B) := (continuous_const.sub continuous_id).mul continuous_const
  have ht : Tendsto (fun ε : ℝ => (1-ε)*B) (𝓝[>] 0) (𝓝 B) := by
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with ε hpos hlt
  exact hε ε ⟨hpos,hlt⟩

/-- Extend a price given on the actual buyer interval for integration with the project's quantile measure. -/
def extendQuantilePrice (z : Quantile → ℝ) (q : ℝ) : ℝ := z (projIcc 0 1 zero_le_one q)

/-- All worst-cutoff scores attainable by measurable prices on the manuscript's interval. -/
def dualBoundValues (D : Demand) (s : ℝ) : Set ℝ :=
  {b | ∃ z : Quantile → ℝ, Measurable z ∧ (∀ q, z q ∈ Icc 0 (D.value 0)) ∧
    dualBound D s (extendQuantilePrice z) = b}

/-- The stated minimum is attained over the full box of measurable prices. -/
theorem modelB_exact_convex_dual (D : Demand) (s : ℝ) : IsLeast (dualBoundValues D s) (auxiliaryValue D s) := by
  obtain ⟨z,hm,hz,_,he⟩ := exists_antitone_dual_optimizer D s
  constructor
  · refine ⟨fun q => z q.val,hm.comp measurable_subtype_coe,hz.bounds,?_⟩
    apply Eq.trans (dualBound_congr_ae (z := z) ?_ D s) he
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
    simp [extendQuantilePrice,projIcc_of_mem _ hq]
  · rintro _ ⟨u,hu,hb,rfl⟩
    exact auxiliaryValue_le_dualBound ⟨(hu.comp continuous_projIcc.measurable).aemeasurable,fun q => hb _⟩ s

/-- Distribution-level statement of Lemma 5, with an attained minimum and maximum. -/
theorem ValuationDistribution.modelB_exact_convex_dual (G : ValuationDistribution) (s : ℝ) :
    IsLeast (dualBoundValues G.demand s) (auxiliaryValue G.demand s) := MV.modelB_exact_convex_dual _ _

def IsDualOptimal (D : Demand) (s : ℝ) (z : ℝ → ℝ) : Prop :=
  DualPrice D z ∧ ∀ u, DualPrice D u → dualBound D s z ≤ dualBound D s u

theorem dual_optimal_iff_value {D : Demand} {z : ℝ → ℝ} (hz : DualPrice D z) (s : ℝ) :
    IsDualOptimal D s z ↔ dualBound D s z = auxiliaryValue D s := by
  constructor
  · intro h
    obtain ⟨u,_,hu,_,he⟩ := exists_antitone_dual_optimizer D s
    exact le_antisymm ((h.2 _ hu).trans_eq he) (auxiliaryValue_le_dualBound hz s)
  · intro he
    exact ⟨hz,fun u hu => he.le.trans (auxiliaryValue_le_dualBound hu s)⟩

/-- Both equality conditions are necessary and sufficient for simultaneous primal and dual optimality. -/
theorem modelB_dual_optimality_iff {D : Demand} {m : Schedule} {z : ℝ → ℝ} (hm : Feasible D m)
    (ν : CutoffLaw) (hν : m.AgreesAE (mixture D ν)) (hz : DualPrice D z) (s : ℝ) :
    IsAuxiliaryOptimal D s m ∧ IsDualOptimal D s z ↔ MatchesOnTrade m z ∧ CutoffsMaximize D s z ν := by
  rw [← primal_dual_value_eq_iff hm ν hν hz s, dual_optimal_iff_value hz s]
  constructor
  · rintro ⟨h,he⟩
    exact h.value_eq.symm.trans he.symm
  · intro he
    have hv : dualBound D s z = auxiliaryValue D s :=
      le_antisymm (he.symm.le.trans (hm.auxiliary_le_value s)) (auxiliaryValue_le_dualBound hz s)
    exact ⟨⟨hm,fun n hn => (hn.auxiliary_le_value s).trans_eq (he.trans hv).symm⟩,hv⟩

/-- Each primal optimizer admits a measurable dual representative matching at every positive-allocation report. -/
theorem exists_pointwise_matching_dual {D : Demand} {m : Schedule} {s : ℝ} (hm : IsAuxiliaryOptimal D s m) :
    ∃ u, Measurable u ∧ IsDualOptimal D s u ∧ ∀ q : Quantile, 0 < m.allocation q → u q = m.conditionalPrice q := by
  obtain ⟨z,hz,hb,_,he⟩ := exists_antitone_dual_optimizer D s
  have hmatch := ((primal_dual_value_eq_iff hm.1 hm.1.cutoffLaw hm.1.cutoffLaw_represents hb s).1
    (hm.value_eq.symm.trans he.symm)).1
  let clip := projIcc (0:ℝ) 1 zero_le_one
  let x q := m.allocation (clip q).val
  let r q := m.conditionalPrice (clip q).val
  have hx : Antitone x := fun a b hab =>
    hm.1.allocation_antitoneOn (clip a).property (clip b).property (monotone_projIcc zero_le_one hab)
  have hr : Antitone r := fun a b hab =>
    hm.1.conditionalPrice_antitoneOn (clip a).property (clip b).property (monotone_projIcc zero_le_one hab)
  let u q := if 0 < x q then r q else z q
  have hu : Measurable u := hr.measurable.ite (measurableSet_lt measurable_const hx.measurable) hz
  have hbox : DualPrice D u := ⟨hu.aemeasurable,fun q => by
    dsimp only [u]
    split
    · exact hm.1.conditionalPrice_mem (clip q)
    · exact hb.bounds q⟩
  have hae : u =ᵐ[quantileMeasure] z := by
    filter_upwards [hmatch,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q h hq
    simp only [u,x,r,clip,projIcc_of_mem _ hq]
    split_ifs with hp
    · exact (h hp).symm
    · rfl
  refine ⟨u,hu,(dual_optimal_iff_value hbox s).2 ((dualBound_congr_ae hae D s).trans he),fun q hq => ?_⟩
  simp [u,x,r,clip,projIcc_of_mem _ q.property,hq]

/-- The null-set qualification is necessary even at the highest valuation, where service is certain. -/
theorem exists_optimal_price_disagreeing_at_top (D : Demand) {s : ℝ} (hs : 0 < s) :
    ∃ m z, IsAuxiliaryOptimal D s m ∧ Measurable z ∧ IsDualOptimal D s z ∧
      m.allocation 0 = 1 ∧ z 0 ≠ m.conditionalPrice 0 := by
  classical
  obtain ⟨m,hm⟩ := auxiliary_optimizer_exists D s
  obtain ⟨z,hz,hb,_,he⟩ := exists_antitone_dual_optimizer D s
  let a := if m.conditionalPrice 0 = 0 then D.value 0 else 0
  have ha : a ∈ Icc 0 (D.value 0) := by dsimp [a]; split <;> simp [D.top_pos.le]
  have hne : a ≠ m.conditionalPrice 0 := by
    dsimp [a]
    split <;> rename_i h
    · simpa [h] using D.top_pos.ne'
    · exact Ne.symm h
  let u q := if q = 0 then a else z q
  have hu : Measurable u := measurable_const.ite (measurableSet_singleton (0 : ℝ)) hz
  have hbox : DualPrice D u := ⟨hu.aemeasurable,fun q => by dsimp [u]; split <;> first | exact ha | exact hb.bounds q⟩
  have hae : u =ᵐ[quantileMeasure] z := by
    filter_upwards [(volume.restrict (Icc (0:ℝ) 1)).ae_ne 0] with q hq
    simp [u,hq]
  exact ⟨m,u,hm,hu,(dual_optimal_iff_value hbox s).2 ((dualBound_congr_ae hae D s).trans he),
    hm.top_allocation hs,by simpa [u] using hne⟩

end MV
