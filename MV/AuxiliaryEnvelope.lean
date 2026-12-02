import MV.AuxiliaryUniqueness
import Mathlib.Topology.Maps.Proper.Basic

/-! # Continuous optimal means and the derivative of the auxiliary value

The epigraph of the contingent second moment gives a closed optimizer graph.
Compactness and uniqueness make the optimal cutoff law weakly continuous
at positive benchmarks. Secants of the auxiliary value lie between the
two supporting slopes at their endpoints.
-/

noncomputable section
open Set Filter MeasureTheory Topology

namespace MV

/-- A canonical auxiliary optimizer. On positive benchmarks its law is uniquely determined. -/
def Demand.auxiliaryLaw (D : Demand) (s : ℝ) : CutoffLaw :=
  (auxiliary_optimizer_exists D s).choose_spec.1.cutoffLaw

theorem Demand.auxiliaryLaw_optimal (D : Demand) (s : ℝ) :
    IsAuxiliaryOptimal D s (mixture D (D.auxiliaryLaw s)) :=
  (auxiliary_optimizer_exists D s).choose_spec.canonical

def Demand.auxiliaryMean (D : Demand) (s : ℝ) : ℝ :=
  ((mixture D (D.auxiliaryLaw s)).moments .onAllocation).mean

theorem IsAuxiliaryOptimal.mean_eq {D : Demand} {s : ℝ} (hs : 0 < s) {m : Schedule}
    (hm : IsAuxiliaryOptimal D s m) : (m.moments .onAllocation).mean = D.auxiliaryMean s :=
  congrArg Moments.mean ((auxiliary_optimizers_agreeAE hs hm (D.auxiliaryLaw_optimal s)).moments _)

theorem continuous_mixture_mean (D : Demand) :
    Continuous (fun ν : CutoffLaw => ((mixture D ν).moments .onAllocation).mean) := by
  let R : C(Quantile, ℝ) := ⟨fun t => D.revenue t,D.continuousOn_revenue.restrict⟩
  simpa only [mixture_mean] using ProbabilityMeasure.continuous_integral_continuousMap R

/-- The joint optimizer graph is closed even when the auxiliary problem has ties. -/
theorem isClosed_auxiliary_optimizer_graph (D : Demand) :
    IsClosed {p : ℝ × CutoffLaw | IsAuxiliaryOptimal D p.1 (mixture D p.2)} := by
  let f (p : ℝ × CutoffLaw) := (p.2, 2*p.1*((mixture D p.2).moments .onAllocation).mean - auxiliaryValue D p.1)
  have hc : Continuous f := continuous_snd.prodMk (((continuous_const.mul continuous_fst).mul
    ((continuous_mixture_mean D).comp continuous_snd)).sub ((continuous_auxiliaryValue D).comp continuous_fst))
  convert (lowerSemicontinuous_contingent_second D).isClosed_epigraph.preimage hc using 1
  ext p
  change IsAuxiliaryOptimal D p.1 (mixture D p.2) ↔ ((mixture D p.2).moments .onAllocation).second ≤
    2*p.1*((mixture D p.2).moments .onAllocation).mean - auxiliaryValue D p.1
  constructor
  · intro hm
    rw [hm.value_eq, Moments.auxiliary]; linarith
  · intro hh
    refine ⟨mixture_feasible _ _,fun m hm => (hm.auxiliary_le_value _).trans ?_⟩
    unfold Moments.auxiliary
    linarith only [hh]

/-- Weak continuity of the entire optimal cutoff law for positive benchmarks. -/
theorem Demand.continuousOn_auxiliaryLaw (D : Demand) :
    ContinuousOn D.auxiliaryLaw (Ioi (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_isClosed]
  intro C hC
  let T := {p : Ioi (0 : ℝ) × CutoffLaw | IsAuxiliaryOptimal D p.1.1 (mixture D p.2)} ∩ (Prod.snd ⁻¹' C)
  have hT : IsClosed T := ((isClosed_auxiliary_optimizer_graph D).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).inter (hC.preimage continuous_snd)
  convert isClosedMap_fst_of_compactSpace T hT using 1
  ext s
  constructor
  · intro h
    exact ⟨(s,D.auxiliaryLaw s),⟨D.auxiliaryLaw_optimal s,h⟩,rfl⟩
  · rintro ⟨⟨t,ν⟩,⟨ho,hν⟩,rfl⟩
    change D.auxiliaryLaw t ∈ C
    exact auxiliary_cutoffLaw_unique t.property ho (D.auxiliaryLaw_optimal t) ▸ hν

theorem Demand.continuousOn_auxiliaryMean (D : Demand) :
    ContinuousOn D.auxiliaryMean (Ioi (0 : ℝ)) :=
  (continuous_mixture_mean D).comp_continuousOn D.continuousOn_auxiliaryLaw

theorem Demand.auxiliaryMean_monotone (D : Demand) : Monotone D.auxiliaryMean := by
  intro s t hst
  rcases hst.eq_or_lt with rfl | h
  · exact le_rfl
  · exact auxiliary_mean_mono h (D.auxiliaryLaw_optimal s) (D.auxiliaryLaw_optimal t)

/-- The slope supplied by any selected optimizer is a global supporting slope for the auxiliary value. -/
theorem auxiliaryValue_support (D : Demand) (s t : ℝ) :
    auxiliaryValue D s + 2*D.auxiliaryMean s*(t-s) ≤ auxiliaryValue D t := by
  let m := mixture D (D.auxiliaryLaw s)
  have h := (D.auxiliaryLaw_optimal s).1.auxiliary_le_value t
  rw [(D.auxiliaryLaw_optimal s).value_eq]
  change (m.moments .onAllocation).auxiliary s + 2*(m.moments .onAllocation).mean*(t-s) ≤ _
  unfold Moments.auxiliary at h ⊢
  linarith only [h]

private theorem secant_bounds (D : Demand) {s t : ℝ} (hst : t ≠ s) :
    min (2*D.auxiliaryMean s) (2*D.auxiliaryMean t) ≤ slope (auxiliaryValue D) s t ∧
    slope (auxiliaryValue D) s t ≤ max (2*D.auxiliaryMean s) (2*D.auxiliaryMean t) := by
  have hl := auxiliaryValue_support D s t
  have hu := auxiliaryValue_support D t s
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hst with h | h
  · refine ⟨(min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr ?_),
      ((div_le_iff_of_neg (sub_neg.mpr h)).mpr ?_).trans (le_max_left _ _)⟩ <;> linarith only [hl,hu]
  · refine ⟨(min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr ?_),
      ((div_le_iff₀ (sub_pos.mpr h)).mpr ?_).trans (le_max_right _ _)⟩ <;> linarith only [hl,hu]

/-- The derivative formula in Theorem 2 holds at every positive benchmark. -/
theorem hasDerivAt_auxiliaryValue (D : Demand) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (auxiliaryValue D) (2*D.auxiliaryMean s) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc := ((D.continuousOn_auxiliaryMean s hs).continuousAt (Ioi_mem_nhds hs)).tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).mul hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_const_nhds (x := 2*D.auxiliaryMean s)).min ht)
    (by simpa using (tendsto_const_nhds (x := 2*D.auxiliaryMean s)).max ht)
  · filter_upwards [self_mem_nhdsWithin] with t h
    exact (secant_bounds D h).1
  · filter_upwards [self_mem_nhdsWithin] with t h
    exact (secant_bounds D h).2

end MV
