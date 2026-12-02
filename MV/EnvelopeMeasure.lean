import MV.EnvelopeSlope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Support

/-! # The slope-increment measure on the half-open quantile domain

The slope diverges at one. Its measure is locally finite on [0,1) and
has the exact interval masses h(b)-h(a). The open endpoint carries no atom.
-/

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace MV
namespace Demand
variable (D : Demand)

theorem envelopeSlope_monotone_before_one : MonotoneOn D.envelopeSlope (Iio 1) := by
  intro x hx y hy hxy
  by_cases ha : y ≤ D.monopolyQuantile.val
  · rw [D.envelopeSlope_initial ha,D.envelopeSlope_initial (hxy.trans ha)]
  by_cases hxa : x ≤ D.monopolyQuantile.val
  · rw [D.envelopeSlope_initial hxa]
    exact (D.envelopeSlope_strict_after_monopoly ⟨lt_of_not_ge ha,hy⟩).le
  exact D.envelopeSlope_monotone ⟨D.monopolyQuantile_mem_Ioo.1.trans (lt_of_not_ge hxa),hx⟩
    ⟨D.monopolyQuantile_mem_Ioo.1.trans (lt_of_not_ge ha),hy⟩ hxy

theorem envelopeSlope_pos {x : ℝ} (hx : x < 1) : 0 < D.envelopeSlope x := by
  by_cases ha : x ≤ D.monopolyQuantile.val
  · rw [D.envelopeSlope_initial ha]; exact D.initialSlope_pos
  exact D.initialSlope_pos.trans (D.envelopeSlope_strict_after_monopoly ⟨lt_of_not_ge ha,hx⟩)

theorem envelopeSlope_lipschitz_before_one : LocallyLipschitzOn (Iio 1) D.envelopeSlope := by
  intro x hx
  by_cases ha : x < D.monopolyQuantile.val
  · refine ⟨0,Iio D.monopolyQuantile.val,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha),?_⟩
    intro r hr s hs
    rw [D.envelopeSlope_initial (le_of_lt hr),D.envelopeSlope_initial (le_of_lt hs),edist_self]
    exact zero_le _
  · have hI : x ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans_le (le_of_not_gt ha),hx⟩
    obtain ⟨K,U,hU,hK⟩ := D.envelopeSlope_locallyLipschitz hI
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds ((isOpen_Ioo.nhdsWithin_eq hI) ▸ hU),hK⟩

theorem hasDerivAt_envelope_before_one {x : ℝ} (hx : x < 1) :
    HasDerivAt D.reciprocalEnvelope (D.envelopeSlope x) x := by
  rcases lt_or_ge x D.monopolyQuantile.val with ha | ha
  · have he : D.reciprocalEnvelope =ᶠ[𝓝 x] (fun y => D.initialSlope*y) := by
      filter_upwards [Iio_mem_nhds ha] with y hy using D.reciprocalEnvelope_initial (le_of_lt hy)
    exact ((((hasDerivAt_id x).const_mul D.initialSlope).congr_of_eventuallyEq he).differentiableAt).hasDerivAt
  · exact D.envelopeSlope_hasDeriv ⟨D.monopolyQuantile_mem_Ioo.1.trans_le ha,hx⟩

theorem reciprocalEnvelope_contDiff : ContDiffOn ℝ 1 D.reciprocalEnvelope (Iio 1) := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Iio).2
  exact ⟨fun _ hx => (D.hasDerivAt_envelope_before_one hx).differentiableAt.differentiableWithinAt,
    by simp,contDiffOn_zero.mpr D.envelopeSlope_lipschitz_before_one.continuousOn⟩

theorem reciprocalEnvelope_monotone : MonotoneOn D.reciprocalEnvelope (Iio 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iio _) D.reciprocalEnvelope_contDiff.continuousOn
  · exact (D.reciprocalEnvelope_contDiff.differentiableOn (by norm_num)).mono interior_subset
  · intro x hx
    exact (D.envelopeSlope_pos (show x ∈ Iio (1:ℝ) from interior_subset hx)).le

theorem envelopeSlope_absolutelyContinuous {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    AbsolutelyContinuousOnInterval D.envelopeSlope a b := by
  have hsub : uIcc a b ⊆ Iio (1:ℝ) := fun _ hx => hx.2.trans_lt (max_lt ha hb)
  obtain ⟨_,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc
    (D.envelopeSlope_lipschitz_before_one.mono hsub)
  exact hK.absolutelyContinuousOnInterval

theorem reciprocalEnvelope_absolutelyContinuous {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    AbsolutelyContinuousOnInterval D.reciprocalEnvelope a b := by
  have hsub : uIcc a b ⊆ Iio (1:ℝ) := fun _ hx => hx.2.trans_lt (max_lt ha hb)
  obtain ⟨_,hK⟩ := (D.reciprocalEnvelope_contDiff.mono hsub).exists_lipschitzOnWith (by norm_num)
    (convex_uIcc _ _) isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

def slopeDensity : ℝ → ℝ≥0∞ := (Ioo (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (deriv D.envelopeSlope x))

def slopeMeasure : Measure ℝ := volume.withDensity D.slopeDensity

theorem slopeDensity_measurable : Measurable D.slopeDensity :=
  ((measurable_deriv _).ennreal_ofReal).indicator measurableSet_Ioo

theorem slope_deriv_nonneg {x : ℝ} (hx : x < 1) : 0 ≤ deriv D.envelopeSlope x := by
  rw [← derivWithin_of_mem_nhds (isOpen_Iio.mem_nhds hx)]
  exact D.envelopeSlope_monotone_before_one.derivWithin_nonneg

theorem slopeMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    D.slopeMeasure (Ioc a b) = ENNReal.ofReal (D.envelopeSlope b-D.envelopeSlope a) := by
  have hac := D.envelopeSlope_absolutelyContinuous (hab.trans_lt hb) hb
  rw [slopeMeasure,withDensity_apply _ measurableSet_Ioc,← hac.integral_deriv_eq_sub,
    intervalIntegral.integral_of_le hab,ofReal_integral_eq_lintegral_ofReal hac.intervalIntegrable_deriv.1]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact indicator_of_mem (show x ∈ Ioo (0:ℝ) 1 from ⟨ha.trans_lt hx.1,hx.2.trans_lt hb⟩) _
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact D.slope_deriv_nonneg (hx.2.trans_lt hb)

theorem slopeMeasure_ae_contact : ∀ᵐ x ∂D.slopeMeasure,
    x ∈ Ioo (0:ℝ) 1 ∧ D.reciprocalEnvelope x = D.reciprocalObstacle x := by
  apply (ae_withDensity_iff D.slopeDensity_measurable).mpr
  apply ae_of_all
  intro x hx
  by_cases hi : x ∈ Ioo (0:ℝ) 1
  · refine ⟨hi,(D.reciprocalEnvelope_isMinorant.2 x ⟨hi.1.le,hi.2⟩).eq_of_not_lt ?_⟩
    intro hg
    have hz : deriv D.envelopeSlope x = 0 :=
      (D.envelopeSlope_locally_constant hi hg).deriv_eq.trans (deriv_const _ _)
    exact hx (by simp [slopeDensity,hi,hz])
  · exact False.elim (hx (by simp [slopeDensity,hi]))

/-- On the interior the topological support is contained in the contact set. -/
theorem slopeMeasure_support_contact {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hs : x ∈ D.slopeMeasure.support) :
    D.reciprocalEnvelope x = D.reciprocalObstacle x := by
  apply (D.reciprocalEnvelope_isMinorant.2 x ⟨hx.1.le,hx.2⟩).eq_of_not_lt
  intro hg
  have hn := (D.reciprocalEnvelope_continuousInterior.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually_lt
    (D.reciprocalObstacle_smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx)) hg
  have hz : D.slopeMeasure {y | D.reciprocalEnvelope y < D.reciprocalObstacle y} = 0 := by
    have h : ∀ᵐ y ∂D.slopeMeasure, ¬ D.reciprocalEnvelope y < D.reciprocalObstacle y :=
      D.slopeMeasure_ae_contact.mono fun _ hy => hy.2.not_lt
    simpa only [not_not] using ae_iff.mp h
  exact ((Measure.mem_support_iff_forall x).mp hs _ hn).ne' hz

/-- Any open connected part of the strict gap has a single affine formula.
This applies in particular to each connected component of the open gap. -/
theorem reciprocalEnvelope_affine_on_gap {U : Set ℝ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hs : ∀ x ∈ U, x ∈ Ioo (0:ℝ) 1 ∧ D.reciprocalEnvelope x < D.reciprocalObstacle x)
    {z : ℝ} (hz : z ∈ U) :
    EqOn D.reciprocalEnvelope (fun x => D.envelopeSlope z*(x-z)+D.reciprocalEnvelope z) U := by
  have hd {x : ℝ} (hx : x ∈ U) : HasDerivAt D.envelopeSlope 0 x :=
    (hasDerivAt_const _ _).congr_of_eventuallyEq (D.envelopeSlope_locally_constant (hs _ hx).1 (hs _ hx).2)
  have hflat : EqOn D.envelopeSlope (fun _ => D.envelopeSlope z) U :=
    ho.eqOn_of_deriv_eq hc (fun _ h => (hd h).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) (fun x h => (hd h).deriv.trans (deriv_const x _).symm) hz rfl
  have hlin (x : ℝ) : HasDerivAt (fun y => D.envelopeSlope z*(y-z)+D.reciprocalEnvelope z) (D.envelopeSlope z) x := by
    simpa using ((((hasDerivAt_id x).sub_const z).const_mul (D.envelopeSlope z)).add_const (D.reciprocalEnvelope z))
  apply ho.eqOn_of_deriv_eq hc (fun _ h => (D.envelopeSlope_hasDeriv (hs _ h).1).differentiableAt.differentiableWithinAt)
    (fun x _ => (hlin x).differentiableAt.differentiableWithinAt) (fun x h => (hflat h).trans (hlin x).deriv.symm) hz
  simp

end Demand
end MV
