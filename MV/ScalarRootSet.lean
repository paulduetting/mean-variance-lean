import MV.ScalarEnvelope
import MV.ValuationDistribution

/-! # Lemmas 3 and 4 from the Section 2 valuation distribution -/

noncomputable section
open Set Filter MeasureTheory Topology

namespace MV
namespace Demand
variable (D : Demand)

def scalarRoots (lam : ℝ) := {b ∈ Ioo D.monopolyQuantile.val 1 | D.modelAScalar b = 1/(2*lam)}

theorem scalarRoots_compact_nonempty {lam : ℝ} (hl : 0 < lam) :
    IsCompact (D.scalarRoots lam) ∧ (D.scalarRoots lam).Nonempty := by
  let v := 1/(2*lam)
  have hv : 0 < v := one_div_pos.mpr (mul_pos (by norm_num) hl)
  have hI : ∀ᶠ x in 𝓝[>] D.monopolyQuantile.val, x ∈ Ioo D.monopolyQuantile.val 1 :=
    Ioo_mem_nhdsGT D.monopolyQuantile_mem_Ioo.2
  have hI' : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo D.monopolyQuantile.val 1 := Ioo_mem_nhdsLT D.monopolyQuantile_mem_Ioo.2
  obtain ⟨a,ha,hva⟩ := (hI.and (D.modelAScalar_at_monopoly.eventually (eventually_gt_atTop v))).exists
  obtain ⟨b,hb,hbv⟩ := (hI'.and (D.modelAScalar_at_one.eventually (Iio_mem_nhds hv))).exists
  have hab : a ≤ b := le_of_not_gt fun h => (hbv.trans hva).not_ge (D.modelAScalar_antitone hb ha h.le)
  have hdom : Icc a b ⊆ Ioo D.monopolyQuantile.val 1 := fun _ h => ⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩
  have hset : D.scalarRoots lam = {x ∈ Icc a b | D.modelAScalar x = v} := by
    ext x
    constructor
    · rintro ⟨hx,he⟩
      have hlo : a ≤ x := le_of_not_gt fun h => hva.not_ge
        ((D.modelAScalar_antitone hx ha h.le).trans_eq he)
      have hhi : x ≤ b := le_of_not_gt fun h => hbv.not_ge
        (he.symm.le.trans (D.modelAScalar_antitone hb hx h.le))
      exact ⟨⟨hlo,hhi⟩,he⟩
    · rintro ⟨hx,he⟩
      exact ⟨hdom hx,he⟩
  rw [hset]
  refine ⟨isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq (D.modelAScalar_continuous.mono hdom)
    continuousOn_const) (fun _ h => h.1),?_⟩
  obtain ⟨b',hb',he⟩ := intermediate_value_Icc' hab (D.modelAScalar_continuous.mono hdom)
    (show v ∈ Icc (D.modelAScalar b) (D.modelAScalar a) from ⟨hbv.le,hva.le⟩)
  exact ⟨b',hb',he⟩

/-- The smallest and largest roots may coincide. The smallest one is used in Theorem 1. -/
theorem scalarRoots_interval {lam : ℝ} (hl : 0 < lam) :
    let S := D.scalarRoots lam
    sInf S ∈ S ∧ sSup S ∈ S ∧ sInf S ≤ sSup S ∧ S = Icc (sInf S) (sSup S) := by
  obtain ⟨hc,hn⟩ := D.scalarRoots_compact_nonempty hl
  let S := D.scalarRoots lam
  obtain ⟨ha,hmin⟩ := hc.isLeast_sInf hn
  obtain ⟨hb,hmax⟩ := hc.isGreatest_sSup hn
  have ha' : sInf S ∈ D.scalarRoots lam := ha
  have hb' : sSup S ∈ D.scalarRoots lam := hb
  refine ⟨ha,hb,hmin hb,Set.Subset.antisymm (fun _ hz => ⟨hmin hz,hmax hz⟩) ?_⟩
  intro x hx
  have hi : x ∈ Ioo D.monopolyQuantile.val 1 := ⟨ha'.1.1.trans_le hx.1,hx.2.trans_lt hb'.1.2⟩
  exact ⟨hi,le_antisymm ((D.modelAScalar_antitone ha'.1 hi hx.1).trans_eq ha'.2)
    (hb'.2 ▸ D.modelAScalar_antitone hi hb'.1 hx.2)⟩

theorem slope_lt_at_smallest_root {lam : ℝ} (hl : 0 < lam) {q : ℝ} (hq : q < sInf (D.scalarRoots lam)) :
    D.envelopeSlope q < D.envelopeSlope (sInf (D.scalarRoots lam)) := by
  obtain ⟨hc,hn⟩ := D.scalarRoots_compact_nonempty hl
  obtain ⟨ha,hmin⟩ := hc.isLeast_sInf hn
  have hi : sInf (D.scalarRoots lam) ∈ D.scalarRoots lam := ha
  by_cases hq' : q ≤ D.monopolyQuantile.val
  · rw [D.envelopeSlope_initial hq']
    exact D.envelopeSlope_strict_after_monopoly hi.1
  have hqi : q ∈ Ioo D.monopolyQuantile.val 1 := ⟨lt_of_not_ge hq',hq.trans hi.1.2⟩
  refine lt_of_le_of_ne (D.envelopeSlope_monotone_before_one hqi.2 hi.1.2 hq.le) ?_
  intro he
  have hval := (D.modelAScalar_compare hqi hi.1 hq.le).2.mpr he.symm
  exact hq.not_ge (hmin (show q ∈ D.scalarRoots lam from ⟨hqi,hval.symm.trans hi.2⟩))

theorem smallest_root_contact {lam : ℝ} (hl : 0 < lam) :
    D.reciprocalEnvelope (sInf (D.scalarRoots lam)) = D.reciprocalObstacle (sInf (D.scalarRoots lam)) := by
  let a := sInf (D.scalarRoots lam)
  have ha : a ∈ D.scalarRoots lam := (D.scalarRoots_interval hl).1
  have hi : a ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans ha.1.1,ha.1.2⟩
  apply (D.reciprocalEnvelope_isMinorant.2 a ⟨hi.1.le,hi.2⟩).eq_of_not_lt
  intro hg
  have hloc := D.envelopeSlope_locally_constant hi hg
  obtain ⟨q,hq,he⟩ := ((show ∀ᶠ q in 𝓝[<] a, q<a from self_mem_nhdsWithin).and
    (hloc.filter_mono nhdsWithin_le_nhds)).exists
  exact (D.slope_lt_at_smallest_root hl hq).ne he

def reciprocalGap := {x ∈ Ioo (0:ℝ) 1 | D.reciprocalEnvelope x < D.reciprocalObstacle x}

theorem reciprocalGap_open : IsOpen D.reciprocalGap := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hU := isOpen_Ioo.mem_nhds hx.1
  exact inter_mem hU ((D.reciprocalEnvelope_continuousInterior.continuousAt hU).eventually_lt
    (D.reciprocalObstacle_smooth.continuousOn.continuousAt hU) hx.2)

theorem reciprocalGap_component {z : ℝ} (hz : z ∈ D.reciprocalGap) :
    EqOn D.reciprocalEnvelope (fun x => D.envelopeSlope z*(x-z)+D.reciprocalEnvelope z)
      (connectedComponentIn D.reciprocalGap z) :=
  D.reciprocalEnvelope_affine_on_gap D.reciprocalGap_open.connectedComponentIn isPreconnected_connectedComponentIn
    (fun _ hx => connectedComponentIn_subset D.reciprocalGap z hx) (mem_connectedComponentIn hz)

end Demand

/-- Lemma 3, including the greatest-minorant property, affine gap components,
interior support, slope regularity, and both endpoint limits. -/
structure ReciprocalEnvelopeGeometry (D : Demand) : Prop where
  minorant : D.IsReciprocalMinorant D.reciprocalEnvelope
  greatest : ∀ g, D.IsReciprocalMinorant g → ∀ x ∈ Ico (0:ℝ) 1, g x ≤ D.reciprocalEnvelope x
  lower : ∀ x ∈ Ico (0:ℝ) 1, D.initialSlope*x ≤ D.reciprocalEnvelope x
  anchor : D.reciprocalEnvelope 0 = 0
  initial : ∀ x ∈ Icc (0:ℝ) D.monopolyQuantile.val, D.reciprocalEnvelope x=D.initialSlope*x
  affine_gap : ∀ z ∈ D.reciprocalGap, EqOn D.reciprocalEnvelope
    (fun x => D.envelopeSlope z*(x-z)+D.reciprocalEnvelope z) (connectedComponentIn D.reciprocalGap z)
  derivative : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt D.reciprocalEnvelope (D.envelopeSlope x) x
  slope_continuous : ContinuousOn D.envelopeSlope (Ioo 0 1)
  slope_lipschitz : LocallyLipschitzOn (Ioo 0 1) D.envelopeSlope
  slope_monotone : MonotoneOn D.envelopeSlope (Ico 0 1)
  slope_initial : ∀ x ∈ Icc (0:ℝ) D.monopolyQuantile.val, D.envelopeSlope x = D.initialSlope
  slope_strict : ∀ x ∈ Ioo D.monopolyQuantile.val 1, D.initialSlope < D.envelopeSlope x
  interval_mass : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 → D.slopeMeasure (Ioc a b) =
    ENNReal.ofReal (D.envelopeSlope b-D.envelopeSlope a)
  support_contact : ∀ x ∈ Ioo (0:ℝ) 1, x ∈ D.slopeMeasure.support → D.reciprocalEnvelope x=D.reciprocalObstacle x
  tangent_contact : ∀ x ∈ Ioo (0:ℝ) 1, D.reciprocalEnvelope x=D.reciprocalObstacle x →
    D.envelopeSlope x=deriv D.reciprocalObstacle x
  envelope_limit : Tendsto D.reciprocalEnvelope (𝓝[<] (1:ℝ)) atTop
  slope_limit : Tendsto D.envelopeSlope (𝓝[<] (1:ℝ)) atTop

theorem ValuationDistribution.reciprocal_envelope_geometry (G : ValuationDistribution) : ReciprocalEnvelopeGeometry G.demand := by
  let D := G.demand
  exact ⟨D.reciprocalEnvelope_isMinorant,fun _ hg _ hx => D.minorant_le_envelope hg hx,fun _ hx => D.initialLine_le hx,
    D.reciprocalEnvelope_zero,fun _ hx => D.reciprocalEnvelope_initial hx.2,fun _ h => D.reciprocalGap_component h,
    fun _ h => D.envelopeSlope_hasDeriv h,D.envelopeSlope_locallyLipschitz.continuousOn,D.envelopeSlope_locallyLipschitz,
    D.envelopeSlope_monotone_before_one.mono (fun _ h => h.2),fun _ h => D.envelopeSlope_initial h.2,
    fun _ h => D.envelopeSlope_strict_after_monopoly h,fun _ _ ha hab hb => D.slopeMeasure_Ioc ha hab hb,
    fun _ h hs => D.slopeMeasure_support_contact h hs,fun _ h he => (D.reciprocalEnvelope_deriv_contact h he).deriv,
    D.reciprocalEnvelope_at_one,D.envelopeSlope_at_one⟩

/-- Lemma 4 uses the actual Stieltjes primitive and the whole root interval. -/
structure ScalarEquation (D : Demand) (lam : ℝ) : Prop where
  initial : ∀ x ∈ Icc (0:ℝ) D.monopolyQuantile.val, D.slopePrimitive x=0
  positive : ∀ x ∈ Ioo D.monopolyQuantile.val 1, 0<D.slopePrimitive x
  monotone : MonotoneOn D.slopePrimitive (Ico 0 1)
  absolutely_continuous : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 → AbsolutelyContinuousOnInterval D.slopePrimitive a b
  stieltjes : ∀ q ∈ Ico (0:ℝ) 1, D.slopePrimitive q = ∫ t in Ioc 0 q, D.reciprocalEnvelope t ∂D.slopeMeasure
  contact_integral : ∀ q ∈ Ico (0:ℝ) 1, D.slopePrimitive q = ∫ t in Ioc 0 q, D.reciprocalObstacle t ∂D.slopeMeasure
  parts : ∀ q ∈ Ico (0:ℝ) 1, D.slopePrimitive q = D.reciprocalEnvelope q*D.envelopeSlope q-∫ t in 0..q, (D.envelopeSlope t)^2
  derivative : ∀ᵐ q : ℝ, q ∈ Ioo (0:ℝ) 1 → HasDerivAt D.slopePrimitive (D.reciprocalEnvelope q*deriv D.envelopeSlope q) q
  continuous : ContinuousOn D.modelAScalar (Ioo D.monopolyQuantile.val 1)
  antitone : AntitoneOn D.modelAScalar (Ioo D.monopolyQuantile.val 1)
  same_value : ∀ a ∈ Ioo D.monopolyQuantile.val 1, ∀ b ∈ Ioo D.monopolyQuantile.val 1, a ≤ b →
    (D.modelAScalar b=D.modelAScalar a ↔ D.envelopeSlope b=D.envelopeSlope a)
  left_limit : Tendsto D.modelAScalar (𝓝[>] D.monopolyQuantile.val) atTop
  right_limit : Tendsto D.modelAScalar (𝓝[<] (1:ℝ)) (𝓝 0)
  roots_compact_nonempty : IsCompact (D.scalarRoots lam) ∧ (D.scalarRoots lam).Nonempty
  root_interval : let S := D.scalarRoots lam
    sInf S ∈ S ∧ sSup S ∈ S ∧ sInf S ≤ sSup S ∧ S = Icc (sInf S) (sSup S)
  first_contact : D.reciprocalEnvelope (sInf (D.scalarRoots lam)) = D.reciprocalObstacle (sInf (D.scalarRoots lam))
  earlier_slope : ∀ q ∈ Ico 0 (sInf (D.scalarRoots lam)), D.envelopeSlope q < D.envelopeSlope (sInf (D.scalarRoots lam))

theorem ValuationDistribution.modelA_scalar_equation (G : ValuationDistribution) {lam : ℝ} (hl : 0 < lam) :
    ScalarEquation G.demand lam := by
  let D := G.demand
  exact ⟨fun _ h => D.slopePrimitive_initial h,fun _ h => D.slopePrimitive_pos h,D.slopePrimitive_monotone,
    fun _ _ ha hab hb => D.slopePrimitive_absolutelyContinuous ha hab hb,fun _ h => D.slopePrimitive_stieltjes h,
    fun _ h => D.slopePrimitive_contact h,fun _ h => D.slopePrimitive_parts h.2,D.slopePrimitive_ae_deriv,
    D.modelAScalar_continuous,D.modelAScalar_antitone,fun _ ha _ hb hab => (D.modelAScalar_compare ha hb hab).2,
    D.modelAScalar_at_monopoly,D.modelAScalar_at_one,D.scalarRoots_compact_nonempty hl,D.scalarRoots_interval hl,
    D.smallest_root_contact hl,fun _ h => D.slope_lt_at_smallest_root hl h.2⟩

end MV
