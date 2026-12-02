import MV.EnvelopeMeasure

/-! # The Stieltjes integral J and its exact increments -/

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace MV
namespace Demand
variable (D : Demand)

/-- The density form of the Stieltjes primitive. The measure representation
and the integration-by-parts formula are proved below. -/
def slopePrimitive (q : ℝ) : ℝ := ∫ t in 0..q, D.reciprocalEnvelope t * deriv D.envelopeSlope t

theorem primitive_integrable {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    IntervalIntegrable (fun t => D.reciprocalEnvelope t * deriv D.envelopeSlope t) volume a b :=
  (D.envelopeSlope_absolutelyContinuous ha hb).intervalIntegrable_deriv.continuousOn_mul
    (D.reciprocalEnvelope_absolutelyContinuous ha hb).continuousOn

theorem slopePrimitive_stieltjes {q : ℝ} (hq : q ∈ Ico (0:ℝ) 1) :
    D.slopePrimitive q = ∫ t in Ioc 0 q, D.reciprocalEnvelope t ∂D.slopeMeasure := by
  rw [slopePrimitive,intervalIntegral.integral_of_le hq.1,slopeMeasure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ D.slopeDensity_measurable.aemeasurable _ _ measurableSet_Ioc]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hi : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt hq.2⟩
    simp [slopeDensity,hi,ENNReal.toReal_ofReal (D.slope_deriv_nonneg hi.2),mul_comm]
  · exact ae_of_all _ fun t => by
      by_cases h : t ∈ Ioo (0:ℝ) 1 <;> simp [slopeDensity,h]

theorem slopePrimitive_contact {q : ℝ} (hq : q ∈ Ico (0:ℝ) 1) :
    D.slopePrimitive q = ∫ t in Ioc 0 q, D.reciprocalObstacle t ∂D.slopeMeasure :=
  (D.slopePrimitive_stieltjes hq).trans (integral_congr_ae
    (ae_restrict_of_ae (D.slopeMeasure_ae_contact.mono fun _ h => h.2)))

theorem slopePrimitive_parts {q : ℝ} (hq : q < 1) :
    D.slopePrimitive q = D.reciprocalEnvelope q*D.envelopeSlope q - ∫ t in 0..q, (D.envelopeSlope t)^2 := by
  have he := (D.reciprocalEnvelope_absolutelyContinuous zero_lt_one hq).integral_mul_deriv_eq_deriv_mul
    (D.envelopeSlope_absolutelyContinuous zero_lt_one hq)
  simpa only [slopePrimitive,envelopeSlope,D.reciprocalEnvelope_zero,zero_mul,sub_zero,pow_two] using he

theorem slopePrimitive_zero : D.slopePrimitive 0 = 0 := by simp [slopePrimitive]

theorem slopePrimitive_absolutelyContinuous {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    AbsolutelyContinuousOnInterval D.slopePrimitive a b := by
  have h0 : 0 ≤ b := ha.trans hab
  have hi : (0:ℝ) ∈ uIcc 0 b := left_mem_uIcc
  apply ((D.primitive_integrable zero_lt_one hb).absolutelyContinuousOnInterval_intervalIntegral hi).mono
  rw [uIcc_of_le h0,uIcc_of_le hab]
  exact Icc_subset_Icc_left ha

theorem slopePrimitive_continuousAt {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : ContinuousAt D.slopePrimitive q := by
  obtain ⟨b,hqb,hb⟩ := exists_between hq.2
  have hc := (D.slopePrimitive_absolutelyContinuous le_rfl (hq.1.trans hqb).le hb).continuousOn
  apply hc.continuousAt
  rw [uIcc_of_le (hq.1.trans hqb).le]
  exact Icc_mem_nhds hq.1 hqb

theorem slopePrimitive_ae_deriv : ∀ᵐ q : ℝ, q ∈ Ioo (0:ℝ) 1 →
    HasDerivAt D.slopePrimitive (D.reciprocalEnvelope q*deriv D.envelopeSlope q) q := by
  have bounded (r : ℚ) : ∀ᵐ q : ℝ, q ∈ Ioo 0 (r:ℝ) → (r:ℝ)<1 →
      HasDerivAt D.slopePrimitive (D.reciprocalEnvelope q*deriv D.envelopeSlope q) q := by
    by_cases hr : (r:ℝ)<1
    · filter_upwards [(D.primitive_integrable zero_lt_one hr).ae_hasDerivAt_integral] with q hq hi _
      exact hq (Icc_subset_uIcc ⟨hi.1.le,hi.2.le⟩) 0 left_mem_uIcc
    · exact ae_of_all _ (fun _ _ h => False.elim (hr h))
  filter_upwards [ae_all_iff.mpr bounded] with q hq hi
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hi.2
  exact hq r ⟨hi.1,hr⟩ hr'

/-- Both bounds are needed on flat intervals. -/
theorem slopePrimitive_increment {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    D.reciprocalEnvelope a*(D.envelopeSlope b-D.envelopeSlope a) ≤ D.slopePrimitive b-D.slopePrimitive a ∧
    D.slopePrimitive b-D.slopePrimitive a ≤ D.reciprocalEnvelope b*(D.envelopeSlope b-D.envelopeSlope a) := by
  have ha := hab.trans_lt hb
  have hc := D.envelopeSlope_absolutelyContinuous ha hb
  have hdiff : D.slopePrimitive b-D.slopePrimitive a =
      ∫ t in a..b, D.reciprocalEnvelope t*deriv D.envelopeSlope t := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (D.primitive_integrable zero_lt_one ha)
      (D.primitive_integrable ha hb)
    unfold slopePrimitive
    linarith only [hh]
  rw [hdiff,← hc.integral_deriv_eq_sub,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on hab (hc.intervalIntegrable_deriv.const_mul _) (D.primitive_integrable ha hb)
    intro t ht
    exact mul_le_mul_of_nonneg_right (D.reciprocalEnvelope_monotone ha (ht.2.trans_lt hb) ht.1)
      (D.slope_deriv_nonneg (ht.2.trans_lt hb))
  · apply intervalIntegral.integral_mono_on hab (D.primitive_integrable ha hb) (hc.intervalIntegrable_deriv.const_mul _)
    intro t ht
    exact mul_le_mul_of_nonneg_right (D.reciprocalEnvelope_monotone (ht.2.trans_lt hb) hb ht.2)
      (D.slope_deriv_nonneg (ht.2.trans_lt hb))

theorem slopePrimitive_monotone : MonotoneOn D.slopePrimitive (Ico 0 1) := by
  intro a ha b hb hab
  have hC : 0 ≤ D.reciprocalEnvelope a := (mul_nonneg D.initialSlope_pos.le ha.1).trans (D.initialLine_le ha)
  exact sub_nonneg.mp ((mul_nonneg hC (sub_nonneg.mpr (D.envelopeSlope_monotone_before_one ha.2 hb.2 hab))).trans
    (D.slopePrimitive_increment hab hb.2).1)

theorem slopePrimitive_initial {x : ℝ} (hx : x ∈ Icc 0 D.monopolyQuantile.val) : D.slopePrimitive x = 0 := by
  have h := D.slopePrimitive_increment hx.1 (hx.2.trans_lt D.monopolyQuantile_mem_Ioo.2)
  simp only [D.slopePrimitive_zero,D.envelopeSlope_initial hx.2,D.envelopeSlope_initial D.monopolyQuantile.property.1,
    sub_self,mul_zero,sub_zero] at h
  exact le_antisymm h.2 h.1

theorem slopePrimitive_pos {x : ℝ} (hx : x ∈ Ioo D.monopolyQuantile.val 1) :
    0 < D.slopePrimitive x := by
  have hm := D.monopolyQuantile_mem_Ioo
  have h := (D.slopePrimitive_increment hx.1.le hx.2).1
  rw [D.slopePrimitive_initial (right_mem_Icc.mpr hm.1.le),D.envelopeSlope_initial le_rfl,
    D.reciprocalEnvelope_monopoly,sub_zero] at h
  exact (mul_pos (mul_pos D.initialSlope_pos hm.1) (sub_pos.mpr (D.envelopeSlope_strict_after_monopoly hx))).trans_le h

end Demand
end MV
