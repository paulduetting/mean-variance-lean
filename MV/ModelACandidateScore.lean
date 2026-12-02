import MV.ModelACandidate
import MV.VirtualSurplus
import MV.SupportScore

/-! # Verification of the first-order bound for the Model A contract -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

namespace MV
namespace Demand
variable (D : Demand)

theorem integral_envelopeSlope {b : ℝ} (hb : b < 1) :
    (∫ q in 0..b, D.envelopeSlope q) = D.reciprocalEnvelope b := by
  simpa only [envelopeSlope,D.reciprocalEnvelope_zero,sub_zero] using
    (D.reciprocalEnvelope_absolutelyContinuous zero_lt_one hb).integral_deriv_eq_sub

def truncatedSlope (b q : ℝ) := D.envelopeSlope (min q b)

theorem truncatedSlope_continuous {b : ℝ} (hb : b < 1) : Continuous (D.truncatedSlope b) := by
  apply D.envelopeSlope_lipschitz_before_one.continuousOn.comp_continuous (continuous_id.min continuous_const)
  exact fun q => (min_le_right q b).trans_lt hb

theorem modelACandidate_mean {b : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) :
    ((D.modelACandidate b).moments .unconditional).mean =
      (b*D.envelopeSlope b-D.reciprocalEnvelope b)/D.slopePrimitive b := by
  let t : Quantile := ⟨b,(D.monopolyQuantile_mem_Ioo.1.trans hb.1).le,hb.2.le⟩
  let f q := (D.envelopeSlope b-D.envelopeSlope q)/D.slopePrimitive b
  have he : (D.modelACandidate b).payment = (Iio b).indicator f := by
    funext q
    by_cases h : q < b
    · simp [modelACandidate,f,h,h.le]
    · simp [modelACandidate,f,h,min_eq_right (le_of_not_gt h)]
  change (∫ q, (D.modelACandidate b).payment q ∂quantileMeasure) = _
  rw [he,integral_indicator measurableSet_Iio,integral_before_cutoff f t]
  change (∫ q in 0..b, (D.envelopeSlope b-D.envelopeSlope q)/D.slopePrimitive b) = _
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub intervalIntegrable_const
    (show IntervalIntegrable D.envelopeSlope volume 0 b from (D.envelopeSlope_absolutelyContinuous zero_lt_one hb.2).continuousOn.intervalIntegrable),
    intervalIntegral.integral_const,D.integral_envelopeSlope hb.2]
  simp

theorem modelACandidate_benchmark {lam b : ℝ} (hb : b ∈ D.scalarRoots lam) :
    ((D.modelACandidate b).moments .unconditional).mean+1/(2*lam) = D.envelopeSlope b/D.slopePrimitive b := by
  have he := hb.2
  rw [modelAScalar,scalarNumerator] at he
  rw [D.modelACandidate_mean hb.1,← he]
  ring

private theorem integral_truncatedSlope {b t : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ q in 0..t, D.truncatedSlope b q) =
      if t ≤ b then D.reciprocalEnvelope t else D.reciprocalEnvelope b+D.envelopeSlope b*(t-b) := by
  have hbp := (D.monopolyQuantile_mem_Ioo.1.trans hb.1).le
  have before {u : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) : (∫ q in 0..u, D.truncatedSlope b q) = D.reciprocalEnvelope u := by
    apply Eq.trans _ (D.integral_envelopeSlope (hub.trans_lt hb.2))
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hu] at hq
    simp only [truncatedSlope,min_eq_left (hq.2.trans hub)]
  split_ifs with ht'
  · exact before ht.1 ht'
  · have hbt := le_of_not_ge ht'
    have hc := D.truncatedSlope_continuous hb.2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b t),before hbp le_rfl]
    have eq : (∫ q in b..t, D.truncatedSlope b q) = ∫ _ in b..t, D.envelopeSlope b := by
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hbt] at hq
      simp [truncatedSlope,min_eq_right hq.1]
    rw [eq,intervalIntegral.integral_const,smul_eq_mul,mul_comm]

/-- Every posted cutoff satisfies the candidate's first-order bound. -/
theorem truncatedSlope_post_bound {b : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) (t : Quantile) :
    (∫ q in Iio t.val, D.truncatedSlope b q ∂quantileMeasure)*D.value t ≤ 1 := by
  rw [integral_before_cutoff,D.integral_truncatedSlope hb t.property]
  rcases t.property.2.lt_or_eq with ht | ht
  · have bound : D.reciprocalEnvelope t * D.value t ≤ 1 := by
      by_cases hz : t.val=0
      · rw [hz,D.reciprocalEnvelope_zero,zero_mul]; norm_num
      have hu := D.reciprocalEnvelope_isMinorant.2 t ⟨t.property.1,ht⟩
      rw [reciprocalObstacle,if_neg hz,← one_div,le_div_iff₀ (D.value_pos_of_lt_one ht)] at hu
      exact hu
    split_ifs with h
    · exact bound
    · have bi := D.monopolyQuantile_mem_Ioo.1.trans hb.1
      have hbt := lt_of_not_ge h
      have hs := D.reciprocalEnvelope_isMinorant.1.le_slope_of_hasDerivAt ⟨bi.le,hb.2⟩ ⟨t.property.1,ht⟩ hbt
        (D.envelopeSlope_hasDeriv ⟨bi,hb.2⟩)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hbt)] at hs
      exact (mul_le_mul_of_nonneg_right (by linarith only [hs] : D.reciprocalEnvelope b+D.envelopeSlope b*(t.val-b) ≤ D.reciprocalEnvelope t)
        (D.value_nonneg t)).trans bound
  · rw [ht,D.bottom,mul_zero]; norm_num

theorem truncatedSlope_feasible_bound {b : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1)
    {n : Schedule} (hn : Feasible D n) : (∫ q, D.truncatedSlope b q*n.payment q ∂quantileMeasure) ≤ 1 := by
  let ν := hn.cutoffLaw
  have hg : Integrable (D.truncatedSlope b) quantileMeasure :=
    (D.truncatedSlope_continuous hb.2).continuousOn.integrableOn_compact isCompact_Icc
  have eq : (∫ q, D.truncatedSlope b q*n.payment q ∂quantileMeasure) =
      ∫ q, D.truncatedSlope b q*(mixture D ν).payment q ∂quantileMeasure :=
    integral_congr_ae (hn.cutoffLaw_represents.payment.mono fun _ h => congrArg (_ * ·) h)
  rw [eq,integral_weighted_payment D ν hg]
  have hc := (continuous_cutoff_primitive hg).mul D.continuousOn.restrict
  have hi := hc.integrable_of_hasCompactSupport (μ := (ν : Measure Quantile)) (HasCompactSupport.of_compactSpace _)
  exact (integral_mono hi (integrable_const (μ := (ν : Measure Quantile)) 1) (D.truncatedSlope_post_bound hb)).trans_eq (by simp)

/-- Equality in the bound follows from the integration-by-parts formula for J. -/
theorem truncatedSlope_candidate_eq {b : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) :
    (∫ q, D.truncatedSlope b q*(D.modelACandidate b).payment q ∂quantileMeasure) = 1 := by
  let t : Quantile := ⟨b,(D.monopolyQuantile_mem_Ioo.1.trans hb.1).le,hb.2.le⟩
  let f q := (D.envelopeSlope b*D.envelopeSlope q-(D.envelopeSlope q)^2)/D.slopePrimitive b
  have he : (fun q => D.truncatedSlope b q*(D.modelACandidate b).payment q) = (Iio b).indicator f := by
    funext q
    by_cases h : q < b
    · simp only [indicator_of_mem (show q ∈ Iio b from h),truncatedSlope,modelACandidate,min_eq_left h.le,f]
      ring
    · simp [truncatedSlope,modelACandidate,show q ∉ Iio b from h,min_eq_right (le_of_not_gt h)]
  rw [he,integral_indicator measurableSet_Iio,integral_before_cutoff f t]
  have hac := D.envelopeSlope_absolutelyContinuous zero_lt_one hb.2
  have hh : IntervalIntegrable D.envelopeSlope volume 0 b := hac.continuousOn.intervalIntegrable
  have hh₂ : IntervalIntegrable (fun q => (D.envelopeSlope q)^2) volume 0 b := (hac.continuousOn.pow 2).intervalIntegrable
  change (∫ q in 0..b, (D.envelopeSlope b*D.envelopeSlope q-(D.envelopeSlope q)^2)/D.slopePrimitive b)=1
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (hh.const_mul _) hh₂,intervalIntegral.integral_const_mul,
    D.integral_envelopeSlope hb.2,div_eq_one_iff_eq (D.slopePrimitive_pos hb).ne',D.slopePrimitive_parts hb.2,mul_comm]

end Demand
end MV
