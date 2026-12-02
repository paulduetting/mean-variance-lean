import MV.NoIroning
import MV.ScreeningODE

/-! # Derivatives on screening, contact and pooling intervals -/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV.Demand
variable (D : Demand)

/-- The benchmark in the ODE is computed from the optimal contract's mean fee. -/
def modelABenchmark (k : ℝ) : ℝ := ((D.modelAContract k).moments .unconditional).mean + 1/(2*k)

theorem modelABenchmark_eq {k : ℝ} (hk : 0 < k) :
    D.modelABenchmark k = D.envelopeSlope (D.modelAExclusion k)/D.slopePrimitive (D.modelAExclusion k) :=
  D.modelACandidate_benchmark (D.modelAExclusion_mem hk)

theorem modelA_fee_before {k q : ℝ} (hq : q ≤ D.modelAExclusion k) :
    (D.modelAContract k).payment q =
      (D.envelopeSlope (D.modelAExclusion k)-D.envelopeSlope q)/D.slopePrimitive (D.modelAExclusion k) := by
  simp only [modelAContract,modelACandidate,min_eq_left hq]

/-- The derivative of the primitive exists wherever the slope has a derivative. -/
theorem hasDerivAt_slopePrimitive_of_slope {q d : ℝ} (hq : q < 1) (hd : HasDerivAt D.envelopeSlope d q) :
    HasDerivAt D.slopePrimitive (D.reciprocalEnvelope q*d) q := by
  have hc := D.envelopeSlope_lipschitz_before_one.continuousOn.pow 2
  have hi : IntervalIntegrable (fun t => (D.envelopeSlope t)^2) volume 0 q :=
    ((D.envelopeSlope_absolutelyContinuous zero_lt_one hq).continuousOn.pow 2).intervalIntegrable
  have hInt := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Iio hc q hq) (hc.continuousAt (Iio_mem_nhds hq))
  have h := (((D.hasDerivAt_envelope_before_one hq).mul hd).sub hInt).congr_of_eventuallyEq
    (show D.slopePrimitive =ᶠ[𝓝 q] _ by
      filter_upwards [Iio_mem_nhds hq] with x hx
      exact D.slopePrimitive_parts hx)
  convert h using 1
  ring

private theorem contract_derivatives_of_slope {k q d : ℝ} (hk : 0 < k) (hq : q < D.modelAExclusion k)
    (hd : HasDerivAt D.envelopeSlope d q) :
    HasDerivAt (D.modelAContract k).payment (-d/D.slopePrimitive (D.modelAExclusion k)) q ∧
    HasDerivAt (D.modelAContract k).allocation (-(D.reciprocalEnvelope q*d)/D.slopePrimitive (D.modelAExclusion k)) q := by
  let b := D.modelAExclusion k
  have hJ := D.hasDerivAt_slopePrimitive_of_slope (hq.trans (D.modelAExclusion_mem hk).1.2) hd
  constructor
  · apply ((hd.const_sub (D.envelopeSlope b)).div_const (D.slopePrimitive b)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hq] with y hy
    exact D.modelA_fee_before (show y < b from hy).le
  · apply ((hJ.const_sub (D.slopePrimitive b)).div_const (D.slopePrimitive b)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hq] with y hy
    simp only [b,modelAContract,modelACandidate,min_eq_left (show y < D.modelAExclusion k from hy).le]

/-- Local contact suffices for both differential equations, even for an irregular distribution. -/
theorem modelA_contact_arc {k : ℝ} (hk : 0 < k) {U : Set ℝ} (ho : IsOpen U)
    (hsub : U ⊆ Ioo D.monopolyQuantile.val (D.modelAExclusion k))
    (he : EqOn D.reciprocalEnvelope D.reciprocalObstacle U) :
    D.SolvesScreeningODE (D.modelABenchmark k) (D.modelAContract k).payment U ∧
    ∀ q ∈ U, HasDerivAt (D.modelAContract k).allocation (deriv (D.modelAContract k).payment q / D.value q) q := by
  let b := D.modelAExclusion k
  have hin {q : ℝ} (hq : q ∈ U) : q ∈ Ioo (0:ℝ) 1 :=
    ⟨D.monopolyQuantile_mem_Ioo.1.trans (hsub hq).1,(hsub hq).2.trans (D.modelAExclusion_mem hk).1.2⟩
  have both (q : ℝ) (hq : q ∈ U) :
      HasDerivAt (D.modelAContract k).payment
        (-((D.modelAContract k).payment q-D.modelABenchmark k)*(1+deriv D.kappa q)/D.kappa q) q ∧
      HasDerivAt (D.modelAContract k).allocation (deriv (D.modelAContract k).payment q/D.value q) q := by
    have hs : D.envelopeSlope =ᶠ[𝓝 q] D.reciprocalValueSlope := by
      filter_upwards [ho.mem_nhds hq] with y hy
      exact D.envelopeSlope_at_contact (hin hy) (he hy)
    have hd := (D.hasDerivAt_reciprocalValueSlope_ode (hin hq)).congr_of_eventuallyEq hs
    obtain ⟨hp,hx⟩ := D.contract_derivatives_of_slope hk (hsub hq).2 hd
    constructor
    · convert hp using 1
      rw [D.modelA_fee_before (hsub hq).2.le,D.modelABenchmark_eq hk,hs.eq_of_nhds]
      ring
    · convert hx using 1
      rw [hp.deriv,he hq,reciprocalObstacle,if_neg (hin hq).1.ne']
      ring
  exact ⟨fun q hq => (both q hq).1,fun q hq => (both q hq).2⟩

/-- Both schedule derivatives vanish at every point of a strict gap inside the screening region. -/
theorem modelA_gap_derivatives {k q : ℝ} (hk : 0 < k) (hq : q ∈ Ioo D.monopolyQuantile.val (D.modelAExclusion k))
    (hg : D.reciprocalEnvelope q < D.reciprocalObstacle q) :
    HasDerivAt (D.modelAContract k).payment 0 q ∧ HasDerivAt (D.modelAContract k).allocation 0 q := by
  have hi : q ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans hq.1,hq.2.trans (D.modelAExclusion_mem hk).1.2⟩
  have hd := (hasDerivAt_const q (D.envelopeSlope q)).congr_of_eventuallyEq (D.envelopeSlope_locally_constant hi hg)
  simpa only [neg_zero,zero_div,mul_zero] using D.contract_derivatives_of_slope hk hq.2 hd

/-- The cutoff is a contact for arbitrary smooth demand, giving the manuscript's boundary identity for mean revenue. -/
theorem modelA_boundary_mean {k : ℝ} (hk : 0 < k) :
    ((D.modelAContract k).moments .unconditional).mean =
      D.modelABenchmark k * (D.modelAExclusion k + D.kappa (D.modelAExclusion k)) := by
  let b := D.modelAExclusion k
  have hb := (D.modelAExclusion_mem hk).1
  have hi : b ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans hb.1,hb.2⟩
  have hc : D.reciprocalEnvelope b = D.reciprocalObstacle b := D.smallest_root_contact hk
  have hs := D.envelopeSlope_at_contact hi hc
  change ((D.modelACandidate b).moments .unconditional).mean = D.modelABenchmark k*(b+D.kappa b)
  rw [D.modelACandidate_mean hb,D.modelABenchmark_eq hk]
  change (b*D.envelopeSlope b-D.reciprocalEnvelope b)/D.slopePrimitive b =
    D.envelopeSlope b/D.slopePrimitive b*(b+D.kappa b)
  rw [hc,reciprocalObstacle,if_neg hi.1.ne',hs,reciprocalValueSlope,kappa]
  field_simp [(D.value_pos_interior hi).ne',(D.deriv_neg _ hi).ne,(D.slopePrimitive_pos hb).ne']
  ring

end MV.Demand
