import MV.PostedOptimality
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Random conditional payments in Model B

A winner's nonnegative transfer may depend on the report and on further randomness.
A Markov kernel specifies its conditional law. Losers pay zero. A finite conditional
mean is required only on reports with positive probability of trade.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MV

/-- A conditional-payment implementation of an interim schedule. -/
structure ConditionalTransfers (m : Schedule) where
  law : Kernel ℝ ℝ≥0
  markov : IsMarkovKernel law
  finiteMean : ∀ q : Quantile, 0 < m.allocation q → Integrable (fun z : ℝ≥0 => (z : ℝ)) (law q)
  mean_on_trade : ∀ q : Quantile, 0 < m.allocation q →
    (∫ z : ℝ≥0, (z : ℝ) ∂(law q)) = m.conditionalPrice q

attribute [instance] ConditionalTransfers.markov

/-- Expected utility of the realized transfer, with zero-payment utility on no sale. -/
def ConditionalTransfers.expectedUtility {m : Schedule} (K : ConditionalTransfers m) (U : ℝ → ℝ) : ℝ :=
  U 0 + ∫ q, m.allocation q * ((∫ z : ℝ≥0, U z ∂(K.law q)) - U 0) ∂quantileMeasure

private theorem continuous_utility_nonneg {U : ℝ → ℝ} (hU : AdmissibleUtility U) :
    Continuous (fun z : ℝ≥0 => U z) :=
  hU.continuousOn.comp_continuous NNReal.continuous_coe (fun z => z.property)

/-- Finite mean suffices to integrate every admissible utility, even for unbounded transfers. -/
theorem AdmissibleUtility.integrable_of_finite_mean {U : ℝ → ℝ} (hU : AdmissibleUtility U)
    {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] (hid : Integrable (fun z : ℝ≥0 => (z : ℝ)) μ) :
    Integrable (fun z : ℝ≥0 => U z) μ := by
  obtain ⟨k, hk⟩ := utility_supporting_slope hU.concaveOn (show (0 : ℝ) < 1 by norm_num)
  have hbound : Integrable (fun z : ℝ≥0 => U 1 - U 0 + k * ((z : ℝ) - 1)) μ :=
    (integrable_const _).add ((hid.sub (integrable_const _)).const_mul k)
  have hgain : Integrable (fun z : ℝ≥0 => U z - U 0) μ := by
    apply hbound.mono_nonneg ((continuous_utility_nonneg hU).sub continuous_const).aestronglyMeasurable
    · exact .of_forall fun z => sub_nonneg.mpr (hU.monotoneOn (by simp) z.property z.property)
    · exact .of_forall fun z => by linarith only [hk z z.property]
  convert hgain.add (integrable_const (U 0)) using 1
  funext z
  exact (sub_add_cancel (U z) (U 0)).symm

private theorem conditional_gain_bounds {D : Demand} {m : Schedule} (h : Feasible D m)
    (K : ConditionalTransfers m) {U : ℝ → ℝ} (hU : AdmissibleUtility U) (q : Quantile) :
    0 ≤ m.allocation q * ((∫ z : ℝ≥0, U z ∂(K.law q)) - U 0) ∧
      m.allocation q * ((∫ z : ℝ≥0, U z ∂(K.law q)) - U 0) ≤
        m.allocation q * (U (m.conditionalPrice q) - U 0) := by
  rcases (h.allocation_mem q).1.eq_or_lt with hz | hpos
  · simp [← hz]
  have hid := K.finiteMean q hpos
  have hi := hU.integrable_of_finite_mean hid
  have hlo : U 0 ≤ ∫ z : ℝ≥0, U z ∂(K.law q) := by
    simpa using integral_mono (integrable_const (μ := K.law q) (U 0)) hi
      (fun z : ℝ≥0 => hU.monotoneOn (by simp) z.property z.property)
  have hj := hU.concaveOn.le_map_integral hU.continuousOn isClosed_Ici
    (.of_forall fun z : ℝ≥0 => z.property) hid hi
  have hu := hj.trans_eq (congrArg U (K.mean_on_trade q hpos))
  exact ⟨mul_nonneg hpos.le (sub_nonneg.mpr hlo),
    mul_le_mul_of_nonneg_left (sub_le_sub_right hu (U 0)) hpos.le⟩

/-- Conditional Jensen removes payment noise while preserving the given interim IC/IR schedule. -/
theorem ConditionalTransfers.expectedUtility_le {D : Demand} {m : Schedule} (h : Feasible D m)
    (K : ConditionalTransfers m) {U : ℝ → ℝ} (hU : AdmissibleUtility U) :
    K.expectedUtility U ≤ m.expectedUtilityB U := by
  have hbounds : ∀ᵐ q ∂quantileMeasure,
      0 ≤ m.allocation q * ((∫ z : ℝ≥0, U z ∂(K.law q)) - U 0) ∧
      m.allocation q * ((∫ z : ℝ≥0, U z ∂(K.law q)) - U 0) ≤
        m.allocation q * (U (m.conditionalPrice q) - U 0) :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono
      (fun q hq => conditional_gain_bounds h K hU (⟨q, hq⟩ : Quantile))
  have hdet := h.utility_gain_integrable h.allocation_integrable h.payment_integrable hU
  have hmeas := (continuous_utility_nonneg hU).stronglyMeasurable.integral_kernel (κ := K.law)
  have hrand : Integrable (fun q => m.allocation q * ((∫ z : ℝ≥0, U z ∂(K.law q)) - U 0))
      quantileMeasure :=
    hdet.mono_nonneg ((h.allocation_integrable.aemeasurable.mul
      (hmeas.measurable.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable)
      (hbounds.mono fun _ hx => hx.1) (hbounds.mono fun _ hx => hx.2)
  exact add_le_add_right (integral_mono_ae hrand hdet (hbounds.mono fun _ hx => hx.2)) _

/-- Posting a price realizes a Dirac law on the payment conditional on a sale. -/
def postedTransfers (D : Demand) (t : Quantile) : ConditionalTransfers (posted D t) where
  law := Kernel.const ℝ (Measure.dirac (⟨D.value t, D.value_nonneg t⟩ : ℝ≥0))
  markov := inferInstanceAs (IsMarkovKernel (Kernel.const ℝ (Measure.dirac (⟨D.value t, D.value_nonneg t⟩ : ℝ≥0))))
  finiteMean _ _ := integrable_dirac (by simp)
  mean_on_trade q hx := by
    by_cases hq : q.1 < t.1
    · simp [Schedule.conditionalPrice, posted, hq]
    · simp [posted, hq] at hx

theorem postedTransfers_expectedUtility (D : Demand) (t : Quantile) (U : ℝ → ℝ) :
    (postedTransfers D t).expectedUtility U = (posted D t).expectedUtilityB U := by
  unfold ConditionalTransfers.expectedUtility Schedule.expectedUtilityB
  apply congrArg (U 0 + ·) (integral_congr_ae _)
  exact .of_forall fun q => by
    by_cases hq : q < t.1 <;> simp [postedTransfers, Schedule.conditionalPrice, posted, hq]

/-- Proposition 4, tail concavity implies posted-price optimality including random transfers. -/
theorem tail_posted_eu_optimal_with_random_transfers (D : Demand)
    (hR : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue) (U : ℝ → ℝ) (hU : AdmissibleUtility U) :
    ∃ t : Quantile, ExPostIR D (posted D t) ∧ ∀ m : Schedule, Feasible D m →
      ∀ K : ConditionalTransfers m, K.expectedUtility U ≤ (postedTransfers D t).expectedUtility U := by
  obtain ⟨t, hir, ht⟩ := tail_posted_eu_optimal D hR U hU
  refine ⟨t, hir, fun m hm K => ?_⟩
  rw [postedTransfers_expectedUtility]
  exact (K.expectedUtility_le hm hU).trans (ht m hm)

end MV
