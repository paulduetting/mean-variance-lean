import MV.PowerRisk
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The valuation law in Corollary 7

The square of a uniform draw has the manuscript's CDF, including both
endpoint values. Its unbounded density at zero is compatible with Section 2.
-/

noncomputable section

open Set MeasureTheory

namespace MV

def powerValuationLaw : Measure ℝ := quantileMeasure.map (fun u : ℝ => u^2)

theorem power_valuationCdf {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    valuationCdf powerValuationLaw x = Real.sqrt x := by
  have hm : Measurable (fun u : ℝ => u^2) := measurable_id.pow_const 2
  have hset : (fun u : ℝ => u^2) ⁻¹' Iic x ∩ Icc 0 1 = Icc 0 (Real.sqrt x) := by
    ext u
    constructor
    · rintro ⟨hs, hu, _⟩
      exact ⟨hu, (Real.le_sqrt hu hx.1).2 hs⟩
    · rintro ⟨hu, hs⟩
      exact ⟨(Real.le_sqrt hu hx.1).1 hs, hu, hs.trans (Real.sqrt_le_one.mpr hx.2)⟩
  simp [valuationCdf, powerValuationLaw, measureReal_def, Measure.map_apply hm measurableSet_Iic,
    quantileMeasure, Measure.restrict_apply (hm measurableSet_Iic), hset, Real.volume_Icc]

def powerValuationDistribution : ValuationDistribution where
  law := powerValuationLaw
  probability := Measure.isProbabilityMeasure_map (measurable_id.pow_const 2).aemeasurable
  top := 1
  top_pos := zero_lt_one
  cdf_zero := (power_valuationCdf ⟨le_rfl, zero_le_one⟩).trans Real.sqrt_zero
  cdf_top := (power_valuationCdf ⟨zero_le_one, le_rfl⟩).trans Real.sqrt_one
  continuousOn := Real.continuous_sqrt.continuousOn.congr (fun _ hx => power_valuationCdf hx)
  smoothOn := (show ContDiffOn ℝ 2 Real.sqrt (Ioo (0 : ℝ) 1) from
    fun _ hx => (Real.contDiffAt_sqrt hx.1.ne').contDiffWithinAt).congr
      (fun _ hx => power_valuationCdf (Ioo_subset_Icc_self hx))
  density_pos := by
    intro x hx
    have hd : HasDerivAt (valuationCdf powerValuationLaw) (1/(2*Real.sqrt x)) x := by
      apply (Real.hasDerivAt_sqrt hx.1.ne').congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
      exact power_valuationCdf hy
    rw [hd.deriv]
    exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos_of_pos hx.1))

/-- A strict gain for each weight above nine, for the explicit probability law of Corollary 7. -/
theorem powerValuation_twoCutoff_gain {lam : ℝ} (hl : 9 < lam) :
    ∃ a b : Quantile, a < b ∧ ∃ w ∈ Ioo (0 : ℝ) 1,
      Feasible powerValuationDistribution.demand (twoCutoff powerValuationDistribution.demand a b w) ∧
      postedValue powerValuationDistribution.demand lam <
        ((twoCutoff powerValuationDistribution.demand a b w).moments .onAllocation).payoff lam :=
  powerValuationDistribution.sqrt_cdf_twoCutoff_gain rfl (fun _ hx => power_valuationCdf hx) hl

end MV
