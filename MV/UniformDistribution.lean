import MV.ValuationDistribution
import MV.Uniform

/-! # The uniform valuation law as an instance of Section 2 -/

noncomputable section

open Set MeasureTheory

namespace MV

theorem uniform_valuationCdf {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : valuationCdf quantileMeasure x = x := by
  have hset : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext t
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
  simp [valuationCdf, quantileMeasure, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    hset, Real.volume_Icc, ENNReal.toReal_ofReal hx.1]

def uniformValuationDistribution : ValuationDistribution where
  law := quantileMeasure
  probability := inferInstance
  top := 1
  top_pos := zero_lt_one
  cdf_zero := uniform_valuationCdf ⟨le_rfl, zero_le_one⟩
  cdf_top := uniform_valuationCdf ⟨zero_le_one, le_rfl⟩
  continuousOn := continuousOn_id.congr (fun _ hx => uniform_valuationCdf hx)
  smoothOn := contDiffOn_id.congr (fun _ hx => uniform_valuationCdf (Ioo_subset_Icc_self hx))
  density_pos := by
    intro x hx
    have he : HasDerivAt (valuationCdf quantileMeasure) 1 x := by
      apply (hasDerivAt_id x).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact uniform_valuationCdf (Ioo_subset_Icc_self hy)
    simp [he.deriv]

/-- The CDF construction recovers the inverse demand used for the original uniform example. -/
theorem uniform_distribution_value (q : Quantile) :
    uniformValuationDistribution.demand.value q = uniformDemand.value q := by
  have h := uniformValuationDistribution.cdf_demand_value q
  have hx : uniformValuationDistribution.demand.value q ∈ Icc (0 : ℝ) 1 :=
    uniformValuationDistribution.inverseCdf_mem (1 - q.1)
  exact (uniform_valuationCdf hx).symm.trans h

end MV
