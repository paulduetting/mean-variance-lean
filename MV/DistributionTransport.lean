import MV.ValuationDistribution
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # The law of upper-tail quantiles

Pushing the uniform buyer quantile through inverse demand recovers the original
valuation law. The reverse transform therefore sends that same law to uniform
measure on the unit interval.
-/

noncomputable section

open Set MeasureTheory

namespace MV.ValuationDistribution

variable (G : ValuationDistribution)

theorem continuous_value : Continuous G.demand.value :=
  G.continuous_inverseCdf.comp (continuous_const.sub continuous_id)

private theorem law_Iic (x : ℝ) : G.law (Iic x) = ENNReal.ofReal (G.F x) :=
  (ENNReal.ofReal_toReal (measure_ne_top G.law (Iic x))).symm

private theorem value_preimage_Iic {x : ℝ} (hx : x ∈ Icc 0 G.top) :
    G.demand.value ⁻¹' Iic x ∩ Icc (0 : ℝ) 1 = Icc (1 - G.F x) 1 := by
  have hcross (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      G.demand.value q ≤ x ↔ 1 - G.F x ≤ q := by
    have hmem : G.demand.value q ∈ Icc 0 G.top := G.inverseCdf_mem (1 - q)
    rw [← G.cdf_strictMonoOn.le_iff_le hmem hx, show G.F (G.demand.value q) = 1 - q from G.cdf_demand_value ⟨q, hq⟩]
    constructor <;> intro h <;> linarith only [h]
  ext q
  constructor
  · rintro ⟨hv, hq⟩
    exact ⟨(hcross q hq).mp hv, hq.2⟩
  · intro hq
    have hn : q ∈ Icc (0 : ℝ) 1 := ⟨(sub_nonneg.mpr (G.cdf_mem x).2).trans hq.1, hq.2⟩
    exact ⟨(hcross q hn).mpr hq.1, hn⟩

/-- The inverse-demand transformation reproduces the complete original valuation law. -/
theorem value_measurePreserving : MeasurePreserving G.demand.value quantileMeasure G.law := by
  refine ⟨G.continuous_value.measurable, Measure.ext_of_Iic _ _ (fun x => ?_)⟩
  rw [Measure.map_apply G.continuous_value.measurable measurableSet_Iic, quantileMeasure,
    Measure.restrict_apply (G.continuous_value.measurable measurableSet_Iic), G.law_Iic]
  rcases lt_or_ge x 0 with hx | hx
  · have h0 : G.F x = 0 := le_antisymm ((G.cdf_mono hx.le).trans_eq G.F_zero) (G.cdf_mem x).1
    have hempty : G.demand.value ⁻¹' Iic x ∩ Icc (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro q ⟨hq, _⟩
      exact hx.not_ge ((G.inverseCdf_mem (1 - q)).1.trans hq)
    simp [hempty, h0]
  · rcases le_or_gt x G.top with ht | ht
    · rw [G.value_preimage_Iic ⟨hx, ht⟩, Real.volume_Icc, sub_sub_cancel]
    · have h1 : G.F x = 1 := le_antisymm (G.cdf_mem x).2 (G.F_top ▸ G.cdf_mono ht.le)
      have hall : G.demand.value ⁻¹' Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
        inter_eq_right.mpr (fun q _ => ((G.inverseCdf_mem (1 - q)).2.trans ht.le))
      simp [hall, h1, Real.volume_Icc]

/-- The buyer's upper-tail quantile `1-F(v)` is uniform on the closed unit interval. -/
theorem upperQuantile_measurePreserving :
    MeasurePreserving (fun x => 1 - G.F x) G.law quantileMeasure := by
  have hm : Measurable (fun x => 1 - G.F x) := measurable_const.sub G.cdf_mono.measurable
  refine ⟨hm, ?_⟩
  rw [← G.value_measurePreserving.map_eq, Measure.map_map hm G.continuous_value.measurable]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
  change 1 - G.F (G.demand.value q) = q
  rw [G.cdf_demand_value ⟨q, hq⟩, sub_sub_cancel]

end MV.ValuationDistribution
