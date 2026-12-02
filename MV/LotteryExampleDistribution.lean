import MV.ValuationDistribution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! # The smooth valuation law in v6 Example 2

The comparison is uniform over the shapes of the two bumps. Each bump is a
smooth nonnegative density of total mass one. Normalized compactly supported
bumps give concrete inhabitants of both classes. The positive background
density makes the combined CDF strictly increasing throughout the support.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace MV.LotteryExample

structure BumpDensity (lo hi : ℝ) where
  density : ℝ → ℝ
  smooth : ContDiff ℝ ∞ density
  nonneg : ∀ v, 0 ≤ density v
  supported : tsupport density ⊆ Ioo lo hi
  unit_mass : ∫ v, density v = 1

/-- A normalized smooth bump supported strictly between the requested endpoints. -/
def bumpBetween (lo hi : ℝ) (h : lo < hi) : BumpDensity lo hi := by
  let c := (lo + hi) / 2
  let φ : ContDiffBump c := ⟨(hi-lo)/8, (hi-lo)/4, by linarith, by linarith⟩
  refine ⟨φ.normed volume, φ.contDiff_normed, φ.nonneg_normed, ?_, φ.integral_normed⟩
  intro v hv
  rw [φ.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hv
  change -((hi-lo)/4) ≤ v-(lo+hi)/2 ∧ v-(lo+hi)/2 ≤ (hi-lo)/4 at hv
  constructor <;> linarith [hv.1, hv.2]

namespace BumpDensity
variable {lo hi : ℝ} (g : BumpDensity lo hi)

def massTo (v : ℝ) : ℝ := ∫ t in 0..v, g.density t

theorem massTo_hasDerivAt (v : ℝ) : HasDerivAt g.massTo (g.density v) v :=
  intervalIntegral.integral_hasDerivAt_right (g.smooth.continuous.intervalIntegrable _ _)
    g.smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter g.smooth.continuous.continuousAt

theorem massTo_smooth : ContDiff ℝ ∞ g.massTo := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun v => (g.massTo_hasDerivAt v).differentiableAt, ?_⟩
  rw [show deriv g.massTo = g.density from funext (fun v => (g.massTo_hasDerivAt v).deriv)]
  exact g.smooth

theorem massTo_zero {v : ℝ} (hv : 0 ≤ v) (hlo : v ≤ lo) : g.massTo v = 0 := by
  have he : EqOn g.density (fun _ => (0:ℝ)) (uIcc 0 v) := by
    rw [uIcc_of_le hv]
    intro t ht
    by_contra hn
    exact ((g.supported (subset_closure hn)).1).not_ge (ht.2.trans hlo)
  rw [massTo, intervalIntegral.integral_congr he]
  simp

theorem massTo_one (hlo : 0 ≤ lo) {v : ℝ} (hv : hi ≤ v) : g.massTo v = 1 := by
  apply (intervalIntegral.integral_eq_integral_of_support_subset ?_).trans g.unit_mass
  intro t ht
  have h := g.supported (subset_closure ht)
  exact ⟨hlo.trans_lt h.1, h.2.le.trans hv⟩

end BumpDensity

abbrev LowBump := BumpDensity 0.499 0.501
abbrev HighBump := BumpDensity 9.999 10

variable (L : LowBump) (H : HighBump)

/-- The paper's density on [0,10]. The background has mass 0.001. -/
def mixtureDensity (v : ℝ) : ℝ :=
  0.999 * (0.9 * L.density v + 0.1 * H.density v) + 0.0001

def mixtureCdf (v : ℝ) : ℝ :=
  0.999 * (0.9 * L.massTo v + 0.1 * H.massTo v) + 0.0001 * v

theorem mixture_hasDerivAt (v : ℝ) :
    HasDerivAt (mixtureCdf L H) (mixtureDensity L H v) v :=
  ((((L.massTo_hasDerivAt v).const_mul 0.9).add
    ((H.massTo_hasDerivAt v).const_mul 0.1)).const_mul 0.999).add
      (by simpa using (hasDerivAt_id v).const_mul (0.0001:ℝ))

private theorem mixture_smooth : ContDiff ℝ ∞ (mixtureCdf L H) :=
  (contDiff_const.mul ((contDiff_const.mul L.massTo_smooth).add
    (contDiff_const.mul H.massTo_smooth))).add (contDiff_const.mul contDiff_id)

theorem mixtureDensity_pos (v : ℝ) : 0 < mixtureDensity L H v := by
  unfold mixtureDensity
  linarith only [L.nonneg v, H.nonneg v]

private theorem mixture_mono : Monotone (mixtureCdf L H) := by
  apply (strictMono_of_deriv_pos (fun v => ?_)).monotone
  rw [(mixture_hasDerivAt L H v).deriv]
  exact mixtureDensity_pos L H v

theorem mixtureCdf_zero : mixtureCdf L H 0 = 0 := by simp [mixtureCdf, BumpDensity.massTo]

theorem mixtureCdf_ten : mixtureCdf L H 10 = 1 := by
  rw [mixtureCdf, L.massTo_one (by norm_num) (by norm_num), H.massTo_one (by norm_num) le_rfl]
  norm_num

/-- Clamp the CDF to its endpoint values to obtain a probability measure on the real line. -/
private def stieltjes : StieltjesFunction ℝ where
  toFun v := mixtureCdf L H (max 0 (min 10 v))
  mono' := (mixture_mono L H).comp (monotone_const.max (monotone_const.min monotone_id))
  right_continuous' _ := ((mixture_smooth L H).continuous.comp
    (continuous_const.max (continuous_const.min continuous_id))).continuousAt.continuousWithinAt

private theorem stieltjes_atBot : Tendsto (stieltjes L H) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with v hv
  change 0 = mixtureCdf L H (max 0 (min 10 v))
  rw [max_eq_left ((min_le_right _ _).trans hv), mixtureCdf_zero]

private theorem stieltjes_atTop : Tendsto (stieltjes L H) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (10:ℝ)] with v hv
  change 1 = mixtureCdf L H (max 0 (min 10 v))
  rw [min_eq_left hv, max_eq_right (by norm_num : (0:ℝ) ≤ 10), mixtureCdf_ten]

private theorem cdf_on {v : ℝ} (hv : v ∈ Icc (0:ℝ) 10) :
    valuationCdf (stieltjes L H).measure v = mixtureCdf L H v := by
  have hn := mixture_mono L H hv.1
  rw [mixtureCdf_zero] at hn
  rw [valuationCdf, measureReal_def, (stieltjes L H).measure_Iic (stieltjes_atBot L H), sub_zero]
  change (ENNReal.ofReal (mixtureCdf L H (max 0 (min 10 v)))).toReal = _
  rw [min_eq_right hv.2, max_eq_right hv.1, ENNReal.toReal_ofReal hn]

private theorem cdf_derivative {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 10) :
    HasDerivAt (valuationCdf (stieltjes L H).measure) (mixtureDensity L H v) v := by
  apply (mixture_hasDerivAt L H v).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hv.1 hv.2] with t ht
  exact cdf_on L H ht

def distribution : ValuationDistribution where
  law := (stieltjes L H).measure
  probability := (stieltjes L H).isProbabilityMeasure (stieltjes_atBot L H) (stieltjes_atTop L H)
  top := 10
  top_pos := by norm_num
  cdf_zero := (cdf_on L H (by constructor <;> norm_num)).trans (mixtureCdf_zero L H)
  cdf_top := (cdf_on L H (by constructor <;> norm_num)).trans (mixtureCdf_ten L H)
  continuousOn := (mixture_smooth L H).continuous.continuousOn.congr (fun _ hv => cdf_on L H hv)
  smoothOn := (contDiff_infty.mp (mixture_smooth L H) 2).contDiffOn.congr
    (fun _ hv => cdf_on L H (Ioo_subset_Icc_self hv))
  density_pos _ hv := (cdf_derivative L H hv).deriv ▸ mixtureDensity_pos L H _

theorem distribution_cdf {v : ℝ} (hv : v ∈ Icc (0:ℝ) 10) :
    (distribution L H).F v = mixtureCdf L H v := cdf_on L H hv

theorem distribution_density {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 10) :
    HasDerivAt (distribution L H).F (mixtureDensity L H v) v := cdf_derivative L H hv

end MV.LotteryExample
