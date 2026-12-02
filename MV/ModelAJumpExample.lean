import MV.ModelACutoffJumps
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A smooth valuation law whose Model A exclusion cutoff jumps

On the valuation support [0,1] the CDF is cubic with positive density.
Three rational valuation/quantile pairs force a strict obstacle gap above
the monopoly quantile. The whole pool enters at one risk weight.
-/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV.ModelAJumpExample

/-- The cubic CDF on the support; it is extended constantly outside the support below. -/
def cubic (v : ℝ) : ℝ := ((8*v-1)^3 + 1 + v)/345

private theorem cubic_derivative (v : ℝ) :
    HasDerivAt cubic ((24*(8*v-1)^2+1)/345) v := by
  have h := ((((((hasDerivAt_id v).const_mul 8).sub_const 1).fun_pow 3).add_const 1).add (hasDerivAt_id v)).div_const 345
  convert h using 1
  simp
  ring

private theorem cubic_mono : Monotone cubic := by
  apply (strictMono_of_deriv_pos (fun v => ?_)).monotone
  rw [(cubic_derivative v).deriv]
  positivity

private theorem cubic_smooth : ContDiff ℝ 2 cubic := by unfold cubic; fun_prop

private def cdf : StieltjesFunction ℝ where
  toFun x := cubic (max 0 (min 1 x))
  mono' := cubic_mono.comp (monotone_const.max (monotone_const.min monotone_id))
  right_continuous' _ := (cubic_smooth.continuous.comp (continuous_const.max (continuous_const.min continuous_id))).continuousAt.continuousWithinAt

private theorem cdf_atBot : Tendsto cdf atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  change 0 = cubic (max 0 (min 1 x))
  rw [max_eq_left ((min_le_right _ _).trans hx)]
  norm_num [cubic]

private theorem cdf_atTop : Tendsto cdf atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  change 1 = cubic (max 0 (min 1 x))
  rw [min_eq_left hx,max_eq_right zero_le_one]
  norm_num [cubic]

private theorem cdf_on {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : valuationCdf cdf.measure x = cubic x := by
  have hx0 : 0 ≤ cubic x := (show cubic 0 = 0 by norm_num [cubic]) ▸ cubic_mono hx.1
  rw [valuationCdf,measureReal_def,cdf.measure_Iic cdf_atBot,sub_zero]
  change (ENNReal.ofReal (cubic (max 0 (min 1 x)))).toReal = cubic x
  rw [min_eq_right hx.2,max_eq_right hx.1,ENNReal.toReal_ofReal hx0]

/-- An actual valuation probability law meeting all Section 2 assumptions. -/
def distribution : ValuationDistribution where
  law := cdf.measure
  probability := cdf.isProbabilityMeasure cdf_atBot cdf_atTop
  top := 1
  top_pos := zero_lt_one
  cdf_zero := (cdf_on ⟨le_rfl,zero_le_one⟩).trans (by norm_num [cubic])
  cdf_top := (cdf_on ⟨zero_le_one,le_rfl⟩).trans (by norm_num [cubic])
  continuousOn := cubic_smooth.continuous.continuousOn.congr (fun _ h => cdf_on h)
  smoothOn := cubic_smooth.contDiffOn.congr (fun _ h => cdf_on (Ioo_subset_Icc_self h))
  density_pos x hx := by
    have he : valuationCdf cdf.measure =ᶠ[𝓝 x] cubic := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
      exact cdf_on ht
    rw [((cubic_derivative x).congr_of_eventuallyEq he).deriv]
    positivity

theorem distribution_cdf {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : distribution.F x = cubic x := cdf_on hx

private theorem quantile_value {q x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : 1-cubic x = q) :
    distribution.demand.value q = x := by
  have h := distribution.value_upperQuantile hx
  rwa [distribution_cdf hx,he] at h

private theorem monopoly_before_gap : distribution.demand.monopolyQuantile.val < 319/320 := by
  let D := distribution.demand
  have hv : D.value (319/320) = 3/32 := quantile_value (by constructor <;> norm_num) (by norm_num [cubic])
  have htest : D.value (211/230) = 1/2 := quantile_value (by constructor <;> norm_num) (by norm_num [cubic])
  have hR := D.monopolyQuantile_spec.1 (⟨211/230,by constructor <;> norm_num⟩ : Quantile)
  change (211/230)*D.value (211/230) ≤ D.monopolyQuantile.val * D.value D.monopolyQuantile at hR
  rw [htest] at hR
  by_contra! h
  have low := D.strictAntiOn.antitoneOn (show (319/320:ℝ) ∈ Icc 0 1 by constructor <;> norm_num) D.monopolyQuantile.property h
  rw [hv] at low
  have top := mul_le_of_le_one_left (D.value_nonneg D.monopolyQuantile) D.monopolyQuantile.property.2
  linarith

/-- The obstacle strictly exceeds its convex envelope at the type with valuation 3/32. -/
theorem gap : distribution.demand.reciprocalEnvelope (319/320) < distribution.demand.reciprocalObstacle (319/320) := by
  let D := distribution.demand
  let a : ℝ := 58691/58880
  let b : ℝ := 319/320
  let d : ℝ := 11741/11776
  have ha : a ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num [a]
  have hd : d ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num [d]
  have hab : a < b := by norm_num [a,b]
  have hbd : b < d := by norm_num [b,d]
  have hA : D.reciprocalObstacle a = 64/7 := by
    rw [Demand.reciprocalObstacle,if_neg (by norm_num [a]),
      quantile_value (x := 7/64) (by constructor <;> norm_num) (by norm_num [cubic,a])]
    norm_num
  have hB : D.reciprocalObstacle b = 32/3 := by
    rw [Demand.reciprocalObstacle,if_neg (by norm_num [b]),
      quantile_value (x := 3/32) (by constructor <;> norm_num) (by norm_num [cubic,b])]
    norm_num
  have hE : D.reciprocalObstacle d = 64/5 := by
    rw [Demand.reciprocalObstacle,if_neg (by norm_num [d]),
      quantile_value (x := 5/64) (by constructor <;> norm_num) (by norm_num [cubic,d])]
    norm_num
  have hconv := D.reciprocalEnvelope_isMinorant.1.secant_mono_aux1 ha hd hab hbd
  have hCa := (D.reciprocalEnvelope_isMinorant.2 a ha).trans_eq hA
  have hCd := (D.reciprocalEnvelope_isMinorant.2 d hd).trans_eq hE
  change D.reciprocalEnvelope b < D.reciprocalObstacle b
  rw [hB]
  dsimp [a,b,d] at hCa hCd hconv ⊢
  linarith only [hCa,hCd,hconv]

/-- For this smooth law the least root jumps strictly across quantile 319/320. -/
theorem exclusion_jumps :
    ∃ l : ℝ, 0 < l ∧ distribution.demand.modelAExclusion l < 319/320 ∧
      319/320 < sSup (distribution.demand.scalarRoots l) ∧ ¬ ContinuousAt distribution.demand.modelAExclusion l :=
  distribution.demand.modelAExclusion_jump_of_gap ⟨monopoly_before_gap,by norm_num⟩ gap

end MV.ModelAJumpExample
