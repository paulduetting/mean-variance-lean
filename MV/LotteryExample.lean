import MV.LotteryExampleDistribution
import MV.LotteryExampleDiscrete
import MV.ContinuumScreening
import MV.CutoffTies

/-! # The explicit Model B lottery menu in v6 Example 2

The low contract allocates with probability 3/4 at a winning price of 0.498.
The high contract allocates for sure at 2.873. Its indifference threshold
is 9.998. Only the uniform background crosses either threshold, so the two
cutoff probabilities and both moments can be computed exactly.
-/

noncomputable section
open Set MeasureTheory

namespace MV.LotteryExample

variable (L : LowBump) (H : HighBump)

private abbrev D := (distribution L H).demand

/-- CDF values at both menu thresholds and at the ceiling of the low bump. -/
theorem cdf_at_thresholds :
    (distribution L H).F 0.498 = 0.0000498 ∧ (distribution L H).F 0.501 = 0.8991501 ∧
    (distribution L H).F 9.998 = 0.9000998 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [distribution_cdf L H (by constructor <;> norm_num), mixtureCdf,
      L.massTo_zero (by norm_num) (by norm_num), H.massTo_zero (by norm_num) (by norm_num)]
    norm_num
  · rw [distribution_cdf L H (by constructor <;> norm_num), mixtureCdf,
      L.massTo_one (by norm_num) le_rfl, H.massTo_zero (by norm_num) (by norm_num)]
    norm_num
  · rw [distribution_cdf L H (by constructor <;> norm_num), mixtureCdf,
      L.massTo_one (by norm_num) (by norm_num), H.massTo_zero (by norm_num) (by norm_num)]
    norm_num

private def highCut : Quantile := ⟨0.0999002, by norm_num, by norm_num⟩
private def lowCut : Quantile := ⟨0.9999502, by norm_num, by norm_num⟩

private theorem cutoff_values : (D L H).value highCut = 9.998 ∧ (D L H).value lowCut = 0.498 := by
  obtain ⟨hl, _, hh⟩ := cdf_at_thresholds L H
  have val (v : ℝ) (hv : v ∈ Icc (0:ℝ) 10) := (distribution L H).value_upperQuantile hv
  constructor
  · have e := val 9.998 (by constructor <;> norm_num)
    rw [hh] at e
    convert e using 1
    norm_num [highCut]
  · have e := val 0.498 (by constructor <;> norm_num)
    rw [hl] at e
    convert e using 1
    norm_num [lowCut]

def menu : Schedule := twoCutoff (D L H) highCut lowCut (1/4)

theorem menu_feasible : Feasible (D L H) (menu L H) :=
  twoCutoff_feasible _ _ _ (by constructor <;> norm_num)

theorem menu_exPostIR : ExPostIR (D L H) (menu L H) := (menu_feasible L H).conditionalPrice_le

/-- On ties this version takes the lower allocation. The two bumps are strictly inside their bands. -/
def valueChoice (v : ℝ) : Choice :=
  if 9.998 < v then .certain else if 0.498 < v then .lottery else .outside

theorem menu_at_report (q : Quantile) :
    let c := valueChoice ((D L H).value q)
    (menu L H).allocation q = c.allocation ∧ (menu L H).conditionalPrice q = c.price 0.498 2.873 := by
  obtain ⟨hh, hl⟩ := cutoff_values L H
  have hi := (D L H).strictAntiOn.lt_iff_gt highCut.property q.property
  have lo := (D L H).strictAntiOn.lt_iff_gt lowCut.property q.property
  rw [hh] at hi
  rw [hl] at lo
  have hab : highCut.val < lowCut.val := by norm_num [highCut, lowCut]
  simp only [valueChoice, hi, lo]
  by_cases hq : q.val < highCut.val
  · have hq' := hq.trans hab
    norm_num [hq, hq', menu, twoCutoff, Schedule.mix, Schedule.conditionalPrice,
      posted, hl, hh, Choice.allocation, Choice.price]
  · by_cases hq' : q.val < lowCut.val
    · norm_num [hq, hq', menu, twoCutoff, Schedule.mix, Schedule.conditionalPrice,
        posted, hl, Choice.allocation, Choice.price]
    · norm_num [hq, hq', menu, twoCutoff, Schedule.mix, Schedule.conditionalPrice,
        posted, Choice.allocation, Choice.price]

/-- The two utility indifferences determine the menu thresholds even for types outside the bumps. -/
theorem menu_indifferences (v : ℝ) :
    (Choice.outside.utility 0.498 2.873 v < Choice.lottery.utility 0.498 2.873 v ↔ 0.498 < v) ∧
    (Choice.lottery.utility 0.498 2.873 v < Choice.certain.utility 0.498 2.873 v ↔ 9.998 < v) := by
  unfold Choice.utility
  norm_num [Choice.allocation, Choice.price]
  constructor <;> intro h <;> linarith

private theorem integral_of_constant_on_bump {l u a : ℝ} (g : BumpDensity l u) (f : ℝ → ℝ)
    (h : ∀ v ∈ Ioo l u, f v = a) : ∫ v, g.density v * f v = a := by
  have he (v : ℝ) : g.density v * f v = g.density v * a := by
    by_cases hv : g.density v = 0
    · simp [hv]
    · rw [h v (g.supported (subset_closure hv))]
  simp_rw [he]
  rw [integral_mul_const, g.unit_mass, one_mul]

/-- Any outcome of the low and high bump draws is exactly the outcome of the respective option. -/
theorem bump_outcomes (outcome : Choice → ℝ) :
    (∫ v, L.density v * outcome (valueChoice v)) = outcome .lottery ∧
    (∫ v, H.density v * outcome (valueChoice v)) = outcome .certain := by
  constructor
  · apply integral_of_constant_on_bump
    intro v hv
    have h₁ : ¬ 9.998 < v := by linarith only [hv.2]
    have h₂ : 0.498 < v := by linarith only [hv.1]
    simp [valueChoice, h₁, h₂]
  · apply integral_of_constant_on_bump
    intro v hv
    have h : 9.998 < v := by linarith only [hv.1]
    simp [valueChoice, h]

theorem bump_mean_contribution :
    let pay (c : Choice) := c.allocation * c.price 0.498 2.873
    0.999 * (0.9*(∫ v, L.density v * pay (valueChoice v)) +
      0.1*(∫ v, H.density v * pay (valueChoice v))) = 0.62282655 := by
  dsimp only
  obtain ⟨hl, hh⟩ := bump_outcomes L H (fun c => c.allocation * c.price 0.498 2.873)
  rw [hl, hh]
  norm_num [Choice.allocation, Choice.price]

theorem menu_moments :
    let z := (menu L H).moments .onAllocation
    z.mean = 0.6231819496 ∧ z.second = 0.9920011380758 ∧
    z.payoff 0.1 = 0.562817410023145694016 := by
  obtain ⟨hh, hl⟩ := cutoff_values L H
  have hm : ((menu L H).moments .onAllocation).mean = 0.6231819496 := by
    rw [menu, twoCutoff_mean, Demand.revenue, Demand.revenue, hh, hl]
    norm_num [highCut, lowCut]
  have hs : ((menu L H).moments .onAllocation).second = 0.9920011380758 := by
    rw [menu, twoCutoff_second _ _ _ (by norm_num [highCut, lowCut]), hh, hl]
    norm_num [highCut, lowCut]
  exact ⟨hm, hs, by rw [Moments.payoff, Moments.variance, hm, hs]; norm_num⟩

/-- The manuscript bounds the uniform background's second moment by the square of the top fee. -/
theorem manuscript_second_bound :
    let second (c : Choice) := c.allocation * (c.price 0.498 2.873)^2
    let upper := 0.999 * (0.9*(∫ v, L.density v * second (valueChoice v)) +
      0.1*(∫ v, H.density v * second (valueChoice v))) + 0.001*2.873^2
    upper = 1.0000769134 ∧ ((menu L H).moments .onAllocation).second ≤ upper := by
  dsimp only
  obtain ⟨hl, hh⟩ := bump_outcomes L H (fun c => c.allocation * (c.price 0.498 2.873)^2)
  rw [hl, hh, (menu_moments L H).2.1]
  norm_num [Choice.allocation, Choice.price]

theorem manuscript_bounds :
    let z := (menu L H).moments .onAllocation
    0.62282655 ≤ z.mean ∧ z.second ≤ 1.0000769134 ∧
    0.5228 < 0.62282655-0.1*z.second ∧ 0.62282655-0.1*z.second ≤ z.payoff 0.1 := by
  obtain ⟨hm, hs, hv⟩ := menu_moments L H
  dsimp only
  rw [hm, hs, hv]
  norm_num

/-- The sale probability above a quoted price is its upper-tail probability under the smooth law. -/
def pricePayoff (p : ℝ) : ℝ := postPayoff (1-(distribution L H).F p) p

theorem post_above_low_bump {p : ℝ} (hp : 0.501 < p) :
    let α := 1-(distribution L H).F p
    α ≤ 0.1009 ∧ pricePayoff L H p ≤ α/(0.4*(1-α)) ∧ α/(0.4*(1-α)) < 0.281 := by
  let G := distribution L H
  let α := 1-G.F p
  have he := (cdf_at_thresholds L H).2.1
  have hF := G.cdf_mono hp.le
  have ha : 0 ≤ α := sub_nonneg.mpr (G.cdf_mem p).2
  have hb : α ≤ 0.1009 := by dsimp [α, G] at *; linarith only [he, hF]
  have h₁ : α < 1 := by linarith only [hb]
  refine ⟨hb, postPayoff_le_square_bound ha h₁ p, ?_⟩
  apply (div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr h₁))).mpr
  linarith only [hb]

theorem every_price_le {p : ℝ} (hp : 0 ≤ p) : pricePayoff L H p ≤ 0.501 := by
  by_cases h : p ≤ 0.501
  · let α := 1-(distribution L H).F p
    have ha : 0 ≤ α := sub_nonneg.mpr ((distribution L H).cdf_mem p).2
    have hb : α ≤ 1 := sub_le_self _ ((distribution L H).cdf_mem p).1
    have hfail : 0 ≤ 1-α := sub_nonneg.mpr hb
    change α*p-0.1*(α*(1-α)*p^2) ≤ _
    exact (sub_le_self _ (by positivity : 0 ≤ 0.1*(α*(1-α)*p^2))).trans
      ((mul_le_of_le_one_left hp hb).trans h)
  · obtain ⟨_, hm, hu⟩ := post_above_low_bump L H (lt_of_not_ge h)
    exact (hm.trans_lt hu).le.trans (by norm_num)

theorem post_at_cutoff (q : Quantile) :
    (D L H).postedObjective 0.1 q = pricePayoff L H ((D L H).value q) := by
  rw [postedObjective_eq, Demand.revenue, pricePayoff, postPayoff, (distribution L H).cdf_demand_value q]
  ring

/-- Both tie conventions implement the price calculation for any quoted price in the support. -/
theorem price_implementation {p : ℝ} (hp : p ∈ Icc (0:ℝ) 10) :
    ∃ q : Quantile, (D L H).value q = p ∧
      ((posted (D L H) q).moments .onAllocation).payoff 0.1 = pricePayoff L H p ∧
      ((postedIncludingTie (D L H) q).moments .onAllocation).payoff 0.1 = pricePayoff L H p := by
  let G := distribution L H
  let q : Quantile := ⟨1-G.F p, sub_nonneg.mpr (G.cdf_mem p).2, sub_le_self _ (G.cdf_mem p).1⟩
  have hq : (D L H).value q = p := G.value_upperQuantile hp
  have he := (posted_payoff_eq_objective (D L H) q 0.1).trans (post_at_cutoff L H q)
  rw [hq] at he
  have hm := (postedIncludingTie_representation (D L H) q).1.moments .onAllocation
  rw [mixture_dirac] at hm
  exact ⟨q, hq, he, hm ▸ he⟩

theorem pricePayoff_above_support {p : ℝ} (hp : 10 ≤ p) : pricePayoff L H p = 0 := by
  let G := distribution L H
  have ht : G.F 10 = 1 := G.F_top
  have hf : G.F p = 1 := le_antisymm (G.cdf_mem p).2 (ht ▸ G.cdf_mono hp)
  change postPayoff (1 - G.F p) p = 0
  simp [hf, postPayoff]

theorem best_post_bound : postedValue (D L H) 0.1 ≤ 0.501 := by
  obtain ⟨q, hq, _⟩ := postedValue_attained (D L H) 0.1
  rw [hq, post_at_cutoff]
  exact every_price_le L H ((D L H).value_nonneg q)

theorem smooth_menu_gain :
    Feasible (D L H) (menu L H) ∧ ExPostIR (D L H) (menu L H) ∧
    postedValue (D L H) 0.1 < ((menu L H).moments .onAllocation).payoff 0.1 := by
  refine ⟨menu_feasible L H, menu_exPostIR L H, ?_⟩
  rw [(menu_moments L H).2.2]
  exact (best_post_bound L H).trans_lt (by norm_num)

/-- The improving menu forces each global optimizer to offer a continuum of positive allocations. -/
theorem every_optimum_continuum {m : Schedule}
    (h : OptimalAt {n | Feasible (D L H) n} (fun n => n.moments .onAllocation) 0.1 m) :
    ScreensContinuum m (Ioo 0 (lastCutoff (show Feasible (D L H) m from h.1).cutoffLaw).val) := by
  let hm : Feasible (D L H) m := h.1
  let ν := hm.cutoffLaw
  apply global_screens_continuum_of_lt (by norm_num) h
  apply lt_of_le_of_ne (firstCutoff_le_lastCutoff ν)
  intro he
  have hv := h.2 _ (menu_feasible L H)
  change ((menu L H).moments .onAllocation).payoff 0.1 ≤ (m.moments .onAllocation).payoff 0.1 at hv
  rw [hm.cutoffLaw_represents.moments .onAllocation, mixture_eq_posted_of_singleton _ ν he,
    posted_payoff_eq_objective] at hv
  obtain ⟨q, heq, hmax⟩ := postedValue_attained (D L H) 0.1
  exact (smooth_menu_gain L H).2.2.not_ge (hv.trans ((hmax _).trans_eq heq.symm))

/-- A closed existence statement supplies the two smooth bumps as well as the improving mechanism. -/
theorem example_two :
    ∃ (L : LowBump) (H : HighBump), let G := distribution L H
      Feasible G.demand (menu L H) ∧ ExPostIR G.demand (menu L H) ∧
      postedValue G.demand 0.1 ≤ 0.501 ∧ 0.5228 < ((menu L H).moments .onAllocation).payoff 0.1 ∧
      ∃ m, OptimalAt {n | Feasible G.demand n} (fun n => n.moments .onAllocation) 0.1 m ∧
        ScreensContinuum m (Ioo (0:ℝ) 1) := by
  let L := bumpBetween 0.499 0.501 (by norm_num)
  let H := bumpBetween 9.999 10 (by norm_num)
  obtain ⟨m, hm⟩ := modelB_optimizer_exists (D L H) (by norm_num : (0:ℝ) ≤ 0.1)
  obtain ⟨c, hc, halloc⟩ := every_optimum_continuum L H hm
  refine ⟨L, H, menu_feasible L H, menu_exPostIR L H, best_post_bound L H,
    ?_, m, hm, c, hc, halloc.trans (image_mono (Ioo_subset_Ioo_right (lastCutoff _).property.2))⟩
  rw [(menu_moments L H).2.2]
  norm_num

end MV.LotteryExample
