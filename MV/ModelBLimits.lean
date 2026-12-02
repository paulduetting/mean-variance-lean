import MV.HighRiskTrade
import MV.LowRiskSchedule

/-! # Corollary 8 from the Section 2 valuation distribution

All limits quantify over arbitrary selections of global optimizers. The price
supremum is over all trading reports, including the highest valuation and
possible choices at the exclusion boundary.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

/-- The supremum of conditional prices over quantiles that trade with positive probability. -/
def Schedule.tradingPriceSup (m : Schedule) : ℝ :=
  sSup ((fun q : Quantile => m.conditionalPrice q) '' {q : Quantile | 0 < m.allocation q})

theorem Feasible.tradingPriceSup_eq_top {D : Demand} {m : Schedule} (hm : Feasible D m)
    (hx : 0 < m.allocation 0) : m.tradingPriceSup = m.conditionalPrice 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨⊥,hx,rfl⟩,?_⟩
  rintro _ ⟨q,_,rfl⟩
  exact hm.conditionalPrice_antitoneOn (left_mem_Icc.mpr zero_le_one) q.property q.property.1

variable {D : Demand} {m : ℝ → Schedule}

/-- In the original representative, the top type pays the mean price of the optimal cutoff law. -/
theorem IsModelBOptimalSelection.tradingPriceSup_eq (h : IsModelBOptimalSelection D m) {k : ℝ} (hk : 0 < k) :
    (m k).tradingPriceSup = fullServicePrice D (h.cutoffLaw k) := by
  let hm : Feasible D (m k) := (h k hk).1
  let ν := h.cutoffLaw k
  have hs := (canonical_auxiliary_of_global hk (h k hk)).1
  have hx := (optimal_at_own_benchmark hk (h k hk)).top_allocation hs
  obtain ⟨hn,hp⟩ := mixture_before_first D ν (q := ⊥) (lt_of_le_of_lt bot_le (h.monopoly_lt_first hk))
  have hu := hm.cutoffLaw_utility (⊥ : Quantile)
  have he : ν = hm.cutoffLaw := dif_pos hk
  rw [← he] at hu
  change D.value 0*(m k).allocation 0-(m k).payment 0 = D.value 0*(mixture D ν).allocation 0-(mixture D ν).payment 0 at hu
  change (mixture D ν).allocation 0 = 1 at hn
  change (mixture D ν).payment 0 = fullServicePrice D ν at hp
  rw [hx,hn,hp] at hu
  rw [hm.tradingPriceSup_eq_top (by rw [hx]; norm_num),Schedule.conditionalPrice,hx,div_one]
  linarith only [hu]

theorem IsModelBOptimalSelection.mean_atTop (h : IsModelBOptimalSelection D m) :
    Tendsto (fun k => ((m k).moments .onAllocation).mean) atTop (𝓝 0) := by
  have ht := ((continuous_mixture_mean D).tendsto _).comp h.cutoffLaw_atTop
  have he : ((mixture D (diracCutoff ⊤)).moments .onAllocation).mean = 0 := by
    rw [mixture_dirac,posted_mean]
    exact show (1:ℝ)*D.value 1=0 by rw [D.bottom,mul_zero]
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  exact congrArg Moments.mean ((h.represents hk).moments _).symm

theorem IsModelBOptimalSelection.variance_atTop (h : IsModelBOptimalSelection D m) :
    Tendsto (fun k => ((m k).moments .onAllocation).variance) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.mean_atTop
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact (show Feasible D (m k) from (h k hk).1).variance_nonneg _
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with k hk
    let hm : Feasible D (m k) := (h k (zero_lt_one.trans hk)).1
    have hz := (h k (zero_lt_one.trans hk)).2 _ (posted_feasible D ⊥)
    have hnull : ((posted D ⊥).moments .onAllocation).payoff k = 0 := by
      rw [posted_payoff]; change 0*D.value 0-k*(0*(1-0)*(D.value 0)^2)=0; ring
    rw [hnull,Moments.payoff] at hz
    linarith only [hz,mul_nonneg (sub_nonneg.mpr hk.le) (hm.variance_nonneg .onAllocation)]

theorem IsModelBOptimalSelection.tradingPriceSup_atTop (h : IsModelBOptimalSelection D m) :
    Tendsto (fun k => (m k).tradingPriceSup) atTop (𝓝 0) := by
  have ht := ((continuous_fullServicePrice D).tendsto _).comp h.cutoffLaw_atTop
  rw [fullServicePrice_dirac,show D.value (⊤ : Quantile)=0 from D.bottom] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  exact (h.tradingPriceSup_eq hk).symm

/-- At every buyer quantile below one, truthful surplus tends to the buyer's valuation. -/
theorem IsModelBOptimalSelection.truthfulUtility_atTop (h : IsModelBOptimalSelection D m)
    (q : Quantile) (hq : q.val < 1) : Tendsto (fun k => (m k).truthfulUtility D q) atTop (𝓝 (D.value q)) := by
  have hp : Tendsto (fun k => (m k).payment q) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.tradingPriceSup_atTop
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
      exact (show Feasible D (m k) from (h k hk).1).payment_nonneg q
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
      let hm : Feasible D (m k) := (h k hk).1
      have hx := (optimal_at_own_benchmark hk (h k hk)).top_allocation (canonical_auxiliary_of_global hk (h k hk)).1
      rw [hm.tradingPriceSup_eq_top (by rw [hx]; norm_num),← hm.conditionalPrice_mul_allocation q]
      calc
        _ ≤ (m k).conditionalPrice q * 1 := mul_le_mul_of_nonneg_left (hm.allocation_mem q).2 (hm.conditionalPrice_mem q).1
        _ ≤ _ := by simpa only [mul_one] using hm.conditionalPrice_antitoneOn (left_mem_Icc.mpr zero_le_one) q.property q.property.1
  simpa only [mul_one,sub_zero,Schedule.truthfulUtility] using ((h.allocation_atTop q hq).const_mul (D.value q)).sub hp

/-- All clauses of Corollary 8, including genuine L¹ convergence under unrestricted demand. -/
theorem ValuationDistribution.modelB_comparative_limits (G : ValuationDistribution) :
    (∀ (k l : ℝ) (a b : Schedule), 0 ≤ k → k < l →
      OptimalAt {n | Feasible G.demand n} (fun n => n.moments .onAllocation) k a →
      OptimalAt {n | Feasible G.demand n} (fun n => n.moments .onAllocation) l b →
      (b.moments .onAllocation).mean ≤ (a.moments .onAllocation).mean ∧
      (b.moments .onAllocation).variance ≤ (a.moments .onAllocation).variance) ∧
    ∀ m : ℝ → Schedule, IsModelBOptimalSelection G.demand m →
      let n := posted G.demand G.demand.monopolyQuantile
      Tendsto (fun k => eLpNorm ((m k).allocation-n.allocation) 1 quantileMeasure) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun k => eLpNorm ((m k).payment-n.payment) 1 quantileMeasure) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun k => ((m k).moments .onAllocation).mean) atTop (𝓝 0) ∧
      Tendsto (fun k => ((m k).moments .onAllocation).variance) atTop (𝓝 0) ∧
      Tendsto (fun k => (m k).tradeProbability) atTop (𝓝 1) ∧
      (∀ q : Quantile, q.val < 1 → Tendsto (fun k => (m k).allocation q) atTop (𝓝 1)) ∧
      Tendsto (fun k => (m k).tradingPriceSup) atTop (𝓝 0) := by
  refine ⟨?_,fun _ h => ⟨h.l1_at_zero.1,h.l1_at_zero.2,h.mean_atTop,h.variance_atTop,
    h.tradeProbability_atTop,h.allocation_atTop,h.tradingPriceSup_atTop⟩⟩
  intro k l a b hk hkl ha hb
  have he := schedule_tradeoff G.demand .onAllocation hk hkl ha hb
  exact ⟨he.2.2.2,he.1⟩

end MV
