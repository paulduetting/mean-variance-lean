import MV.ModelABuyerStatics
import MV.ModelACutoffJumps

/-! # Corollaries 3–5 for the Model A optimum under the Section 2 valuation law -/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV.ValuationDistribution

/-- Corollary 3. The exclusion boundary and normalizer rise strictly. Full trade ends at the same quantile for every weight. -/
theorem modelA_allocation_statics (G : ValuationDistribution) :
    let D := G.demand
    StrictMonoOn D.modelAExclusion (Ioi 0) ∧
    StrictMonoOn (fun k => D.slopePrimitive (D.modelAExclusion k)) (Ioi 0) ∧
    (∀ q : Quantile, MonotoneOn (fun k => (D.modelAContract k).allocation q) (Ioi 0)) ∧
    (∀ k : ℝ, 0 < k → ∀ q : Quantile, (D.modelAContract k).allocation q = 1 ↔ q.val ≤ D.monopolyQuantile.val) ∧
    (∀ k : ℝ, 0 < k → (ContinuousAt D.modelAExclusion k ↔ D.modelAExclusion k = sSup (D.scalarRoots k))) := by
  let D := G.demand
  exact ⟨D.modelAExclusion_strictMono,D.modelA_normalizer_strictMono,D.modelA_allocation_monotone,
    fun _ hk => D.modelAContract_full_iff hk,fun _ hk => D.modelAExclusion_continuousAt_iff hk⟩

/-- Corollary 4. Trade, gross allocated value and truthful utility increase weakly.
The full-allocation fee falls strictly and each screened type's fee moves in both directions. -/
theorem modelA_buyer_statics (G : ValuationDistribution) :
    let D := G.demand
    MonotoneOn (fun k => (D.modelAContract k).tradeProbability) (Ioi 0) ∧
    MonotoneOn (fun k => (D.modelAContract k).grossAllocatedValue D) (Ioi 0) ∧
    (∀ q : Quantile, MonotoneOn (fun k => (D.modelAContract k).truthfulUtility D q) (Ioi 0)) ∧
    StrictAntiOn D.fullAllocationFee (Ioi 0) ∧
    (∀ q : Quantile, q.val ∈ Ioo D.monopolyQuantile.val 1 →
      ¬ MonotoneOn (fun k => (D.modelAContract k).payment q) (Ioi 0) ∧
      ¬ AntitoneOn (fun k => (D.modelAContract k).payment q) (Ioi 0)) := by
  let D := G.demand
  exact ⟨D.modelA_trade_monotone,D.modelA_grossValue_monotone,D.modelA_truthfulUtility_monotone,
    D.fullAllocationFee_strictAnti,fun _ hq => D.modelA_screened_payment_nonmonotone hq⟩

/-- Corollary 5. At low risk the monopoly post is the a.e. limit. At high risk trade tends to one
and the supremum of interim fees over the entire closed interval tends to zero. -/
theorem modelA_comparative_limits (G : ValuationDistribution) :
    let D := G.demand
    let post := posted D D.monopolyQuantile
    Tendsto D.modelAExclusion (𝓝[>] (0:ℝ)) (𝓝 D.monopolyQuantile.val) ∧
    (∀ᵐ q ∂quantileMeasure,
      Tendsto (fun k => (D.modelAContract k).allocation q) (𝓝[>] (0:ℝ)) (𝓝 (post.allocation q)) ∧
      Tendsto (fun k => (D.modelAContract k).payment q) (𝓝[>] (0:ℝ)) (𝓝 (post.payment q))) ∧
    Tendsto (fun k => ((D.modelAContract k).moments .unconditional).mean) (𝓝[>] (0:ℝ)) (𝓝 (D.revenue D.monopolyQuantile)) ∧
    Tendsto D.modelAExclusion atTop (𝓝 1) ∧
    (∀ q : Quantile, q.val < 1 → Tendsto (fun k => (D.modelAContract k).allocation q) atTop (𝓝 1)) ∧
    Tendsto (fun k => (D.modelAContract k).tradeProbability) atTop (𝓝 1) ∧
    Tendsto (fun k => (D.modelAContract k).feeSup) atTop (𝓝 0) := by
  let D := G.demand
  exact ⟨D.modelAExclusion_at_zero,D.modelAContract_ae_at_zero,D.modelA_mean_at_zero,D.modelAExclusion_atTop,
    D.modelA_allocation_atTop,D.modelA_trade_atTop,D.modelA_feeSup_atTop⟩

end MV.ValuationDistribution
