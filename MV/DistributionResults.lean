import MV.DistributionTransport
import MV.ExpectedUtilityBoundary
import MV.PostedGuarantee
import MV.MeanVarianceBoundary
import MV.AuxiliaryEnvelope

/-! # Distributional results from the valuation-law primitives of v6 -/

noncomputable section

open Set

namespace MV.ValuationDistribution

/-- Proposition 3 with the original valuation distribution as input. -/
theorem posted_guarantee (G : ValuationDistribution) {lam : ℝ} (hl : 0 < lam) :
    3 / 16 * optimalValue G.demand .unconditional lam ≤ postedValue G.demand lam ∧
      3 / 16 * optimalValue G.demand .onAllocation lam ≤ 3 / 16 * optimalValue G.demand .unconditional lam :=
  posted_guarantee_values G.demand hl

/-- Proposition 4 with the rightmost monopoly quantile of the inverse demand induced by the given law. -/
theorem posted_eu_iff (G : ValuationDistribution) :
    (∀ U : ℝ → ℝ, AdmissibleUtility U → ∃ t : Quantile, ExPostIR G.demand (posted G.demand t) ∧
      ∀ m : Schedule, Feasible G.demand m → ∀ K : ConditionalTransfers m,
        K.expectedUtility U ≤ (postedTransfers G.demand t).expectedUtility U) ↔
      ConcaveOn ℝ (Icc G.demand.monopolyQuantile.1 1) G.demand.revenue :=
  posted_eu_iff_tail_concave G.demand

/-- The three equivalent distributional conditions in v6 Theorem 5. -/
theorem meanVariance_boundary (G : ValuationDistribution) : List.TFAE
    [G.demand.PostedOptimalAtEveryWeight, ConcaveOn ℝ (Icc G.demand.monopolyQuantile.1 1) G.demand.revenue,
      EqOn G.demand.revenueMajorant G.demand.revenue (Icc G.demand.monopolyQuantile.1 1)] :=
  meanVariance_distributional_boundary G.demand

/-- One fixed lottery and a uniform strict advantage throughout an open interval, from Section 2. -/
theorem meanVariance_gain_interval (G : ValuationDistribution)
    (hbad : ¬ ConcaveOn ℝ (Icc G.demand.monopolyQuantile.1 1) G.demand.revenue) :
    ∃ L H : ℝ, 0 < L ∧ L < H ∧ ∃ a b : Quantile, a < b ∧ ∃ w ∈ Ioo (0 : ℝ) 1,
      Feasible G.demand (twoCutoff G.demand a b w) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ lam ∈ Ioo L H,
        postedValue G.demand lam + δ < ((twoCutoff G.demand a b w).moments .onAllocation).payoff lam :=
  exists_open_interval_twoCutoff_gain G.demand hbad

/-- Theorem 2, the unique auxiliary path and its envelope, directly from the valuation law. -/
theorem auxiliary_optimizer_path (G : ValuationDistribution) :
    (∀ s : ℝ, 0 < s → ∃! ν : CutoffLaw, IsAuxiliaryOptimal G.demand s (mixture G.demand ν)) ∧
    ContinuousOn G.demand.auxiliaryMean (Ioi (0 : ℝ)) ∧ Monotone G.demand.auxiliaryMean ∧
    ∀ s : ℝ, 0 < s → HasDerivAt (auxiliaryValue G.demand) (2*G.demand.auxiliaryMean s) s :=
  ⟨fun _ hs => auxiliary_optimizer_existsUnique G.demand hs,G.demand.continuousOn_auxiliaryMean,
    G.demand.auxiliaryMean_monotone, fun _ hs => hasDerivAt_auxiliaryValue G.demand hs⟩

/-- Theorem 2, the attained outer formula, global optimizer equivalence and mean consistency. -/
theorem modelB_scalar_reduction (G : ValuationDistribution) {lam : ℝ} (hl : 0 < lam) :
    (∃ s ∈ outerInterval G.demand lam, IsMaxOn (outerObjective G.demand lam) (outerInterval G.demand lam) s ∧
      optimalValue G.demand .onAllocation lam = lam*outerObjective G.demand lam s) ∧
    (∀ m : Schedule, OptimalAt {n | Feasible G.demand n} (fun n => n.moments .onAllocation) lam m ↔
      ∃ s ∈ outerInterval G.demand lam, IsMaxOn (outerObjective G.demand lam) (outerInterval G.demand lam) s ∧
        IsAuxiliaryOptimal G.demand s m) ∧
    ∀ s ∈ outerInterval G.demand lam, IsMaxOn (outerObjective G.demand lam) (outerInterval G.demand lam) s →
      s = 1/(2*lam)+G.demand.auxiliaryMean s :=
  ⟨scalar_reduction_attained G.demand hl,modelB_optimal_iff_auxiliary_at_outer G.demand hl,
    fun s _ hmax => (global_and_consistent_of_outer hl hmax (G.demand.auxiliaryLaw_optimal s)).2⟩

end MV.ValuationDistribution
