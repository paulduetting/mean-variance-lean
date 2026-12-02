import MV.Representation
import MV.ModelB
import MV.ExpectedUtility
import MV.ComparativeStatics

/-! # Posted prices among all pointwise IC and interim-IR schedules

The rightmost monopoly quantile is selected even when revenue maximizers tie.
The cutoff law is constructed from each competitor inside the proofs.
-/

noncomputable section

open Set MeasureTheory

namespace MV

/-- Monopoly cutoffs maximize ordinary posted-price revenue. -/
def Demand.IsMonopoly (D : Demand) (t : Quantile) : Prop :=
  ∀ b : Quantile, D.revenue b ≤ D.revenue t

private theorem exists_rightmost_monopoly (D : Demand) :
    ∃ r : Quantile, D.IsMonopoly r ∧ ∀ t : Quantile, D.IsMonopoly t → t ≤ r := by
  let S := {t : Quantile | D.IsMonopoly t}
  have hR : Continuous (fun t : Quantile => D.revenue t) := D.continuousOn_revenue.restrict
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set Quantile).Nonempty)
    hR.continuousOn
  have hne : S.Nonempty := ⟨b, fun t => hb (mem_univ t)⟩
  have hclosed : IsClosed S := by
    have heq : S = ⋂ b : Quantile, {t : Quantile | D.revenue b ≤ D.revenue t} := by
      ext t; simp [S, Demand.IsMonopoly]
    rw [heq]
    exact isClosed_iInter fun b => isClosed_le (continuous_const (y := D.revenue b)) hR
  obtain ⟨r, hr, hright⟩ := hclosed.isCompact.exists_isMaxOn hne
    (continuous_subtype_val : Continuous ((↑) : Quantile → ℝ)).continuousOn
  exact ⟨r, hr, fun _ ht => hright ht⟩

/-- The rightmost revenue-maximizing quantile `a_m` of Section 2. -/
def Demand.monopolyQuantile (D : Demand) : Quantile := (exists_rightmost_monopoly D).choose

theorem Demand.monopolyQuantile_spec (D : Demand) : D.IsMonopoly D.monopolyQuantile ∧
    ∀ t : Quantile, D.IsMonopoly t → t ≤ D.monopolyQuantile :=
  (exists_rightmost_monopoly D).choose_spec

/-- A.e. agreement of the interim schedule preserves expected utility for every utility function. -/
theorem Schedule.AgreesAE.expectedUtilityB {m n : Schedule} (h : m.AgreesAE n) (U : ℝ → ℝ) :
    m.expectedUtilityB U = n.expectedUtilityB U := by
  unfold Schedule.expectedUtilityB
  apply congrArg (U 0 + ·) (integral_congr_ae _)
  filter_upwards [h.allocation, h.payment] with q hx hp
  simp [Schedule.conditionalPrice, hx, hp]

/-- Lemma 2's mean bound for every feasible mechanism under regularity. -/
theorem Feasible.mean_le_revenue_at_trade {D : Demand} {m : Schedule} (h : Feasible D m)
    (hR : D.Regular) (rule : PayRule) : (m.moments rule).mean ≤ D.revenue m.tradeProbability := by
  rw [h.cutoffLaw_represents.moments rule, h.cutoffLaw_represents.tradeProbability]
  exact mixture_mean_le_revenue D h.cutoffLaw (D.concaveOn_revenue_of_regular hR) rule

/-- Theorem 4 in the paper's quantile primitives, for every feasible schedule. -/
theorem regular_posted_optimal (D : Demand) (hR : D.Regular) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ t : Quantile, OptimalAt {m | Feasible D m} (fun m => m.moments .onAllocation) lam (posted D t) := by
  obtain ⟨t, ht⟩ := regular_posted_optimal_for_mixtures D hR hlam
  refine ⟨t, posted_feasible D t, fun m (hm : Feasible D m) => ?_⟩
  simpa only [← hm.cutoffLaw_represents.moments .onAllocation] using ht hm.cutoffLaw

/-- Theorem 5, sufficiency of concavity from the rightmost monopoly quantile to one. -/
theorem tail_posted_optimal (D : Demand) (hR : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ t : Quantile, OptimalAt {m | Feasible D m} (fun m => m.moments .onAllocation) lam (posted D t) := by
  obtain ⟨t, ht⟩ := tail_posted_optimal_for_mixtures D D.monopolyQuantile
    (fun b _ => D.monopolyQuantile_spec.1 b) hR hlam
  refine ⟨t, posted_feasible D t, fun m (hm : Feasible D m) => ?_⟩
  simpa only [← hm.cutoffLaw_represents.moments .onAllocation] using ht hm.cutoffLaw

/-- The scalar objective of Theorem 4, including the no-trade endpoint. -/
def Demand.postedObjective (D : Demand) (lam a : ℝ) : ℝ :=
  D.revenue a + lam * D.revenue a ^ 2 - lam * (D.revenue a ^ 2 / a)

theorem postedObjective_eq (D : Demand) (lam a : ℝ) :
    D.postedObjective lam a = D.revenue a - lam * (a * (1 - a) * D.value a ^ 2) := by
  by_cases ha : a = 0
  · simp [ha, Demand.postedObjective, Demand.revenue]
  · unfold Demand.postedObjective Demand.revenue
    field_simp
    ring

theorem continuousOn_postedObjective (D : Demand) (lam : ℝ) :
    ContinuousOn (D.postedObjective lam) (Icc 0 1) := by
  simp_rw [show D.postedObjective lam = fun a => D.revenue a - lam * (a * (1 - a) * D.value a ^ 2)
    from funext (postedObjective_eq D lam)]
  exact D.continuousOn_revenue.sub (continuousOn_const.mul
    ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul (D.continuousOn.pow 2)))

/-- A posted cutoff solves the original design problem iff it maximizes the scalar objective. -/
theorem regular_posted_optimal_iff_scalar (D : Demand) (hR : D.Regular) {lam : ℝ} (hlam : 0 ≤ lam)
    (t : Quantile) :
    OptimalAt {m | Feasible D m} (fun m => m.moments .onAllocation) lam (posted D t) ↔
      ∀ b : Quantile, D.postedObjective lam b ≤ D.postedObjective lam t := by
  have hG (b : Quantile) : ((posted D b).moments .onAllocation).payoff lam =
      D.postedObjective lam b := (posted_payoff D b _ lam).trans (postedObjective_eq D lam b).symm
  constructor
  · intro ht b
    simpa only [← hG] using ht.2 (posted D b) (posted_feasible D b)
  · intro ht
    obtain ⟨b, hb⟩ := regular_posted_optimal D hR hlam
    refine ⟨posted_feasible D t, fun m hm => (hb.2 m hm).trans ?_⟩
    exact (hG b ▸ hG t ▸ ht b)

/-- Proposition 4, sufficiency over every deterministic conditional-payment schedule. -/
theorem tail_posted_eu_optimal (D : Demand) (hR : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue)
    (U : ℝ → ℝ) (hU : AdmissibleUtility U) :
    ∃ t : Quantile, ExPostIR D (posted D t) ∧ ∀ m : Schedule, Feasible D m →
      m.expectedUtilityB U ≤ (posted D t).expectedUtilityB U := by
  obtain ⟨t, hir, ht⟩ := tail_posted_eu_optimal_for_mixtures D D.monopolyQuantile
    (fun b _ => D.monopolyQuantile_spec.1 b) hR U hU
  refine ⟨t, hir, fun m hm => ?_⟩
  rw [hm.cutoffLaw_represents.expectedUtilityB U]
  exact ht hm.cutoffLaw

end MV
