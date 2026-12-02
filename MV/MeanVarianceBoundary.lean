import MV.MeanVarianceTangent
import MV.RevenueMajorant
import Mathlib.Tactic.TFAE

/-! # The exact distributional boundary in Theorem 5

The three conditions concern all positive risk weights. When they fail, one
fixed feasible lottery has a uniformly positive advantage over the entire
posted class throughout a nonempty open interval of weights.
-/

noncomputable section

open Set Topology

namespace MV

def Demand.PostedOptimalAtEveryWeight (D : Demand) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ t : Quantile,
    OptimalAt {m | Feasible D m} (fun m => m.moments .onAllocation) lam (posted D t)

/-- The mean–variance equivalence concerns the full feasible class at every positive weight. -/
theorem postedMV_iff_tail_concave (D : Demand) :
    D.PostedOptimalAtEveryWeight ↔ ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue := by
  constructor
  · intro h
    apply tail_concave_of_twoCutoff_dominance
    intro lam hl
    obtain ⟨t, ht⟩ := h lam hl
    exact ⟨t, dominatesTwoCutoffsMV_of_optimal ht⟩
  · exact fun hc _ hl => tail_posted_optimal D hc hl.le

/-- Theorem 5, conditions (1), (2) and (3), in the order of v6. -/
theorem meanVariance_distributional_boundary (D : Demand) : List.TFAE
    [D.PostedOptimalAtEveryWeight, ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue,
      EqOn D.revenueMajorant D.revenue (Icc D.monopolyQuantile.1 1)] := by
  tfae_have 1 ↔ 2 := postedMV_iff_tail_concave D
  tfae_have 2 ↔ 3 := tail_concave_iff_majorant_agrees D
  tfae_finish

/-- When no post dominates two-cutoff schedules, a nondegenerate two-cutoff
schedule strictly improves on the attained maximum over all posts. -/
theorem exists_twoCutoff_MV_gain (D : Demand) {lam : ℝ} (hno : ¬ ∃ t, DominatesTwoCutoffsMV D lam t) :
    ∃ a b : Quantile, a < b ∧ ∃ w ∈ Ioo (0 : ℝ) 1, Feasible D (twoCutoff D a b w) ∧
      postedValue D lam < ((twoCutoff D a b w).moments .onAllocation).payoff lam := by
  obtain ⟨t, hv, hbest⟩ := postedValue_attained D lam
  have hn : ¬ DominatesTwoCutoffsMV D lam t := fun h => hno ⟨t, h⟩
  unfold DominatesTwoCutoffsMV at hn
  push Not at hn
  obtain ⟨a, b, hab, w, hw, hgain⟩ := hn
  have hall (q : Quantile) := (hbest q).trans_lt hgain
  have hlt : a < b := lt_of_le_of_ne hab (fun e => by have h := hall a; simp [← e, posted_payoff_eq_objective] at h)
  have h0 : 0 < w := lt_of_le_of_ne hw.1 (fun e => by have h := hall b; simp [← e, posted_payoff_eq_objective] at h)
  have h1 : w < 1 := lt_of_le_of_ne hw.2 (fun e => by have h := hall a; simp [e, posted_payoff_eq_objective] at h)
  exact ⟨a, b, hlt, w, ⟨h0,h1⟩, twoCutoff_feasible D a b hw, hv.trans_lt hgain⟩

/-- The strict-gain clause of Theorem 5. The endpoints, two cutoffs, mixing weight
and positive lower bound on the payoff gain are fixed for the whole interval. -/
theorem exists_open_interval_twoCutoff_gain (D : Demand)
    (hbad : ¬ ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue) :
    ∃ L H : ℝ, 0 < L ∧ L < H ∧ ∃ a b : Quantile, a < b ∧ ∃ w ∈ Ioo (0 : ℝ) 1,
      Feasible D (twoCutoff D a b w) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ lam ∈ Ioo L H,
        postedValue D lam + δ < ((twoCutoff D a b w).moments .onAllocation).payoff lam := by
  have hn : ¬ ∀ lam : ℝ, 0 < lam → ∃ t, DominatesTwoCutoffsMV D lam t :=
    fun h => hbad (tail_concave_of_twoCutoff_dominance D h)
  push Not at hn
  obtain ⟨lam, hl, hno⟩ := hn
  obtain ⟨a, b, hab, w, hw, hm, hgap⟩ := exists_twoCutoff_MV_gain D (fun ⟨t, ht⟩ => hno t ht)
  let z := (twoCutoff D a b w).moments .onAllocation
  let δ := (z.payoff lam - postedValue D lam) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hgap)
  have hδ' : postedValue D lam + δ < z.payoff lam := by dsimp only [δ]; linarith
  have hop : IsOpen {k : ℝ | postedValue D k + δ < z.payoff k} :=
    isOpen_lt ((continuous_postedValue D).add continuous_const) (continuous_const.sub (continuous_id.mul continuous_const))
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hop.mem_nhds hδ')
  have hlow : max l (lam/2) < lam := max_lt hlu.1 (by linarith)
  refine ⟨max l (lam/2), u, (half_pos hl).trans_le (le_max_right _ _), hlow.trans hlu.2,
    a, b, hab, w, hw, hm, δ, hδ, fun k hk => ?_⟩
  exact hsub ⟨(le_max_left _ _).trans_lt hk.1, hk.2⟩

end MV
