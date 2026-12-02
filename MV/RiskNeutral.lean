import MV.ConditionalTransfers
import MV.PostedGuarantee

/-! # The monopoly benchmark and the utility quantifier

Linear utility always admits a posted optimum, including distributions for
which Proposition 4 supplies a strictly concave utility with a lottery gain.
At zero variance weight both payment rules attain the same monopoly revenue.
-/

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace MV

theorem Feasible.mean_le_monopoly {D : Demand} {m : Schedule} (hm : Feasible D m) (rule : PayRule) :
    (m.moments rule).mean ≤ D.revenue D.monopolyQuantile := by
  rw [hm.cutoffLaw_represents.moments rule, mixture_mean]
  simpa using integral_mono (D.continuousOn_revenue.restrict.integrable_of_hasCompactSupport
    (μ := (hm.cutoffLaw : Measure Quantile)) (HasCompactSupport.of_compactSpace _))
    (integrable_const (D.revenue D.monopolyQuantile)) D.monopolyQuantile_spec.1

/-- The zero-weight equality in Proposition 2. -/
theorem optimalValue_zero (D : Demand) (rule : PayRule) :
    optimalValue D rule 0 = D.revenue D.monopolyQuantile := by
  let m : {n : Schedule // Feasible D n} := ⟨posted D D.monopolyQuantile, posted_feasible _ _⟩
  letI : Nonempty {n : Schedule // Feasible D n} := ⟨m⟩
  have bound (n : {n : Schedule // Feasible D n}) : (n.val.moments rule).payoff 0 ≤ D.revenue D.monopolyQuantile := by
    simpa [Moments.payoff] using n.property.mean_le_monopoly rule
  have hbd : BddAbove (range fun n : {n : Schedule // Feasible D n} => (n.val.moments rule).payoff 0) := by
    refine ⟨D.revenue D.monopolyQuantile, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact bound n
  refine le_antisymm (ciSup_le bound) ?_
  have he := le_ciSup hbd m
  simpa only [m, posted_payoff, zero_mul, sub_zero, optimalValue] using he

/-- Linear utility attains the same value for every admissible conditional implementation. -/
theorem ConditionalTransfers.expectedUtility_id {D : Demand} {m : Schedule} (hm : Feasible D m)
    (K : ConditionalTransfers m) : K.expectedUtility id = (m.moments .onAllocation).mean := by
  simp only [ConditionalTransfers.expectedUtility, id_eq, sub_zero, zero_add, Schedule.moments]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
  let t : Quantile := ⟨q, hq⟩
  change m.allocation t * (∫ z : ℝ≥0, (z : ℝ) ∂(K.law t)) = m.payment t
  rcases (hm.allocation_mem t).1.eq_or_lt with hx | hx
  · simp [← hx, hm.payment_zero_of_no_allocation t hx.symm]
  · rw [K.mean_on_trade t hx]
    unfold Schedule.conditionalPrice
    field_simp

/-- On every demand, the monopoly post dominates all mechanisms for this one utility. -/
theorem monopoly_posted_linear_eu (D : Demand) (m : Schedule) (hm : Feasible D m) (K : ConditionalTransfers m) :
    K.expectedUtility id ≤ (postedTransfers D D.monopolyQuantile).expectedUtility id := by
  rw [K.expectedUtility_id hm, (postedTransfers D D.monopolyQuantile).expectedUtility_id (posted_feasible _ _),
    posted_mean]
  exact hm.mean_le_monopoly .onAllocation

end MV
