import MV.OptimalStructure
import MV.RiskNeutral

/-! # Proposition 2: the strict value of unconditional payments

The proof uses the structure of a Model B optimizer. Fractional trade gives a
strict second-moment saving for that schedule. At a posted Model B optimizer,
a Model A variation toward the rightmost monopoly cutoff strictly improves
the first-order objective.
-/

noncomputable section
open Set MeasureTheory Filter

namespace MV

variable {D : Demand} {m : Schedule}

private theorem transfer_second_gap (h : Feasible D m) (q : Quantile) :
    PayRule.onAllocation.secondAt m q-PayRule.unconditional.secondAt m q =
      m.allocation q*(1-m.allocation q)*(m.conditionalPrice q)^2 := by
  rw [h.secondAt_eq_allocation_mul_sq q]
  change m.allocation q*(m.conditionalPrice q)^2-(m.payment q)^2 = _
  rw [← h.conditionalPrice_mul_allocation q]
  ring

private theorem integrable_transfer_gap (h : Feasible D m) :
    Integrable (fun q => m.allocation q*(1-m.allocation q)*(m.conditionalPrice q)^2) quantileMeasure :=
  ((h.contingent_second_integrable h.allocation_integrable h.payment_integrable).sub h.payment_sq_integrable).congr
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq => transfer_second_gap h ⟨q,hq⟩)

/-- The exact cost of conditioning payments on allocation, for any feasible schedule. -/
theorem Feasible.transfer_payoff_gap (h : Feasible D m) (k : ℝ) :
    (m.moments .unconditional).payoff k-(m.moments .onAllocation).payoff k =
      k*∫ q, m.allocation q*(1-m.allocation q)*(m.conditionalPrice q)^2 ∂quantileMeasure := by
  have hS : (m.moments .onAllocation).second-(m.moments .unconditional).second =
      ∫ q, m.allocation q*(1-m.allocation q)*(m.conditionalPrice q)^2 ∂quantileMeasure := by
    change (∫ q, PayRule.onAllocation.secondAt m q ∂quantileMeasure)-(∫ q, (m.payment q)^2 ∂quantileMeasure) = _
    rw [← integral_sub (h.contingent_second_integrable h.allocation_integrable h.payment_integrable) h.payment_sq_integrable]
    exact integral_congr_ae ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
      transfer_second_gap h ⟨q,hq⟩)
  rw [← hS,Moments.payoff,Moments.payoff,Moments.variance,Moments.variance,
    show (m.moments .unconditional).mean = (m.moments .onAllocation).mean from rfl]
  ring

private theorem fractional_transfer_gain {ν : CutoffLaw} {s k : ℝ} (hs : 0 < s) (hk : 0 < k)
    (ho : IsAuxiliaryOptimal D s (mixture D ν)) (hab : firstCutoff ν < lastCutoff ν) :
    ((mixture D ν).moments .onAllocation).payoff k < ((mixture D ν).moments .unconditional).payoff k := by
  let n := mixture D ν
  let gap q := n.allocation q*(1-n.allocation q)*(n.conditionalPrice q)^2
  have hn : ∀ᵐ q ∂quantileMeasure, 0 ≤ gap q :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq =>
      mul_nonneg (mul_nonneg (ho.1.allocation_mem ⟨q,hq⟩).1 (sub_nonneg.mpr (ho.1.allocation_mem ⟨q,hq⟩).2)) (sq_nonneg _)
  have hp : 0 < ∫ q, gap q ∂quantileMeasure := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn (integrable_transfer_gap ho.1)).mp he.symm
    have hd := (volume : Measure ℝ).dense_of_ae (ae_imp_of_ae_restrict hz)
    obtain ⟨q,hzero,hq⟩ := hd.exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (show (firstCutoff ν).val < (lastCutoff ν).val from hab))
    let t : Quantile := ⟨q,(firstCutoff ν).property.1.trans hq.1.le,hq.2.le.trans (lastCutoff ν).property.2⟩
    have hx := mixture_between_cutoffs D ν (q := t) hq.1 hq.2
    have hr := optimal_trading_price_mem hs ho hx.1
    have hg : 0 < gap q := mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (sq_pos_of_pos hr.1)
    exact hg.ne' (hzero t.property)
  exact sub_pos.mp ((mul_pos hk hp).trans_eq (ho.1.transfer_payoff_gap k).symm)

private theorem shorter_post_variation (D : Demand) {a t : Quantile} (hat : a ≤ t) (s : ℝ) :
    (∫ q, ((posted D t).payment q-s)*((posted D t).payment q-(posted D a).payment q) ∂quantileMeasure) =
      (s-D.value t)*(D.revenue a-D.revenue t) := by
  have hcross : (∫ q, ((posted D t).payment q-s)*((posted D t).payment q-(posted D a).payment q) ∂quantileMeasure) =
      ∫ q, (D.value t-s)*((posted D t).payment q-(posted D a).payment q) ∂quantileMeasure := by
    apply integral_congr_ae (.of_forall fun q => ?_)
    by_cases hq : q < t.val
    · simp [posted,hq]
    · have hqa : ¬ q < a.val := fun hh => hq (lt_of_lt_of_le hh hat)
      simp [posted,hq,hqa]
  rw [hcross,integral_const_mul,integral_sub (posted_feasible D t).payment_integrable (posted_feasible D a).payment_integrable]
  change (D.value t-s)*(((posted D t).moments .unconditional).mean-((posted D a).moments .unconditional).mean) = _
  rw [posted_mean,posted_mean]
  ring

theorem strict_value_of_unconditional_payments (D : Demand) {k : ℝ} (hk : 0 < k) :
    optimalValue D .onAllocation k < optimalValue D .unconditional k := by
  obtain ⟨m,hm⟩ := modelB_optimizer_exists D hk.le
  let hf : Feasible D m := hm.1
  let ν := hf.cutoffLaw
  let n := mixture D ν
  have hn : Feasible D n := mixture_feasible D ν
  have hb : OptimalAt {y | Feasible D y} (fun y => y.moments .onAllocation) k n :=
    ⟨hn,fun y hy => (hm.2 y hy).trans_eq (congrArg (Moments.payoff · k) (hf.cutoffLaw_represents.moments .onAllocation))⟩
  let s := 1/(2*k)+(n.moments .onAllocation).mean
  have hs : 0 < s := add_pos_of_pos_of_nonneg (one_div_pos.mpr (mul_pos (by norm_num) hk)) (hn.mean_nonneg _)
  have ho : IsAuxiliaryOptimal D s (mixture D ν) := optimal_at_own_benchmark hk hb
  by_contra! hle
  have hbound : optimalValue D .unconditional k ≤ (n.moments .onAllocation).payoff k :=
    hle.trans_eq (optimalValue_eq_of_optimal hb)
  rcases (firstCutoff_le_lastCutoff ν).lt_or_eq with hab | he
  · exact (fractional_transfer_gain hs hk ho hab).not_ge ((hn.payoff_le_value .unconditional hk.le).trans hbound)
  · let t := firstCutoff ν
    have hpost : n = posted D t := mixture_eq_posted_of_singleton D ν he
    have ha : OptimalAt {y | Feasible D y} (fun y => y.moments .unconditional) k (posted D t) := by
      rw [← hpost]
      exact ⟨hn,fun y hy => (hy.payoff_le_value .unconditional hk.le).trans (hbound.trans (hn.payoffB_le_A hk.le))⟩
    obtain ⟨_,_,hPs,_,ht,_⟩ := optimal_full_service hs ho
    have hp : fullServicePrice D ν = D.value t :=
      (integral_congr_ae ((cutoffLaw_ae_eq_of_singleton ν he).mono fun _ hz => congrArg (fun b : Quantile => D.value b) hz)).trans (by simp [t])
    have hr : D.revenue t < D.revenue D.monopolyQuantile := lt_of_le_of_ne (D.monopolyQuantile_spec.1 t)
      (fun heq => ht.not_ge (D.monopolyQuantile_spec.2 t (fun z => (D.monopolyQuantile_spec.1 z).trans_eq heq.symm)))
    have htest := modelA_first_order hk ha (posted_feasible D D.monopolyQuantile)
    rw [shorter_post_variation D ht.le] at htest
    have hbench : ((posted D t).moments .unconditional).mean+1/(2*k) = s := by
      dsimp only [s]; rw [hpost]; exact add_comm _ _
    rw [hbench,← hp] at htest
    exact (mul_pos (sub_pos.mpr hPs) (sub_pos.mpr hr)).not_ge htest

/-- No posted price is globally optimal under unconditional payments at a positive risk weight. -/
theorem postedValue_lt_modelA_value (D : Demand) {k : ℝ} (hk : 0 < k) :
    postedValue D k < optimalValue D .unconditional k := by
  obtain ⟨t,ht,_⟩ := postedValue_attained D k
  rw [ht,postedObjective_eq,← posted_payoff D t .onAllocation]
  exact ((posted_feasible D t).payoff_le_value .onAllocation hk.le).trans_lt
    (strict_value_of_unconditional_payments D hk)

/-- Proposition 2 from the valuation law, with both boundary values at zero weight. -/
theorem ValuationDistribution.transfer_value (G : ValuationDistribution) :
    (∀ k : ℝ, 0 < k → optimalValue G.demand .onAllocation k < optimalValue G.demand .unconditional k) ∧
    optimalValue G.demand .unconditional 0 = G.demand.revenue G.demand.monopolyQuantile ∧
    optimalValue G.demand .onAllocation 0 = G.demand.revenue G.demand.monopolyQuantile :=
  ⟨fun _ hk => strict_value_of_unconditional_payments G.demand hk,optimalValue_zero _ _,optimalValue_zero _ _⟩

end MV
