import MV.MeanVarianceBoundary
import MV.MomentBound

/-! # Uniqueness over all feasible schedules in the posted regime

Equality in the same-mean comparison forces the original trade probability
and conditional price to coincide with the post. Interim IR excludes sales
strictly below that valuation. Equality of trade probabilities then fills
the whole upper set, up to null reports.
-/

noncomputable section

open Set MeasureTheory

namespace MV

theorem posted_tradeProbability (D : Demand) (b : Quantile) : (posted D b).tradeProbability = b.1 :=
  (integral_on_sale b 1).trans (mul_one _)

/-- Every globally optimal schedule agrees a.e. with a globally optimal post when the tail is concave. -/
theorem optimizer_agrees_with_post_of_tail_concave (D : Demand)
    (hc : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue) {lam : ℝ} (hl : 0 < lam)
    {m : Schedule} (ho : OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m) :
    ∃ b : Quantile, OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam (posted D b) ∧
      m.AgreesAE (posted D b) := by
  have hm : Feasible D m := ho.1
  obtain ⟨b, hA, hmean⟩ := mixture_matching_cutoff D hm.cutoffLaw D.monopolyQuantile
    (fun t _ => D.monopolyQuantile_spec.1 t) hc
  rw [← hm.cutoffLaw_represents.tradeProbability] at hA
  rw [← hm.cutoffLaw_represents.moments] at hmean
  have hb := posted_feasible D b
  have hle := posted_dominates_of_matching_mean hm hm.allocation_integrable hm.payment_integrable b hA hmean hl.le
  have hbopt : OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam (posted D b) :=
    ⟨hb, fun n hn => (ho.2 n hn).trans hle⟩
  obtain ⟨q, hq⟩ := exists_positive_postedObjective D hl
  have hin := interior_of_postedObjective_pos (hq.trans_le ((dominatesTwoCutoffsMV_of_optimal hbopt).posted_le q))
  have hP := D.value_pos_of_lt_one hin.2
  have he := le_antisymm hle (ho.2 _ hb)
  unfold Moments.payoff Moments.variance at he
  rw [posted_mean, ← hmean, posted_second] at he
  have hS : (m.moments .onAllocation).second = b.1 * (D.value b)^2 := by
    apply (mul_left_cancel₀ hl.ne')
    linarith only [he]
  have hs := second_moment_support hm hm.allocation_integrable hm.payment_integrable (D.value b)
  rw [← hmean, Demand.revenue, hS] at hs
  have htrade : m.tradeProbability = b.1 := by
    apply le_antisymm hA
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hP)).mp
    linarith only [hs]
  have hprice := (hm.second_moment_support_eq_iff (D.value b)).mp (by
    rw [← hmean, Demand.revenue, htrade, hS]; ring)
  have hleAlloc : m.allocation ≤ᵐ[quantileMeasure] (posted D b).allocation := by
    have hne : ∀ᵐ q ∂quantileMeasure, q ≠ b.1 := (volume.restrict (Icc (0 : ℝ) 1)).ae_ne b.1
    filter_upwards [hprice, hne, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hp hn hq
    by_cases hqb : q < b.1
    · simpa [posted, hqb] using (hm.allocation_mem ⟨q,hq⟩).2
    · have hbq := lt_of_le_of_ne (le_of_not_gt hqb) hn.symm
      have hnpos : m.allocation q ≤ 0 := by
        by_contra! hx
        have hv := hm.conditionalPrice_le ⟨q, hq⟩ hx
        exact (D.strictAntiOn b.property hq hbq).not_ge ((hp hx) ▸ hv)
      simpa [posted, hqb] using hnpos
  have hgap := (hb.allocation_integrable.sub hm.allocation_integrable)
  have hzero : (∫ q, (posted D b).allocation q - m.allocation q ∂quantileMeasure) = 0 := by
    rw [integral_sub hb.allocation_integrable hm.allocation_integrable]
    exact sub_eq_zero.mpr ((posted_tradeProbability D b).trans htrade.symm)
  have hx0 := (integral_eq_zero_iff_of_nonneg_ae (hleAlloc.mono fun _ h => sub_nonneg.mpr h) hgap).mp hzero
  have hx : m.allocation =ᵐ[quantileMeasure] (posted D b).allocation :=
    hx0.mono fun _ h => (sub_eq_zero.mp h).symm
  refine ⟨b, hbopt, hx, ?_⟩
  filter_upwards [hprice, hx, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hp heq hq
  have hpay : m.payment q = D.value b * m.allocation q := by
    rcases (hm.allocation_mem ⟨q,hq⟩).1.eq_or_lt with hz | hpos
    · simp [← hz, hm.payment_zero_of_no_allocation ⟨q,hq⟩ hz.symm]
    · exact (div_eq_iff hpos.ne').mp (hp hpos)
  rw [hpay, heq]
  by_cases h : q < b.1 <;> simp [posted, h]

/-- An attained scalar maximum; positive-weight tail concavity makes the chosen cutoff unique. -/
def Demand.bestPostedCutoff (D : Demand) (lam : ℝ) : Quantile := (postedValue_attained D lam).choose

theorem Demand.bestPostedCutoff_spec (D : Demand) (lam : ℝ) :
    ∀ q : Quantile, D.postedObjective lam q ≤ D.postedObjective lam (D.bestPostedCutoff lam) :=
  (postedValue_attained D lam).choose_spec.2

theorem Demand.bestPostedCutoff_optimal (D : Demand) (hc : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue)
    {lam : ℝ} (hl : 0 < lam) :
    OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam (posted D (D.bestPostedCutoff lam)) := by
  obtain ⟨t, ht⟩ := tail_posted_optimal D hc hl.le
  refine ⟨posted_feasible _ _, fun m hm => (ht.2 m hm).trans ?_⟩
  simpa only [posted_payoff_eq_objective] using D.bestPostedCutoff_spec lam t

theorem eq_bestPostedCutoff_of_dominance (D : Demand) {lam : ℝ} (hl : 0 < lam) {b : Quantile}
    (hdom : DominatesTwoCutoffsMV D lam b) : b = D.bestPostedCutoff lam := by
  rcases le_total b (D.bestPostedCutoff lam) with h | h
  · exact postedMV_maximizers_eq_of_le hl hdom h hdom.posted_le (D.bestPostedCutoff_spec lam)
  · exact (postedMV_maximizers_eq_of_le hl hdom h (D.bestPostedCutoff_spec lam) hdom.posted_le).symm

/-- The uniqueness clause of Corollary 9 includes all IC and interim-IR competitors. -/
theorem unique_posted_optimizer_ae (D : Demand) (hc : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue)
    {lam : ℝ} (hl : 0 < lam) {m : Schedule}
    (ho : OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m) :
    m.AgreesAE (posted D (D.bestPostedCutoff lam)) := by
  obtain ⟨b, hb, he⟩ := optimizer_agrees_with_post_of_tail_concave D hc hl ho
  simpa only [eq_bestPostedCutoff_of_dominance D hl (dominatesTwoCutoffsMV_of_optimal hb)] using he

end MV
