import MV.ModelAExistence
import MV.ModelAPooling
import MV.PostedOptimality

/-! # Proposition 3 on the unrestricted feasible class

At the first report whose fee is at most `s = μ + 1/(2λ)`, pooling all higher
valuations at that report's contract is a feasible variation. If the right-continuous
optimal fee began strictly above `s`, this variation would contradict first-order
optimality. Thus the top-fee input in the quantitative guarantee follows directly.
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {m : Schedule}

private theorem payment_increment (h : Feasible D m) (q t : Quantile) (hqt : q ≤ t) :
    0 ≤ m.payment q - m.payment t ∧
    m.payment q - m.payment t ≤ D.value 0 * (m.allocation q - m.allocation t) := by
  have hx := sub_nonneg.mpr (h.allocation_antitoneOn q.property t.property hqt)
  have hu := h.ic q t
  have hl := h.ic t q
  unfold Schedule.utility at hu hl
  have hv := D.strictAntiOn.antitoneOn ⟨le_rfl, zero_le_one⟩ q.property q.property.1
  constructor
  · nlinarith only [hl, mul_nonneg (D.value_nonneg t) hx]
  · nlinarith only [hu, mul_nonneg (sub_nonneg.mpr hv) hx]

/-- Taking strict cutoff tails makes the canonical top fee observable as a right limit. -/
theorem Feasible.cutoffLaw_payment_rightContinuous (h : Feasible D m) (q : Quantile) :
    ContinuousWithinAt (fun t : Quantile => (mixture D h.cutoffLaw).payment t) (Ici q) q := by
  let n := mixture D h.cutoffLaw
  have hn : Feasible D n := mixture_feasible D h.cutoffLaw
  have hx : ContinuousWithinAt (fun t : Quantile => n.allocation t) (Ici q) q := by
    rw [show (fun t : Quantile => n.allocation t) = fun t => 1 - h.cutoffDistribution t
      from funext h.cutoffLaw_allocation]
    exact continuousWithinAt_const.sub (h.cutoffDistribution.right_continuous q)
  have hlow : Tendsto (fun t : Quantile => n.payment q - D.value 0 * (n.allocation q - n.allocation t))
      (𝓝[Ici q] q) (𝓝 (n.payment q)) := by
    simpa using (tendsto_const_nhds.sub ((tendsto_const_nhds (x := D.value 0)).mul
      ((tendsto_const_nhds (x := n.allocation q)).sub hx.tendsto)) :
        Tendsto _ (𝓝[Ici q] q) (𝓝 (n.payment q - D.value 0 * (n.allocation q - n.allocation q))))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    linarith only [(payment_increment hn q t ht).2]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_nonneg.mp (payment_increment hn q t ht).1

private theorem top_fee_of_optimal {lam : ℝ} (hl : 0 < lam)
    (ho : OptimalAt {b | Feasible D b} (fun b => b.moments .unconditional) lam m)
    (hright : ∀ q : Quantile, ContinuousWithinAt (fun t : Quantile => m.payment t) (Ici q) q) :
    m.payment 0 ≤ (m.moments .unconditional).mean + 1 / (2 * lam) := by
  have hm : Feasible D m := ho.1
  let s := (m.moments .unconditional).mean + 1 / (2 * lam)
  have hmean : 0 ≤ (m.moments .unconditional).mean :=
    integral_nonneg_of_ae ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono
      fun q hq => hm.payment_nonneg ⟨q, hq⟩)
  have hs : 0 ≤ s := add_nonneg hmean (by positivity)
  have htop : m.payment 1 = 0 := le_antisymm (by simpa [D.bottom] using hm.payment_le (⊤ : Quantile))
    (hm.payment_nonneg ⊤)
  let S := {q : Quantile | m.payment q ≤ s}
  have hne : S.Nonempty := ⟨⊤, show m.payment 1 ≤ s by rw [htop]; exact hs⟩
  let d := sInf S
  have hd : m.payment d ≤ s := by
    have hsub : S ⊆ Ici d := fun _ hq => sInf_le hq
    have hc := ((hright d).mono hsub).mem_closure (sInf_mem_closure hne)
      (show MapsTo (fun t : Quantile => m.payment t) S (Iic s) from fun _ hq => hq)
    simpa only [isClosed_Iic.closure_eq, mem_Iic] using hc
  have hbefore (q : Quantile) (hq : q < d) : s < m.payment q :=
    lt_of_not_ge fun hqS => hq.not_ge (sInf_le (show q ∈ S from hqS))
  change m.payment 0 ≤ s
  by_contra! hbad
  have hdpos : 0 < d.1 := by
    rcases d.property.1.eq_or_lt with hz | hz
    · change m.payment d.1 ≤ s at hd
      rw [← hz] at hd
      exact False.elim (hbad.not_ge hd)
    · exact hz
  let n := m.poolTop d
  have hn : Feasible D n := hm.poolTop d
  let gain q := (m.payment q - s) * (m.payment q - n.payment q)
  have hi : Integrable gain quantileMeasure := hm.payment_variation_integrable hn s
  have hstrict (q : Quantile) (hq : q < d) : 0 < gain q := by
    have hqfee := hbefore q hq
    dsimp [gain, n, Schedule.poolTop]
    rw [max_eq_right (show q.1 ≤ d.1 from hq.le)]
    exact mul_pos (sub_pos.mpr hqfee) (sub_pos.mpr (hd.trans_lt hqfee))
  have hnn : 0 ≤ᵐ[quantileMeasure] gain := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with q hq
    rcases lt_or_ge q d.1 with h | h
    · exact (hstrict ⟨q, hq⟩ h).le
    · simp [gain, n, Schedule.poolTop, max_eq_left h]
  have hzero : (∫ q, gain q ∂quantileMeasure) = 0 :=
    le_antisymm (modelA_first_order hl ho hn) (integral_nonneg_of_ae hnn)
  have haz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hzero
  have hsub : Ioo (0 : ℝ) d.1 ⊆ Icc 0 1 := fun _ hq => ⟨hq.1.le, hq.2.le.trans d.property.2⟩
  have hnull : quantileMeasure (Ioo (0 : ℝ) d.1) = 0 :=
    measure_mono_null (fun q hq => (hstrict ⟨q, hsub hq⟩ hq.2).ne') (ae_iff.mp haz)
  rw [quantileMeasure, Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hnull
  exact hdpos.not_ge hnull

/-- There exists a Model A optimizer whose top fee is bounded by the mean plus `1/(2λ)`. -/
theorem modelA_capped_optimizer_exists (D : Demand) {lam : ℝ} (hl : 0 < lam) :
    ∃ m : Schedule, OptimalAt {b | Feasible D b} (fun b => b.moments .unconditional) lam m ∧
      m.payment 0 ≤ (m.moments .unconditional).mean + 1 / (2 * lam) := by
  obtain ⟨a, ha⟩ := modelA_optimizer_exists D lam
  have hf : Feasible D a := ha.1
  let m := mixture D hf.cutoffLaw
  have hm : OptimalAt {b | Feasible D b} (fun b => b.moments .unconditional) lam m := by
    refine ⟨mixture_feasible D hf.cutoffLaw, fun b hb => ?_⟩
    exact (ha.2 b hb).trans_eq (congrArg (fun z : Moments => z.payoff lam) (hf.cutoffLaw_represents.moments _))
  exact ⟨m, hm, top_fee_of_optimal hl hm hf.cutoffLaw_payment_rightContinuous⟩

/-- Proposition 3. One posted price guarantees `3/16` simultaneously against every feasible
mechanism in both models. The top-fee bound and attainment are proved internally. -/
theorem posted_three_sixteenths (D : Demand) {lam : ℝ} (hl : 0 < lam) :
    ∃ t : Quantile, ∀ rule : PayRule, ∀ m : Schedule, Feasible D m →
      3 / 16 * (m.moments rule).payoff lam ≤ ((posted D t).moments rule).payoff lam := by
  obtain ⟨m, ho, hfee⟩ := modelA_capped_optimizer_exists D hl
  exact posted_guarantee_of_capped_optimizer hl ho hfee

/-- The unrestricted benchmark, taking the supremum over all pointwise feasible schedules. -/
def optimalValue (D : Demand) (rule : PayRule) (lam : ℝ) : ℝ :=
  ⨆ m : {n : Schedule // Feasible D n}, (m.val.moments rule).payoff lam

/-- The common posted-price benchmark of the two transfer models. -/
def postedValue (D : Demand) (lam : ℝ) : ℝ :=
  ⨆ t : Quantile, D.postedObjective lam t

theorem postedValue_attained (D : Demand) (lam : ℝ) :
    ∃ t : Quantile, postedValue D lam = D.postedObjective lam t ∧
      ∀ b : Quantile, D.postedObjective lam b ≤ D.postedObjective lam t := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_postedObjective D lam)
  have hall (b : Quantile) : D.postedObjective lam b ≤ D.postedObjective lam t := hmax b.property
  have hbd : BddAbove (range fun b : Quantile => D.postedObjective lam b) := by
    refine ⟨D.postedObjective lam t, ?_⟩; rintro y ⟨b, rfl⟩; exact hall b
  exact ⟨⟨t, ht⟩, le_antisymm (ciSup_le hall) (le_ciSup hbd (⟨t, ht⟩ : Quantile)), hall⟩

/-- The two inequalities in v6 Proposition 3, written in terms of the benchmark values. -/
theorem posted_guarantee_values (D : Demand) {lam : ℝ} (hl : 0 < lam) :
    3 / 16 * optimalValue D .unconditional lam ≤ postedValue D lam ∧
    3 / 16 * optimalValue D .onAllocation lam ≤ 3 / 16 * optimalValue D .unconditional lam := by
  obtain ⟨a, ha⟩ := modelA_optimizer_exists D lam
  letI : Nonempty {m : Schedule // Feasible D m} := ⟨⟨a, ha.1⟩⟩
  have haBound : BddAbove (range fun m : {n : Schedule // Feasible D n} =>
      (m.val.moments .unconditional).payoff lam) := by
    refine ⟨(a.moments .unconditional).payoff lam, ?_⟩
    rintro y ⟨m, rfl⟩; exact ha.2 m.val m.property
  have hva : optimalValue D .unconditional lam = (a.moments .unconditional).payoff lam :=
    le_antisymm (ciSup_le fun m => ha.2 m.val m.property) (le_ciSup haBound ⟨a, ha.1⟩)
  have hvb : optimalValue D .onAllocation lam ≤ (a.moments .unconditional).payoff lam :=
    ciSup_le fun m => (m.property.payoffB_le_A hl.le).trans (ha.2 m.val m.property)
  obtain ⟨t,ht⟩ := posted_three_sixteenths D hl
  obtain ⟨u,hu,hmax⟩ := postedValue_attained D lam
  rw [hva, hu]
  refine ⟨(ht .unconditional a ha.1).trans ?_, mul_le_mul_of_nonneg_left hvb (by norm_num)⟩
  rw [posted_payoff, ← postedObjective_eq]
  exact hmax t

end MV
