import MV.Cutoffs
import MV.Incentives
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! # The cutoff representation of every feasible schedule

Take the right-continuous version of `1 − x` on the unit interval, setting its value at
`1` to one. Its Stieltjes measure accounts for the cutoff mass on `(0,1]`. The missing
probability goes at the null cutoff `0`. The resulting schedule has the same truthful
utility everywhere, and the same allocation and interim payment off a countable set.
-/

noncomputable section

open MeasureTheory Set Function Filter Topology

namespace MV

variable {D : Demand} {m : Schedule}

/-- Before taking right limits, the CDF equals `1 − x` below the free cutoff. -/
def Schedule.cutoffCdf (m : Schedule) (q : Quantile) : ℝ :=
  if q = ⊤ then 1 else 1 - m.allocation q

private theorem cutoffCdf_mono (h : Feasible D m) : Monotone m.cutoffCdf := by
  intro q t hqt
  by_cases ht : t = ⊤
  · by_cases hq : q = ⊤ <;> simp [Schedule.cutoffCdf, ht, hq, (h.allocation_mem q).1]
  · have hq : q ≠ ⊤ := fun heq => ht (top_le_iff.mp (heq ▸ hqt))
    simp only [Schedule.cutoffCdf, if_neg hq, if_neg ht, sub_le_sub_iff_left]
    exact h.allocation_antitoneOn q.property t.property hqt

/-- Right-continuous cumulative cutoff probabilities. A leftover probability at zero is allowed. -/
def Feasible.cutoffDistribution (h : Feasible D m) : StieltjesFunction Quantile :=
  (cutoffCdf_mono h).stieltjesFunction

private theorem distribution_top (h : Feasible D m) : h.cutoffDistribution ⊤ = 1 := by
  change rightLim m.cutoffCdf ⊤ = 1
  rw [rightLim_eq_of_isTop isTop_top]
  simp [Schedule.cutoffCdf]

private theorem distribution_mem (h : Feasible D m) (q : Quantile) :
    h.cutoffDistribution q ∈ Icc (0 : ℝ) 1 := by
  have hraw : 0 ≤ m.cutoffCdf q := by
    by_cases hq : q = ⊤ <;> simp [Schedule.cutoffCdf, hq, (h.allocation_mem q).2]
  exact ⟨hraw.trans ((cutoffCdf_mono h).le_rightLim le_rfl),
    (h.cutoffDistribution.mono (le_top (a := q))).trans_eq (distribution_top h)⟩

/-- The Stieltjes law of the allocation, completed to a probability at the null cutoff. -/
def Feasible.cutoffLaw (h : Feasible D m) : CutoffLaw := by
  let F := h.cutoffDistribution
  refine ⟨F.measure + ENNReal.ofReal (F ⊥) • Measure.dirac ⊥, ⟨?_⟩⟩
  have hl : Tendsto F atBot (𝓝 (F ⊥)) := by
    rw [atBot_eq_pure_of_isBot isBot_bot]; exact tendsto_pure_nhds F ⊥
  have hu : Tendsto F atTop (𝓝 (F ⊤)) := by
    rw [atTop_eq_pure_of_isTop isTop_top]; exact tendsto_pure_nhds F ⊤
  have hb := distribution_mem h ⊥
  rw [Measure.add_apply, Measure.smul_apply, F.measure_univ hl hu]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (F.mono bot_le)) hb.1, sub_add_cancel]
  simp [F, distribution_top]

/-- A strict sale cutoff makes allocation at `q` exactly the mass strictly to its right. -/
theorem mixture_allocation_eq_tail (D : Demand) (ν : CutoffLaw) (q : Quantile) :
    (mixture D ν).allocation q = (ν : Measure Quantile).real (Ioi q) := by
  change (∫ t, (Ioi q).indicator (1 : Quantile → ℝ) t ∂(ν : Measure Quantile)) = _
  exact integral_indicator_one measurableSet_Ioi

theorem Feasible.cutoffLaw_tail (h : Feasible D m) (q : Quantile) :
    (h.cutoffLaw : Measure Quantile) (Ioi q) = ENNReal.ofReal (1 - h.cutoffDistribution q) := by
  change (h.cutoffDistribution.measure + ENNReal.ofReal (h.cutoffDistribution ⊥) •
    Measure.dirac ⊥ : Measure Quantile) (Ioi q) = _
  rw [Measure.add_apply, Measure.smul_apply]
  have hzero : (Measure.dirac (⊥ : Quantile)) (Ioi q) = 0 := by
    simp [not_lt_of_ge (bot_le : (⊥ : Quantile) ≤ q)]
  rw [hzero, smul_zero, add_zero, ← Ioc_top, StieltjesFunction.measure_Ioc, distribution_top]

/-- All unused allocation probability sits at the null cutoff. -/
theorem Feasible.cutoffLaw_null_mass (h : Feasible D m) :
    (h.cutoffLaw : Measure Quantile) {⊥} = ENNReal.ofReal (h.cutoffDistribution ⊥) := by
  change (h.cutoffDistribution.measure + ENNReal.ofReal (h.cutoffDistribution ⊥) •
    Measure.dirac ⊥ : Measure Quantile) {⊥} = _
  simp [Measure.add_apply, Measure.smul_apply, StieltjesFunction.measure_singleton,
    leftLim_eq_of_isBot isBot_bot]

theorem Feasible.cutoffLaw_allocation (h : Feasible D m) (q : Quantile) :
    (mixture D h.cutoffLaw).allocation q = 1 - h.cutoffDistribution q := by
  rw [mixture_allocation_eq_tail, measureReal_def, h.cutoffLaw_tail,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (distribution_mem h q).2)]

private theorem represented_allocation_le (h : Feasible D m) (q : Quantile) :
    (mixture D h.cutoffLaw).allocation q ≤ m.allocation q := by
  rw [h.cutoffLaw_allocation]
  by_cases hq : q = ⊤
  · simpa [hq, distribution_top] using (h.allocation_mem q).1
  · have hr : m.cutoffCdf q ≤ h.cutoffDistribution q := (cutoffCdf_mono h).le_rightLim le_rfl
    simp only [Schedule.cutoffCdf, if_neg hq] at hr
    linarith

private theorem allocation_le_represented (h : Feasible D m) (q t : Quantile) (hqt : q < t) :
    m.allocation t ≤ (mixture D h.cutoffLaw).allocation q := by
  obtain ⟨s, hqs, hst⟩ := exists_between hqt
  have hs : s ≠ ⊤ := ne_top_of_lt hst
  have hr : h.cutoffDistribution q ≤ m.cutoffCdf s := (cutoffCdf_mono h).rightLim_le hqs
  simp only [Schedule.cutoffCdf, if_neg hs] at hr
  rw [h.cutoffLaw_allocation]
  linarith only [hr, h.allocation_antitoneOn s.property t.property hst.le]

/-- Ties can change the allocation at a single report, but never its truthful utility. -/
theorem Feasible.cutoffLaw_utility (h : Feasible D m) (q : Quantile) :
    m.utility D q q = (mixture D h.cutoffLaw).utility D q q := by
  apply h.utility_eq_of_interlacing (mixture_feasible D h.cutoffLaw) (allocation_le_represented h) _ q
  intro r t hrt
  exact (represented_allocation_le h t).trans (h.allocation_antitoneOn r.property t.property hrt.le)

theorem Feasible.cutoffLaw_payment_le (h : Feasible D m) (q : Quantile) :
    (mixture D h.cutoffLaw).payment q ≤ m.payment q := by
  have hu := h.cutoffLaw_utility q
  unfold Schedule.utility at hu
  linarith only [hu, mul_le_mul_of_nonneg_left (represented_allocation_le h q) (D.value_nonneg q)]

/-- Evidence that two interim schedules have the same allocation and payment for a.e. buyer. -/
structure Schedule.AgreesAE (m n : Schedule) : Prop where
  allocation : m.allocation =ᵐ[quantileMeasure] n.allocation
  payment : m.payment =ᵐ[quantileMeasure] n.payment

/-- The mismatches lie in a countable set, including any choice of tie at the free cutoff. -/
theorem Feasible.countable_cutoffLaw_exceptions (h : Feasible D m) :
    {q : Quantile | m.allocation q ≠ (mixture D h.cutoffLaw).allocation q ∨
      m.payment q ≠ (mixture D h.cutoffLaw).payment q}.Countable := by
  refine ((cutoffCdf_mono h).countable_not_continuousAt.union (countable_singleton ⊤)).mono ?_
  intro q hbad
  by_contra houtside
  have hc : ContinuousAt m.cutoffCdf q := by simpa using (not_or.mp houtside).1
  have hq : q ≠ ⊤ := (not_or.mp houtside).2
  have hlim : h.cutoffDistribution q = m.cutoffCdf q :=
    (cutoffCdf_mono h).continuousWithinAt_Ioi_iff_rightLim_eq.mp hc.continuousWithinAt
  have halloc : m.allocation q = (mixture D h.cutoffLaw).allocation q := by
    rw [h.cutoffLaw_allocation, hlim, Schedule.cutoffCdf, if_neg hq]; ring
  have hutil := h.cutoffLaw_utility q
  simp only [Schedule.utility, halloc] at hutil
  exact hbad.elim (fun hne => hne halloc) (fun hne => hne (by linarith only [hutil]))

/-- Equation (3), from any pointwise IC/IR schedule to its canonical law on the continuum. -/
theorem Feasible.cutoffLaw_represents (h : Feasible D m) : m.AgreesAE (mixture D h.cutoffLaw) := by
  let bad := {q : Quantile | m.allocation q ≠ (mixture D h.cutoffLaw).allocation q ∨
    m.payment q ≠ (mixture D h.cutoffLaw).payment q}
  have hc : bad.Countable := h.countable_cutoffLaw_exceptions
  have hnot := (hc.image Subtype.val).ae_notMem (volume.restrict (Icc (0 : ℝ) 1))
  have hboth : ∀ᵐ q ∂quantileMeasure, m.allocation q = (mixture D h.cutoffLaw).allocation q ∧
      m.payment q = (mixture D h.cutoffLaw).payment q := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc, hnot] with q hq hout
    have hn : (⟨q, hq⟩ : Quantile) ∉ bad := fun hin => hout ⟨⟨q, hq⟩, hin, rfl⟩
    simpa [bad] using hn
  exact ⟨hboth.mono fun _ hx => hx.1, hboth.mono fun _ hx => hx.2⟩

theorem Schedule.AgreesAE.moments {m n : Schedule} (h : m.AgreesAE n) (rule : PayRule) :
    m.moments rule = n.moments rule := by
  apply congrArg₂ Moments.mk (integral_congr_ae h.payment)
  apply integral_congr_ae
  filter_upwards [h.allocation, h.payment] with q hx hp
  cases rule <;> simp_all only [PayRule.secondAt]

theorem Schedule.AgreesAE.tradeProbability {m n : Schedule} (h : m.AgreesAE n) :
    m.tradeProbability = n.tradeProbability := integral_congr_ae h.allocation

theorem Feasible.allocation_integrable (h : Feasible D m) : Integrable m.allocation quantileMeasure :=
  (mixture_allocation_integrable D h.cutoffLaw).congr h.cutoffLaw_represents.allocation.symm

theorem Feasible.payment_integrable (h : Feasible D m) : Integrable m.payment quantileMeasure :=
  (mixture_payment_integrable D h.cutoffLaw).congr h.cutoffLaw_represents.payment.symm

end MV
