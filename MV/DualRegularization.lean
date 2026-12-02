import MV.DualScore

/-! # Approximating the Model B dual by strictly positive service

Reserve a probability ε for the free posted contract. Every buyer below the
endpoint then trades with positive probability and the winning price gives
one derivative for all posted deviations. The resulting bound is uniform in
the cutoff and sharp as ε tends to zero.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {m n : Schedule}

private theorem mix_right_agrees {m n : Schedule} (h : m.AgreesAE n) (f : Schedule) (w : ℝ) :
    (m.mix f w).AgreesAE (n.mix f w) := by
  constructor
  · filter_upwards [h.allocation] with q hq
    simp only [Schedule.mix,hq]
  · filter_upwards [h.payment] with q hq
    simp only [Schedule.mix,hq]

private theorem mix_common (m n f : Schedule) (ε w : ℝ) :
    (m.mix f ε).mix (n.mix f ε) w = (m.mix n w).mix f ε := by
  cases m; cases n; cases f
  unfold Schedule.mix
  congr 1 <;> funext q <;> ring

/-- The auxiliary problem attains a maximum when a fixed free-allocation lottery is added. -/
private theorem exists_regularized_optimizer (D : Demand) (s ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :
    ∃ m, Feasible D m ∧ ∀ n, Feasible D n →
      ((n.mix (posted D ⊤) ε).moments .onAllocation).auxiliary s ≤
        ((m.mix (posted D ⊤) ε).moments .onAllocation).auxiliary s := by
  let f := posted D ⊤
  let hf := posted_feasible D (⊤ : Quantile)
  let score (ρ : CutoffLaw) := (((mixture D ρ).mix f ε).moments .onAllocation).auxiliary s
  have hsc : UpperSemicontinuous score := by
    intro ρ y hy
    let p := ((mixture D ρ).mix f ε).conditionalPrice
    have hm := (mixture_feasible D ρ).mix hf hε
    have hp : DualPrice D p := hm.dualPrice
    let L (σ : CutoffLaw) := dualFunctional ((mixture D σ).mix f ε) s p
    have hc : Continuous L := by
      apply ((continuous_const.mul (continuous_dualFunctional_law hp s)).add continuous_const).congr
      intro σ
      exact (dualFunctional_mix (mixture_feasible D σ) hf hp s ε).symm
    have hρ : L ρ < y := (dualFunctional_conditionalPrice hm s).trans_lt hy
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hρ)] with σ hσ
    exact (((mixture_feasible D σ).mix hf hε).auxiliary_le_dualFunctional hp s).trans_lt hσ
  obtain ⟨ρ, _, hρ⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show (univ : Set CutoffLaw).Nonempty from ⟨diracCutoff ⊥,mem_univ _⟩) isCompact_univ (hsc.upperSemicontinuousOn univ)
  refine ⟨mixture D ρ, mixture_feasible D ρ, fun n hn => ?_⟩
  have h := (mix_right_agrees hn.cutoffLaw_represents f ε).moments .onAllocation
  change ((n.mix f ε).moments .onAllocation).auxiliary s ≤ score ρ
  rw [h]
  exact hρ (mem_univ hn.cutoffLaw)

private theorem variation_full_allocation (hm : Feasible D m) (hn : Feasible D n)
    (hx : ∀ᵐ q ∂quantileMeasure, 0 < m.allocation q) (s : ℝ) :
    dualFunctional n s m.conditionalPrice = (n.moments .onAllocation).auxiliary s +
      ∫ q, priceMixCorrection m n 0 q ∂quantileMeasure := by
  have he : (∫ q, n.allocation q*(m.conditionalPrice q-n.conditionalPrice q)^2 ∂quantileMeasure) =
      ∫ q, priceMixCorrection m n 0 q ∂quantileMeasure := by
    apply integral_congr_ae
    filter_upwards [hx] with q hq
    simp [priceMixCorrection, Schedule.mix, hq.ne']
  linarith only [dualFunctional_gap hn hm.dualPrice s, he]

/-- A single nonincreasing price bounds all posted deviations under ε regularization. -/
theorem exists_approximate_dualPrice (D : Demand) (s : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∃ z, DualPrice D z ∧ AntitoneOn z (Icc 0 1) ∧ (1-ε)*dualBound D s z ≤ auxiliaryValue D s := by
  let f := posted D ⊤
  have hf : Feasible D f := posted_feasible D ⊤
  obtain ⟨base,hb,hmax⟩ := exists_regularized_optimizer D s ε (Ioo_subset_Icc_self hε)
  let m := base.mix f ε
  have hm : Feasible D m := hb.mix hf (Ioo_subset_Icc_self hε)
  have hx : ∀ᵐ q ∂quantileMeasure, 0 < m.allocation q := by
    filter_upwards [ae_quantile_interior] with q hq
    have hbq := (hb.allocation_mem ⟨q,hq.1.le,hq.2.le⟩).1
    change 0 < (1-ε)*base.allocation q+ε*(if q < (1:ℝ) then 1 else 0)
    rw [if_pos hq.2,mul_one]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε.2.le) hbq) hε.1
  let z := m.conditionalPrice
  have hz : DualPrice D z := hm.dualPrice
  refine ⟨z,hz,hm.conditionalPrice_antitoneOn,?_⟩
  obtain ⟨t,ht⟩ := (hz.maximum s).1
  let p := posted D t
  have hp : Feasible D p := posted_feasible D t
  let n := p.mix f ε
  have hn : Feasible D n := hp.mix hf (Ioo_subset_Icc_self hε)
  have hsegment (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
      ((m.mix n w).moments .onAllocation).auxiliary s ≤ (m.moments .onAllocation).auxiliary s := by
    change ((((base.mix f ε).mix (p.mix f ε) w).moments .onAllocation).auxiliary s) ≤ _
    rw [mix_common]
    exact hmax _ (hb.mix hp hw)
  have hv := auxiliary_variation_nonpos_of_segment hm hn hsegment
  have hle : dualFunctional n s z ≤ (m.moments .onAllocation).auxiliary s := by
    rw [variation_full_allocation hm hn hx]
    linarith only [hv]
  have hfree : 0 ≤ dualFunctional f s z := by
    have h := hf.auxiliary_le_dualFunctional hz s
    simpa [f, Moments.auxiliary, posted_mean, posted_second, Demand.revenue, D.bottom] using h
  change dualFunctional (p.mix f ε) s z ≤ _ at hle
  rw [dualFunctional_mix hp hf hz, show dualFunctional p s z = _ from dualFunctional_posted hz s t, ht] at hle
  exact (le_add_of_nonneg_right (mul_nonneg hε.1.le hfree)).trans (hle.trans (hm.auxiliary_le_value s))

end MV
