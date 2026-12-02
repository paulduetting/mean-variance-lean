import MV.SupportLipschitz
import MV.ContinuumScreening
import MV.DistributionResults

/-! # Theorem 3 from the Section 2 valuation law

The boundaries and the full-service price are functions of the actual cutoff
law. The global statement also identifies any feasible representative at every
interior report away from the possible exclusion cliff.
-/

noncomputable section
open Set MeasureTheory

namespace MV

/-- The structural conclusions for a canonical optimal law at a positive benchmark. -/
structure OptimalCutoffStructure (D : Demand) (s : ℝ) (ν : CutoffLaw) : Prop where
  boundaries : D.monopolyQuantile < firstCutoff ν ∧ firstCutoff ν ≤ lastCutoff ν ∧ (lastCutoff ν).val < 1
  full : ∀ q : Quantile, q < firstCutoff ν →
    (mixture D ν).allocation q = 1 ∧ (mixture D ν).payment q = fullServicePrice D ν
  fractional : ∀ q : Quantile, firstCutoff ν < q → q < lastCutoff ν → (mixture D ν).allocation q ∈ Ioo (0:ℝ) 1
  excluded : ∀ q : Quantile, (mixture D ν).allocation q = 0 ↔ lastCutoff ν ≤ q
  regularity : let U := Ioo 0 (lastCutoff ν).val
    LocallyLipschitzOn U (mixture D ν).allocation ∧ LocallyLipschitzOn U (mixture D ν).payment ∧
      LocallyLipschitzOn U (mixture D ν).conditionalPrice
  trading_price : ∀ q : Quantile, 0 < (mixture D ν).allocation q → (mixture D ν).conditionalPrice q ∈ Ioc 0 s
  full_price : 0 < fullServicePrice D ν ∧ fullServicePrice D ν ≤ D.value (firstCutoff ν) ∧ fullServicePrice D ν < s
  first_boundary : 2*(s-fullServicePrice D ν)*deriv D.revenue (firstCutoff ν) + (fullServicePrice D ν)^2 = 0
  falling_revenue : deriv D.revenue (firstCutoff ν) < 0
  right_record : ∀ t ∈ (ν : Measure Quantile).support, ∀ z : Quantile, t < z → D.revenue z < D.revenue t
  thresholds : 0 < D.value (lastCutoff ν) ∧ D.value (lastCutoff ν) ≤ D.value (firstCutoff ν) ∧
    D.value (firstCutoff ν) < D.value D.monopolyQuantile
  high_values : ∀ q : Quantile, D.value (firstCutoff ν) < D.value q → (mixture D ν).allocation q = 1
  low_values : ∀ q : Quantile, D.value q < D.value (lastCutoff ν) → (mixture D ν).allocation q = 0
  singleton : firstCutoff ν = lastCutoff ν → mixture D ν = posted D (firstCutoff ν)
  continuum : firstCutoff ν < lastCutoff ν → ScreensContinuum (mixture D ν) (Ioo 0 (lastCutoff ν).val)
  no_finite_menu : firstCutoff ν < lastCutoff ν → ∀ F : Set ℝ, F.Finite →
    ¬ ∀ᵐ q ∂quantileMeasure, (mixture D ν).allocation q ∈ F

theorem optimal_cutoff_structure {D : Demand} {s : ℝ} {ν : CutoffLaw} (hs : 0 < s)
    (h : IsAuxiliaryOptimal D s (mixture D ν)) : OptimalCutoffStructure D s ν := by
  obtain ⟨hp,hpa,hps,hfall,ham,hv⟩ := optimal_full_service hs h
  have hab := firstCutoff_le_lastCutoff ν
  have hb := optimal_lastCutoff_lt_one hs h
  refine ⟨⟨ham,hab,hb⟩,fun _ hq => mixture_before_first D ν hq,fun _ ha hb => mixture_between_cutoffs D ν ha hb,
    mixture_allocation_zero_iff D ν,optimal_contract_locally_lipschitz h,fun _ hx => optimal_trading_price_mem hs h hx,
    ⟨hp,hpa,hps⟩,optimal_full_boundary hs h,hfall,fun _ ht _ hz => optimal_support_right_record hs h ht hz,
    ⟨D.value_pos_of_lt_one hb,D.strictAntiOn.antitoneOn (firstCutoff ν).property (lastCutoff ν).property hab,hv⟩,?_,?_,
    mixture_eq_posted_of_singleton D ν,auxiliary_screens_continuum hs h,fun hh _ hf => auxiliary_not_ae_finite_menu hs h hh hf⟩
  · intro q hq
    exact (mixture_before_first D ν (q := q) (lt_of_not_ge fun hn =>
      hq.not_ge (D.strictAntiOn.antitoneOn (firstCutoff ν).property q.property hn))).1
  · intro q hq
    exact (mixture_allocation_zero_iff D ν q).2 (le_of_not_gt fun hn =>
      hq.not_ge (D.strictAntiOn q.property (lastCutoff ν).property hn).le)

/-- The unique law in Theorem 3 under the manuscript's distributional hypotheses. -/
theorem ValuationDistribution.auxiliary_structure (G : ValuationDistribution) {s : ℝ} (hs : 0 < s) :
    ∃! ν : CutoffLaw, IsAuxiliaryOptimal G.demand s (mixture G.demand ν) ∧ OptimalCutoffStructure G.demand s ν := by
  obtain ⟨ν,hν,hu⟩ := auxiliary_optimizer_existsUnique G.demand hs
  exact ⟨ν,⟨hν,optimal_cutoff_structure hs hν⟩,fun ρ hρ => hu ρ hρ.1⟩

/-- Both components of an arbitrary global optimum equal its canonical contract at
every interior report except possibly the last support point. -/
theorem global_contract_agrees_off_boundary {D : Demand} {lam : ℝ} {m : Schedule} (hl : 0 < lam)
    (h : OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m)
    (q : Quantile) (hq : q.val ∈ Ioo (0:ℝ) 1) (hne : q ≠ lastCutoff (show Feasible D m from h.1).cutoffLaw) :
    let hm : Feasible D m := h.1
    m.allocation q = (mixture D hm.cutoffLaw).allocation q ∧ m.payment q = (mixture D hm.cutoffLaw).payment q := by
  let hm : Feasible D m := h.1
  let ν := hm.cutoffLaw
  have hx : m.allocation q = (mixture D ν).allocation q := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact global_allocation_eq_canonical_on_trade hl h ⟨hq.1,hh⟩
    · have hnot : q.val ∉ cutoffSupport ν := by
        rintro ⟨t,ht,e⟩
        exact hh.not_ge ((Subtype.ext e : t=q) ▸ (lastCutoff_isGreatest ν).2 ht)
      exact hm.allocation_eq_of_ae_at hm.cutoffLaw_represents.allocation hq
        (continuousAt_const.congr_of_eventuallyEq ((mixture_locally_constant_off_support D ν hnot).mono fun _ he => he.1))
  have hu := hm.cutoffLaw_utility q
  change D.value q*m.allocation q-m.payment q = D.value q*(mixture D ν).allocation q-(mixture D ν).payment q at hu
  rw [hx] at hu
  exact ⟨hx,by linarith only [hu]⟩

/-- Every global optimum inherits Theorem 3 at its own mean-consistent benchmark. -/
theorem ValuationDistribution.global_structure (G : ValuationDistribution) {lam : ℝ} (hl : 0 < lam) {m : Schedule}
    (h : OptimalAt {n | Feasible G.demand n} (fun n => n.moments .onAllocation) lam m) :
    let hm : Feasible G.demand m := h.1
    let ν := hm.cutoffLaw
    OptimalCutoffStructure G.demand ((m.moments .onAllocation).mean+1/(2*lam)) ν ∧
      m.AgreesAE (mixture G.demand ν) ∧
      (firstCutoff ν < lastCutoff ν → ScreensContinuum m (Ioo 0 (lastCutoff ν).val)) := by
  have ⟨hs,ha⟩ := canonical_auxiliary_of_global hl h
  exact ⟨by simpa only [add_comm (m.moments .onAllocation).mean] using optimal_cutoff_structure hs ha,
    (show Feasible G.demand m from h.1).cutoffLaw_represents,global_screens_continuum_of_lt hl h⟩

end MV
