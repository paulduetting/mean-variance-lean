import MV.ModelAScreeningArcs

/-! # Corollaries 1 and 2 under the Section 2 valuation law -/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV
namespace Demand
variable (D : Demand)

/-- The terminal contact fixes the fee in closed form at every contact before exclusion. -/
theorem modelA_fee_closedForm_at_contact {k q : ℝ} (hk : 0 < k) (hq : q ∈ Ioo (0:ℝ) 1)
    (hqb : q ≤ D.modelAExclusion k) (hc : D.reciprocalEnvelope q = D.reciprocalObstacle q) :
    let b := D.modelAExclusion k
    (D.modelAContract k).payment q =
      D.modelABenchmark k * (1 - ((D.value b)^2/deriv D.value b)/((D.value q)^2/deriv D.value q)) := by
  let b := D.modelAExclusion k
  have hb := (D.modelAExclusion_mem hk).1
  have hbi : b ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans hb.1,hb.2⟩
  have hs := D.envelopeSlope_at_contact hbi (D.smallest_root_contact hk)
  change (D.modelAContract k).payment q =
    D.modelABenchmark k * (1 - ((D.value b)^2/deriv D.value b)/((D.value q)^2/deriv D.value q))
  rw [D.modelA_fee_before hqb,D.modelABenchmark_eq hk]
  change (D.envelopeSlope b-D.envelopeSlope q)/D.slopePrimitive b = D.envelopeSlope b/D.slopePrimitive b * _
  rw [hs,D.envelopeSlope_at_contact hq hc,reciprocalValueSlope,reciprocalValueSlope]
  field_simp [(D.value_pos_interior hbi).ne',(D.value_pos_interior hq).ne',
    (D.deriv_neg _ hbi).ne,(D.deriv_neg _ hq).ne,(D.slopePrimitive_pos hb).ne']
  ring

end Demand

/-- Corollary 1. The three conditions, both formulas and persistent strict pooling when the conditions fail. -/
structure ModelANoIroning (D : Demand) : Prop where
  screening_iff_contact : D.NoScreeningIroning ↔ D.TailContact
  contact_iff_convex : D.TailContact ↔ ConvexOn ℝ (Ico D.monopolyQuantile.val 1) (fun q => (D.value q)⁻¹)
  convex_iff_regular : ConvexOn ℝ (Ico D.monopolyQuantile.val 1) (fun q => (D.value q)⁻¹) ↔ D.TailRiskRegular
  global_suffices : D.RiskRegular → D.NoScreeningIroning
  initial : ∀ q ∈ Icc (0:ℝ) D.monopolyQuantile.val, D.reciprocalEnvelope q = D.initialSlope*q
  tail_formula : D.TailRiskRegular → ∀ q ∈ Ico D.monopolyQuantile.val 1,
    D.reciprocalEnvelope q = (D.value q)⁻¹ ∧ D.envelopeSlope q = -deriv D.value q/(D.value q)^2
  normalizer : D.TailRiskRegular → ∀ b ∈ Ico D.monopolyQuantile.val 1,
    D.slopePrimitive b = ∫ q in D.monopolyQuantile.val..b, deriv D.envelopeSlope q/D.value q
  strict_pool : ¬ D.TailRiskRegular → ∃ l a d : ℝ, 0 < l ∧ D.monopolyQuantile.val < a ∧ a < d ∧ d < 1 ∧
    (∀ q ∈ Icc a d, D.reciprocalEnvelope q < D.reciprocalObstacle q) ∧
    ∀ k : ℝ, l < k → d < D.modelAExclusion k ∧ ∀ q ∈ Icc a d,
      (D.modelAContract k).allocation q = (D.modelAContract k).allocation a ∧
      (D.modelAContract k).payment q = (D.modelAContract k).payment a

theorem ValuationDistribution.modelA_no_ironing (G : ValuationDistribution) : ModelANoIroning G.demand := by
  let D := G.demand
  have e : EqOn D.reciprocalObstacle (fun q => (D.value q)⁻¹) (Ico D.monopolyQuantile.val 1) :=
    fun q hq => if_neg (D.tail_subset_interior hq).1.ne'
  have cv : ConvexOn ℝ (Ico D.monopolyQuantile.val 1) D.reciprocalObstacle ↔
      ConvexOn ℝ (Ico D.monopolyQuantile.val 1) (fun q => (D.value q)⁻¹) :=
    ⟨fun h => h.congr e,fun h => h.congr e.symm⟩
  refine ⟨D.noIroning_iff_tailContact,D.tailContact_iff_convex.trans cv,cv.symm.trans D.tail_convex_iff_riskRegular,
    fun h => D.noIroning_iff_tailContact.mpr (D.tailContact_iff_riskRegular.mpr (D.tailRiskRegular_of_global h)),
    fun _ h => D.reciprocalEnvelope_initial h.2,?_,fun h _ hb => D.slopePrimitive_of_tailContact (D.tailContact_iff_riskRegular.mpr h) hb,
    D.strictIroning_after_of_not_regular⟩
  intro h q hq
  have hc := D.tailContact_iff_riskRegular.mpr h hq
  exact ⟨hc.trans (e hq),D.envelopeSlope_at_contact (D.tail_subset_interior hq) hc⟩

/-- Closed-interval formulas use endpoint values, while derivatives concern the open screening interval. -/
structure ModelAClosedForm (D : Demand) (k : ℝ) : Prop where
  general_solution : ∀ (U : Set ℝ) (p : ℝ → ℝ) (s : ℝ), IsOpen U → IsPreconnected U → U ⊆ Ioo (0:ℝ) 1 →
    (D.SolvesScreeningODE s p U ↔ ∃ K : ℝ, ∀ q ∈ U, p q = s+K*deriv D.value q/(D.value q)^2)
  mean_boundary : ((D.modelAContract k).moments .unconditional).mean =
    D.modelABenchmark k*(D.modelAExclusion k+D.kappa (D.modelAExclusion k))
  fee : D.TailRiskRegular → ∀ q ∈ Icc D.monopolyQuantile.val (D.modelAExclusion k),
    (D.modelAContract k).payment q = D.modelABenchmark k *
      (1 - ((D.value (D.modelAExclusion k))^2/deriv D.value (D.modelAExclusion k))/((D.value q)^2/deriv D.value q))
  derivatives : D.TailRiskRegular →
    D.SolvesScreeningODE (D.modelABenchmark k) (D.modelAContract k).payment (Ioo D.monopolyQuantile.val (D.modelAExclusion k)) ∧
    ∀ q ∈ Ioo D.monopolyQuantile.val (D.modelAExclusion k),
      HasDerivAt (D.modelAContract k).allocation (deriv (D.modelAContract k).payment q/D.value q) q
  continuous_fee : ContinuousAt (D.modelAContract k).payment (D.modelAExclusion k)
  excluded : (D.modelAContract k).payment (D.modelAExclusion k) = 0 ∧ (D.modelAContract k).allocation (D.modelAExclusion k) = 0
  certain : (D.modelAContract k).allocation D.monopolyQuantile = 1
  recovery : D.TailRiskRegular → ∀ x : ℝ → ℝ, ContinuousOn x (Icc D.monopolyQuantile.val (D.modelAExclusion k)) →
    x (D.modelAExclusion k) = 0 →
    (∀ q ∈ Ioo D.monopolyQuantile.val (D.modelAExclusion k), HasDerivAt x (deriv (D.modelAContract k).payment q/D.value q) q) →
    EqOn x (D.modelAContract k).allocation (Icc D.monopolyQuantile.val (D.modelAExclusion k))

theorem ValuationDistribution.modelA_closed_form (G : ValuationDistribution) {k : ℝ} (hk : 0 < k) :
    ModelAClosedForm G.demand k := by
  let D := G.demand
  let b := D.modelAExclusion k
  have hb := (D.modelAExclusion_mem hk).1
  have hi (q : ℝ) (hq : q ∈ Icc D.monopolyQuantile.val b) : q ∈ Ico D.monopolyQuantile.val 1 := ⟨hq.1,hq.2.trans_lt hb.2⟩
  have arc (h : D.TailRiskRegular) := D.modelA_contact_arc hk isOpen_Ioo (Subset.rfl (s := Ioo D.monopolyQuantile.val b))
    (fun q hq => (D.tailContact_iff_riskRegular.mpr h) (hi q (Ioo_subset_Icc_self hq)))
  have lip := D.modelACandidate_lipschitz hb
  have ex := D.modelACandidate_excluded (le_refl b)
  refine ⟨fun _ _ _ ho hc hs => D.screeningODE_iff_closedForm ho hc hs,D.modelA_boundary_mean hk,?_,arc,
    lip.2.choose_spec.continuousOn.continuousAt (Icc_mem_nhds (D.monopolyQuantile_mem_Ioo.1.trans hb.1) hb.2),
    ⟨ex.2,ex.1⟩,(D.modelAContract_full hk (right_mem_Icc.mpr D.monopolyQuantile.property.1)).1,?_⟩
  · intro h q hq
    exact D.modelA_fee_closedForm_at_contact hk (D.tail_subset_interior (hi q hq)) hq.2
      (D.tailContact_iff_riskRegular.mpr h (hi q hq))
  · intro h x hx hx0 hdx
    apply D.allocation_eq_of_screening_derivative hx _ (hx0.trans ex.1.symm) hdx (arc h).2
    exact lip.1.choose_spec.continuousOn.mono (Icc_subset_Icc D.monopolyQuantile.property.1 hb.2.le)

end MV
