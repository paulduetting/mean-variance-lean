import MV.ModelAUniqueness

/-! # Theorem 1 from the valuation law

The root interval, allocation and fee are constructed from the valuation law.
Every feasible Model A optimizer agrees with the displayed contract almost
everywhere. The region and pooling statements refer to its continuous version.
-/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

namespace MV

/-- At every quantile the continuous candidate equals its strict-tie cutoff representative. -/
theorem Demand.modelACandidate_canonical (D : Demand) {b : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) :
    let m := D.modelACandidate b
    let n := mixture D (D.modelACandidate_feasible hb).cutoffLaw
    EqOn m.allocation n.allocation (Icc 0 1) ∧ EqOn m.payment n.payment (Icc 0 1) := by
  let m := D.modelACandidate b
  let ν := (D.modelACandidate_feasible hb).cutoffLaw
  have he := (D.modelACandidate_feasible hb).cutoffLaw_represents
  obtain ⟨hx,hp⟩ := D.modelACandidate_lipschitz hb
  have both (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      m.allocation q=(mixture D ν).allocation q ∧ m.payment q=(mixture D ν).payment q := by
    rcases hq.2.lt_or_eq with h | rfl
    · have hind : 𝓝[≥] q ≤ 𝓝[Icc (0:ℝ) 1] q := by
        apply nhdsWithin_le_iff.mpr
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy hyr
        exact ⟨hq.1.trans hy,le_of_lt hyr⟩
      exact ⟨eq_of_ae_eq_rightContinuous he.allocation ⟨hq.1,h⟩
        ((hx.choose_spec.continuousOn q hq).tendsto.mono_left hind) (mixture_allocation_rightContinuous _ _ _),
        eq_of_ae_eq_rightContinuous he.payment ⟨hq.1,h⟩
        ((hp.choose_spec.continuousOn q hq).tendsto.mono_left hind) (mixture_payment_rightContinuous _ _ _)⟩
    · have hnull := D.modelACandidate_excluded hb.2.le
      have hx0 : (mixture D ν).allocation 1=0 := by
        simp only [mixture,posted,show ∀ t : Quantile, ¬ (1:ℝ)<t.val from fun t => t.property.2.not_gt,if_false,integral_zero]
      have hp0 := (mixture_feasible D ν).payment_zero_of_no_allocation (⊤ : Quantile) hx0
      exact ⟨hnull.1.trans hx0.symm,hnull.2.trans hp0.symm⟩
  exact ⟨fun q hq => (both q hq).1,fun q hq => (both q hq).2⟩

/-- All assertions of the general Model A theorem for the smallest root. -/
structure ModelACharacterization (D : Demand) (lam b : ℝ) (m : Schedule) : Prop where
  smallest : IsLeast (D.scalarRoots lam) b
  threshold : b ∈ Ioo D.monopolyQuantile.val 1 ∧ D.value b ∈ Ioo 0 (D.value D.monopolyQuantile)
  formula : ∀ q ∈ Ico (0:ℝ) 1, m.allocation q=max (1-D.slopePrimitive q/D.slopePrimitive b) 0 ∧
    m.payment q=max (D.envelopeSlope b-D.envelopeSlope q) 0/D.slopePrimitive b
  terminal : m.allocation 1=0 ∧ m.payment 1=0
  same_contract : ∀ r ∈ D.scalarRoots lam, EqOn m.allocation (D.modelACandidate r).allocation (Icc 0 1) ∧
    EqOn m.payment (D.modelACandidate r).payment (Icc 0 1)
  optimal : OptimalAt {n | Feasible D n} (fun n => n.moments .unconditional) lam m
  unique_ae : ∀ n, OptimalAt {j | Feasible D j} (fun j => j.moments .unconditional) lam n → n.AgreesAE m
  lipschitz : (∃ K : ℝ≥0, LipschitzOnWith K m.allocation (Icc 0 1)) ∧ (∃ K : ℝ≥0, LipschitzOnWith K m.payment (Icc 0 1))
  canonical : ∃ ν : CutoffLaw, EqOn m.allocation (mixture D ν).allocation (Icc 0 1) ∧ EqOn m.payment (mixture D ν).payment (Icc 0 1)
  full : ∀ q ∈ Icc (0:ℝ) D.monopolyQuantile.val, m.allocation q=1 ∧ m.payment q=(D.envelopeSlope b-D.initialSlope)/D.slopePrimitive b
  fractional : ∀ q ∈ Ioo D.monopolyQuantile.val b, m.allocation q ∈ Ioo 0 1
  excluded : ∀ q ∈ Icc b 1, m.allocation q=0 ∧ m.payment q=0
  pooling : ∀ a d l k : ℝ, 0 ≤ a → a ≤ d → d < 1 → EqOn D.reciprocalEnvelope (fun q => l*q+k) (Icc a d) →
    m.allocation a=m.allocation d ∧ m.payment a=m.payment d
  fee_bound : (D.envelopeSlope b-D.initialSlope)/D.slopePrimitive b <
    min (D.value D.monopolyQuantile) (D.envelopeSlope b/D.slopePrimitive b)
  mean : (m.moments .unconditional).mean=(b*D.envelopeSlope b-D.reciprocalEnvelope b)/D.slopePrimitive b
  benchmark : (m.moments .unconditional).mean+1/(2*lam)=D.envelopeSlope b/D.slopePrimitive b
  value : optimalValue D .unconditional lam=(m.moments .unconditional).mean/2+lam/D.slopePrimitive b

theorem ValuationDistribution.modelA_characterization (G : ValuationDistribution) {lam : ℝ} (hl : 0 < lam) :
    let D := G.demand
    let b := sInf (D.scalarRoots lam)
    ModelACharacterization D lam b (D.modelACandidate b) := by
  let D := G.demand
  let b := sInf (D.scalarRoots lam)
  have hc := D.scalarRoots_compact_nonempty hl
  have hleast := hc.1.isLeast_sInf hc.2
  have hb : b ∈ D.scalarRoots lam := hleast.1
  let t : Quantile := ⟨b,(D.monopolyQuantile_mem_Ioo.1.trans hb.1.1).le,hb.1.2.le⟩
  exact ⟨hleast,⟨hb.1,D.value_pos_of_lt_one (q := t) hb.1.2,D.strictAntiOn D.monopolyQuantile.property t.property hb.1.1⟩,
    fun _ h => D.modelACandidate_positive_parts hb.1 h,D.modelACandidate_excluded hb.1.2.le,
    fun _ hr => D.modelACandidate_root_independent hb hr,D.modelACandidate_optimal hl hb,
    fun _ hn => D.modelACandidate_unique hl hb hn,D.modelACandidate_lipschitz hb.1,
    ⟨_,D.modelACandidate_canonical hb.1⟩,fun _ h => D.modelACandidate_full hb.1 h,
    fun _ h => D.modelACandidate_screens hl h,fun _ h => D.modelACandidate_excluded h.1,
    fun _ _ _ _ _ had hd he => D.modelACandidate_pools had hd he,D.modelACandidate_fee_bounds hb,
    D.modelACandidate_mean hb.1,D.modelACandidate_benchmark hb,D.modelACandidate_value hl hb⟩

end MV
