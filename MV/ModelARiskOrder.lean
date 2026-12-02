import MV.ModelACharacterization

/-! # The canonical Model A schedule as the risk weight varies -/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV.Demand

variable (D : Demand)

/-- The left endpoint of the risk equation's solution interval. -/
def modelAExclusion (lam : ℝ) : ℝ := sInf (D.scalarRoots lam)

/-- The continuous representative constructed in Theorem 1. -/
def modelAContract (lam : ℝ) : Schedule := D.modelACandidate (D.modelAExclusion lam)

/-- The fee paid by every type receiving the item with certainty. -/
def fullAllocationFee (lam : ℝ) : ℝ :=
  (D.envelopeSlope (D.modelAExclusion lam) - D.initialSlope) / D.slopePrimitive (D.modelAExclusion lam)

theorem modelAExclusion_mem {lam : ℝ} (hl : 0 < lam) : D.modelAExclusion lam ∈ D.scalarRoots lam :=
  (D.scalarRoots_interval hl).1

theorem modelAContract_feasible {lam : ℝ} (hl : 0 < lam) : Feasible D (D.modelAContract lam) :=
  D.modelACandidate_feasible (D.modelAExclusion_mem hl).1

theorem modelAContract_full {lam q : ℝ} (hl : 0 < lam) (hq : q ∈ Icc 0 D.monopolyQuantile.val) :
    (D.modelAContract lam).allocation q = 1 ∧ (D.modelAContract lam).payment q = D.fullAllocationFee lam :=
  D.modelACandidate_full (D.modelAExclusion_mem hl).1 hq

theorem modelAContract_full_iff {lam : ℝ} (hl : 0 < lam) (q : Quantile) :
    (D.modelAContract lam).allocation q = 1 ↔ q.val ≤ D.monopolyQuantile.val := by
  refine ⟨fun he => ?_, fun h => (D.modelAContract_full hl ⟨q.property.1,h⟩).1⟩
  by_contra! h
  rcases lt_or_ge q.val (D.modelAExclusion lam) with hq | hq
  · exact ((D.modelACandidate_screens hl ⟨h,hq⟩).2.ne) he
  · exact zero_ne_one ((D.modelACandidate_excluded hq).1.symm.trans he)

theorem scalarRoots_ordered {k l a b : ℝ} (hk : 0 < k) (hkl : k < l)
    (ha : a ∈ D.scalarRoots k) (hb : b ∈ D.scalarRoots l) :
    a < b ∧ D.envelopeSlope a < D.envelopeSlope b := by
  have ht : D.modelAScalar b < D.modelAScalar a := by
    rw [ha.2,hb.2]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hab : a < b := lt_of_not_ge fun h => ht.not_ge (D.modelAScalar_antitone hb.1 ha.1 h)
  refine ⟨hab,(D.envelopeSlope_monotone_before_one ha.1.2 hb.1.2 hab.le).lt_of_ne ?_⟩
  exact fun he => ht.ne ((D.modelAScalar_compare ha.1 hb.1 hab.le).2.mpr he.symm)

theorem modelAExclusion_strictMono : StrictMonoOn D.modelAExclusion (Ioi 0) := by
  intro k hk l hl hkl
  exact (D.scalarRoots_ordered hk hkl (D.modelAExclusion_mem hk) (D.modelAExclusion_mem hl)).1

theorem modelA_normalizer_strictMono :
    StrictMonoOn (fun lam => D.slopePrimitive (D.modelAExclusion lam)) (Ioi 0) := by
  intro k hk l hl hkl
  have ha := (D.modelAExclusion_mem hk).1
  have hb := (D.modelAExclusion_mem hl).1
  obtain ⟨hab,hh⟩ := D.scalarRoots_ordered hk hkl (D.modelAExclusion_mem hk) (D.modelAExclusion_mem hl)
  have hpos := D.monopolyQuantile_mem_Ioo.1.trans ha.1
  have hc := (mul_pos D.initialSlope_pos hpos).trans_le (D.initialLine_le ⟨hpos.le,ha.2⟩)
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr hh)).trans_le (D.slopePrimitive_increment hab.le hb.2).1)

theorem modelA_allocation_monotone (q : Quantile) :
    MonotoneOn (fun lam => (D.modelAContract lam).allocation q) (Ioi 0) := by
  intro k hk l hl hkl
  have ha := (D.modelAExclusion_mem hk).1
  have hb := (D.modelAExclusion_mem hl).1
  rcases q.property.2.lt_or_eq with hq | hq
  · have hqi : q.val ∈ Ico (0:ℝ) 1 := ⟨q.property.1,hq⟩
    have hJq : 0 ≤ D.slopePrimitive q := D.slopePrimitive_zero ▸
      D.slopePrimitive_monotone ⟨le_rfl,zero_lt_one⟩ hqi q.property.1
    change (D.modelACandidate _).allocation _ ≤ (D.modelACandidate _).allocation _
    rw [(D.modelACandidate_positive_parts ha hqi).1,(D.modelACandidate_positive_parts hb hqi).1]
    exact max_le_max_right _ (sub_le_sub_left (div_le_div_of_nonneg_left hJq
      (D.slopePrimitive_pos ha) (D.modelA_normalizer_strictMono.monotoneOn hk hl hkl)) _)
  · exact ((D.modelACandidate_excluded (ha.2.le.trans_eq hq.symm)).1.trans
      (D.modelACandidate_excluded (hb.2.le.trans_eq hq.symm)).1.symm).le

theorem reciprocalEnvelope_strictMono : StrictMonoOn D.reciprocalEnvelope (Iio 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio _) D.reciprocalEnvelope_contDiff.continuousOn
  intro x hx
  exact D.envelopeSlope_pos (show x ∈ Iio (1:ℝ) from interior_subset hx)

/-- Mass accumulated strictly before the upper limit gives a strict endpoint bound on the integral. -/
theorem slopePrimitive_lt_endpoint {b : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) :
    D.slopePrimitive b < D.reciprocalEnvelope b * (D.envelopeSlope b - D.initialSlope) := by
  obtain ⟨d,had,hdb⟩ := exists_between hb.1
  have hd : d ∈ Ioo D.monopolyQuantile.val 1 := ⟨had,hdb.trans hb.2⟩
  have h₁ := (D.slopePrimitive_increment had.le hd.2).2
  rw [D.slopePrimitive_initial (right_mem_Icc.mpr D.monopolyQuantile.property.1),
    D.envelopeSlope_initial le_rfl,sub_zero] at h₁
  have h₂ := mul_lt_mul_of_pos_right (D.reciprocalEnvelope_strictMono hd.2 hb.2 hdb)
    (sub_pos.mpr (D.envelopeSlope_strict_after_monopoly hd))
  linarith only [h₁,h₂,(D.slopePrimitive_increment hdb.le hb.2).2]

theorem fullAllocationFee_strictAnti : StrictAntiOn D.fullAllocationFee (Ioi 0) := by
  intro k hk l hl hkl
  have ha := (D.modelAExclusion_mem hk).1
  have hb := (D.modelAExclusion_mem hl).1
  obtain ⟨hab,hh⟩ := D.scalarRoots_ordered hk hkl (D.modelAExclusion_mem hk) (D.modelAExclusion_mem hl)
  apply (div_lt_div_iff₀ (D.slopePrimitive_pos hb) (D.slopePrimitive_pos ha)).mpr
  have h₁ := mul_lt_mul_of_pos_right (D.slopePrimitive_lt_endpoint ha) (sub_pos.mpr hh)
  have h₂ := mul_le_mul_of_nonneg_right (D.slopePrimitive_increment hab.le hb.2).1
    (sub_nonneg.mpr (D.envelopeSlope_strict_after_monopoly ha).le)
  linarith only [h₁,h₂]

end MV.Demand
