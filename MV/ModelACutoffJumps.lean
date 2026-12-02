import MV.ModelACutoffLimits

/-! # Affine tail intervals and jumps in the exclusion boundary -/

noncomputable section
open Set Filter Topology

namespace MV.Demand
variable (D : Demand)

/-- Both endpoints of an affine tail segment solve the scalar equation at one positive weight. -/
theorem exists_weight_of_affine_tail {a d m c : ℝ} (ha : D.monopolyQuantile.val < a)
    (had : a < d) (hd : d < 1) (hline : EqOn D.reciprocalEnvelope (fun q => m*q+c) (Icc a d)) :
    ∃ l : ℝ, 0 < l ∧ a ∈ D.scalarRoots l ∧ d ∈ D.scalarRoots l := by
  have ha' : a ∈ Ioo D.monopolyQuantile.val 1 := ⟨ha,had.trans hd⟩
  have hd' : d ∈ Ioo D.monopolyQuantile.val 1 := ⟨ha.trans had,hd⟩
  obtain ⟨l,hl,hroot⟩ := D.exists_weight_of_tail ha'
  have hs := (D.envelopeSlope_on_affine had hd hline (right_mem_Icc.mpr had.le)).trans
    (D.envelopeSlope_on_affine had hd hline (left_mem_Icc.mpr had.le)).symm
  have hroot' : d ∈ D.scalarRoots l := ⟨hd',((D.modelAScalar_compare ha' hd' had.le).2.mpr hs).trans hroot.2⟩
  exact ⟨l,hl,hroot,hroot'⟩

/-- A tail segment on which the envelope is affine belongs to a single root interval.
The chosen cutoff lies weakly below the segment and its right limit weakly above it. -/
theorem modelAExclusion_jump_of_affine {a d m c : ℝ} (ha : D.monopolyQuantile.val < a)
    (had : a < d) (hd : d < 1) (hline : EqOn D.reciprocalEnvelope (fun q => m*q+c) (Icc a d)) :
    ∃ l : ℝ, 0 < l ∧ D.modelAExclusion l ≤ a ∧ d ≤ sSup (D.scalarRoots l) ∧
      Tendsto D.modelAExclusion (𝓝[>] l) (𝓝 (sSup (D.scalarRoots l))) ∧ ¬ ContinuousAt D.modelAExclusion l := by
  obtain ⟨l,hl,hroot,hroot'⟩ := D.exists_weight_of_affine_tail ha had hd hline
  obtain ⟨hc,hn⟩ := D.scalarRoots_compact_nonempty hl
  have hL := (hc.isLeast_sInf hn).2 hroot
  have hR := (hc.isGreatest_sSup hn).2 hroot'
  refine ⟨l,hl,hL,hR,(D.modelAExclusion_oneSided hl).2,?_⟩
  exact fun h => ((hL.trans_lt had).trans_le hR).ne ((D.modelAExclusion_continuousAt_iff hl).mp h)

/-- The full jump interval is affine, even if part of it consists of contacts with the obstacle. -/
theorem scalarRoots_affine {l : ℝ} (hl : 0 < l) :
    let a := D.modelAExclusion l
    EqOn D.reciprocalEnvelope (fun q => D.envelopeSlope a*(q-a)+D.reciprocalEnvelope a) (D.scalarRoots l) := by
  intro a q hq
  have ha := D.modelAExclusion_mem hl
  obtain ⟨hc,hn⟩ := D.scalarRoots_compact_nonempty hl
  have haq : a ≤ q := (hc.isLeast_sInf hn).2 hq
  change D.reciprocalEnvelope q = D.envelopeSlope a*(q-a)+D.reciprocalEnvelope a
  rcases haq.eq_or_lt with he | haq
  · rw [he,sub_self,mul_zero,zero_add]
  have hs : D.envelopeSlope q = D.envelopeSlope a :=
    (D.modelAScalar_compare ha.1 hq.1 haq.le).2.mp (hq.2.trans ha.2.symm)
  have hc' : ContinuousOn D.reciprocalEnvelope (Icc a q) :=
    D.reciprocalEnvelope_contDiff.continuousOn.mono fun _ h => h.2.trans_lt hq.1.2
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope D.reciprocalEnvelope D.envelopeSlope haq hc'
    (fun z hz => D.hasDerivAt_envelope_before_one (hz.2.trans hq.1.2))
  have hza := (D.envelopeSlope_monotone_before_one (hz.2.trans hq.1.2) hq.1.2 hz.2.le).trans_eq hs
  have haz := D.envelopeSlope_monotone_before_one ha.1.2 (hz.2.trans hq.1.2) hz.1.le
  rw [le_antisymm hza haz] at he
  linarith only [(eq_div_iff (sub_pos.mpr haq).ne').mp he]

/-- Each strict obstacle gap beyond the monopoly cutoff is crossed by a genuine jump. -/
theorem modelAExclusion_jump_of_gap {z : ℝ} (hz : z ∈ Ioo D.monopolyQuantile.val 1)
    (hgap : D.reciprocalEnvelope z < D.reciprocalObstacle z) :
    ∃ l : ℝ, 0 < l ∧ D.modelAExclusion l < z ∧ z < sSup (D.scalarRoots l) ∧ ¬ ContinuousAt D.modelAExclusion l := by
  obtain ⟨m,c,he⟩ := D.reciprocalEnvelope_affine_near ⟨D.monopolyQuantile_mem_Ioo.1.trans hz.1,hz.2⟩ hgap
  obtain ⟨a,d,_,hnh,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem (Ioo_mem_nhds hz.1 hz.2) he)
  obtain ⟨haz,hzd⟩ := Icc_mem_nhds_iff.mp hnh
  have had := haz.trans hzd
  obtain ⟨l,hl,hL,hR,_,hjump⟩ := D.modelAExclusion_jump_of_affine
    (hsub (left_mem_Icc.mpr had.le)).1.1 had (hsub (right_mem_Icc.mpr had.le)).1.2 (fun _ h => (hsub h).2)
  exact ⟨l,hl,hL.trans_lt haz,hzd.trans_le hR,hjump⟩

end MV.Demand
