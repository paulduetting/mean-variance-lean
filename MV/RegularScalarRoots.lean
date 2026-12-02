import MV.NoIroning
import MV.ModelACutoffJumps

/-! # Scalar-root selection under weak and strict tail curvature -/

noncomputable section
open Set

namespace MV.Demand
variable (D : Demand)

/-- Even with full contact, an intrinsically affine interval of reciprocal value gives multiple trial cutoffs at one weight. -/
theorem regular_affine_multiple_roots (hr : D.TailRiskRegular) {a d m c : ℝ} (ha : D.monopolyQuantile.val < a)
    (had : a < d) (hd : d < 1) (hline : EqOn (fun q => (D.value q)⁻¹) (fun q => m*q+c) (Icc a d)) :
    ∃ k : ℝ, 0 < k ∧ a ∈ D.scalarRoots k ∧ d ∈ D.scalarRoots k ∧
      EqOn (D.modelACandidate a).allocation (D.modelACandidate d).allocation (Icc 0 1) ∧
      EqOn (D.modelACandidate a).payment (D.modelACandidate d).payment (Icc 0 1) := by
  have hatt := D.tailContact_iff_riskRegular.mpr hr
  have he : EqOn D.reciprocalEnvelope (fun q => m*q+c) (Icc a d) := by
    intro q hq
    have hi : q ∈ Ico D.monopolyQuantile.val 1 := ⟨ha.le.trans hq.1,hq.2.trans_lt hd⟩
    exact (hatt hi).trans ((if_neg (D.tail_subset_interior hi).1.ne').trans (hline hq))
  obtain ⟨k,hk,hroot,hdroot⟩ := D.exists_weight_of_affine_tail ha had hd he
  exact ⟨k,hk,hroot,hdroot,D.modelACandidate_root_independent hroot hdroot⟩

/-- Strictly positive curvature on the open tail suffices for uniqueness of the scalar root. -/
theorem scalarRoots_singleton_of_strict_curvature
    (hp : ∀ q ∈ Ioo D.monopolyQuantile.val 1, 0 < 1+deriv D.kappa q) {k : ℝ} (hk : 0 < k) :
    D.scalarRoots k = {D.modelAExclusion k} := by
  have hr := D.tail_convex_iff_riskRegular.mp (D.tail_convex_of_open_curvature (fun q hq => (hp q hq).le))
  let S := Ioo D.monopolyQuantile.val 1
  have hi {q : ℝ} (hq : q ∈ S) := D.tail_subset_interior (Ioo_subset_Ico_self hq)
  have hmono : StrictMonoOn D.reciprocalValueSlope S := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun q hq => (D.hasDerivAt_reciprocalValueSlope (hi hq)).continuousAt.continuousWithinAt)
    intro q hq
    have hq' : q ∈ S := interior_subset hq
    rw [(D.hasDerivAt_reciprocalValueSlope (hi hq')).deriv]
    exact mul_pos (div_pos (sq_pos_of_ne_zero (D.deriv_neg _ (hi hq')).ne) (pow_pos (D.value_pos_interior (hi hq')) _)) (hp q hq')
  have he {q : ℝ} (hq : q ∈ S) : D.envelopeSlope q = D.reciprocalValueSlope q :=
    D.envelopeSlope_at_contact (hi hq) (D.tailContact_iff_riskRegular.mpr hr (Ioo_subset_Ico_self hq))
  have hb := D.modelAExclusion_mem hk
  ext x
  refine ⟨fun hx => ?_,fun hx => (mem_singleton_iff.mp hx) ▸ hb⟩
  obtain ⟨hc,hn⟩ := D.scalarRoots_compact_nonempty hk
  have hbx : D.modelAExclusion k ≤ x := (hc.isLeast_sInf hn).2 hx
  have hh := (D.modelAScalar_compare hb.1 hx.1 hbx).2.mp (hx.2.trans hb.2.symm)
  exact mem_singleton_iff.mpr (hmono.injOn hx.1 hb.1 ((he hx.1).symm.trans (hh.trans (he hb.1))))

end MV.Demand
