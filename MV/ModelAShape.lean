import MV.ModelAVerification

/-! # Regularity, pooling, prices and the optimized value in Theorem 1 -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

namespace MV
namespace Demand
variable (D : Demand)

private theorem primitive_lipschitz {b : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K D.slopePrimitive (Icc 0 b) := by
  have hsub : Icc 0 b ⊆ Iio (1:ℝ) := fun _ hx => hx.2.trans_lt hb.2
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (D.envelopeSlope_lipschitz_before_one.mono hsub)
  have bpos := D.monopolyQuantile_mem_Ioo.1.trans hb.1
  let C : ℝ≥0 := ⟨D.reciprocalEnvelope b,(mul_pos D.initialSlope_pos bpos).le.trans (D.initialLine_le ⟨bpos.le,hb.2⟩)⟩
  have bound {a c : ℝ} (ha : a ∈ Icc 0 b) (hc : c ∈ Icc 0 b) (hac : a ≤ c) :
      dist (D.slopePrimitive a) (D.slopePrimitive c) ≤ ↑(C*K)*dist a c := by
    have hJ := D.slopePrimitive_monotone ⟨ha.1,hsub ha⟩ ⟨hc.1,hsub hc⟩ hac
    have hh := D.envelopeSlope_monotone_before_one (hsub ha) (hsub hc) hac
    have hk := hK.dist_le_mul a ha c hc
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hh)] at hk
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hJ)]
    have hC := D.reciprocalEnvelope_monotone (hsub hc) hb.2 hc.2
    change _ ≤ (D.reciprocalEnvelope b*K)*dist a c
    linarith only [(D.slopePrimitive_increment hac (hsub hc)).2,
      mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hh),mul_le_mul_of_nonneg_left hk C.property]
  refine ⟨C*K,LipschitzOnWith.of_dist_le_mul (fun a ha c hc => ?_)⟩
  rcases le_total a c with h | h
  · exact bound ha hc h
  · simpa only [dist_comm c,dist_comm (D.slopePrimitive c)] using bound hc ha h

theorem modelACandidate_lipschitz {b : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) :
    (∃ K : ℝ≥0, LipschitzOnWith K (D.modelACandidate b).allocation (Icc 0 1)) ∧
    (∃ K : ℝ≥0, LipschitzOnWith K (D.modelACandidate b).payment (Icc 0 1)) := by
  have hsub : Icc 0 b ⊆ Iio (1:ℝ) := fun _ hx => hx.2.trans_lt hb.2
  have hclip : MapsTo (fun q : ℝ => min q b) (Icc 0 1) (Icc 0 b) :=
    fun _ hx => ⟨le_min hx.1 (D.monopolyQuantile_mem_Ioo.1.trans hb.1).le,min_le_right _ _⟩
  have comp {f : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 b)) (A : ℝ) :
      ∃ L : ℝ≥0, LipschitzOnWith L (fun q => (A-f (min q b))/D.slopePrimitive b) (Icc 0 1) := by
    have h₁ := hK.comp (LipschitzWith.id.min_const b).lipschitzOnWith hclip
    have h₂ := (LipschitzWith.const A).lipschitzOnWith.sub h₁
    have h₃ := (lipschitzWith_smul (β := ℝ) (D.slopePrimitive b)⁻¹).comp_lipschitzOnWith h₂
    refine ⟨‖(D.slopePrimitive b)⁻¹‖₊ * (0+K*1),?_⟩
    simpa only [Function.comp_def,id_eq,smul_eq_mul,div_eq_mul_inv,mul_comm (D.slopePrimitive b)⁻¹] using h₃
  obtain ⟨_,hJ⟩ := D.primitive_lipschitz hb
  obtain ⟨_,hh⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (D.envelopeSlope_lipschitz_before_one.mono hsub)
  exact ⟨comp hJ _,comp hh _⟩

/-- On a nondegenerate affine segment the envelope slope equals its affine slope, including at both endpoints. -/
theorem envelopeSlope_on_affine {a d m k : ℝ} (had : a < d) (hd : d < 1)
    (he : EqOn D.reciprocalEnvelope (fun x => m*x+k) (Icc a d)) {x : ℝ} (hx : x ∈ Icc a d) :
    D.envelopeSlope x = m := by
  have h₁ := (D.hasDerivAt_envelope_before_one (hx.2.trans_lt hd)).hasDerivWithinAt (s := Icc a d)
  have h₂ : HasDerivWithinAt D.reciprocalEnvelope m (Icc a d) x := by
    have hlin : HasDerivAt (fun q : ℝ => m*q+k) m x := by simpa using (((hasDerivAt_id x).const_mul m).add_const k)
    exact hlin.hasDerivWithinAt.congr_of_mem (fun _ hq => he hq) hx
  exact (h₁.derivWithin (uniqueDiffOn_Icc had x hx)).symm.trans (h₂.derivWithin (uniqueDiffOn_Icc had x hx))

/-- Endpoints of any affine segment give the same menu entry, including
segments crossing the chosen exclusion boundary. -/
theorem modelACandidate_pools {b a d m k : ℝ} (had : a ≤ d) (hd : d < 1)
    (he : EqOn D.reciprocalEnvelope (fun x => m*x+k) (Icc a d)) :
    (D.modelACandidate b).allocation a = (D.modelACandidate b).allocation d ∧
    (D.modelACandidate b).payment a = (D.modelACandidate b).payment d := by
  rcases had.eq_or_lt with rfl | had
  · exact ⟨rfl,rfl⟩
  have slope {x : ℝ} (hx : x ∈ Icc a d) := D.envelopeSlope_on_affine had hd he hx
  by_cases hba : b ≤ a
  · have e₁ := D.modelACandidate_excluded hba
    have e₂ := D.modelACandidate_excluded (hba.trans had.le)
    exact ⟨e₁.1.trans e₂.1.symm,e₁.2.trans e₂.2.symm⟩
  have ha' := le_of_not_ge hba
  have hz : min d b ∈ Icc a d := ⟨le_min had.le ha',min_le_left _ _⟩
  have hh := (slope (left_mem_Icc.mpr had.le)).trans (slope hz).symm
  have hJ := D.slopePrimitive_increment hz.1 (hz.2.trans_lt hd)
  simp only [← hh,sub_self,mul_zero] at hJ
  have hJE := sub_eq_zero.mp (le_antisymm hJ.2 hJ.1)
  simp only [modelACandidate,min_eq_left ha',hh,hJE,and_self]

theorem modelACandidate_fee_bounds {lam b : ℝ} (hb : b ∈ D.scalarRoots lam) :
    (D.envelopeSlope b-D.initialSlope)/D.slopePrimitive b <
      min (D.value D.monopolyQuantile) (D.envelopeSlope b/D.slopePrimitive b) := by
  have hf := D.modelACandidate_feasible hb.1
  have ha := D.monopolyQuantile_mem_Ioo
  have hm := D.modelACandidate_full hb.1 (right_mem_Icc.mpr ha.1.le)
  have hcont := (D.modelACandidate_lipschitz hb.1).1.choose_spec.continuousOn.continuousAt (Icc_mem_nhds ha.1 ha.2)
  have hu := hf.truthfulUtility_pos_of_rightContinuous ⟨ha.1.le,ha.2⟩ hcont.continuousWithinAt (by rw [hm.1]; norm_num)
  change 0 < D.value D.monopolyQuantile*(D.modelACandidate b).allocation D.monopolyQuantile-
    (D.modelACandidate b).payment D.monopolyQuantile at hu
  rw [hm.1,hm.2,mul_one] at hu
  exact lt_min (sub_pos.mp hu) ((div_lt_div_iff_of_pos_right (D.slopePrimitive_pos hb.1)).mpr (sub_lt_self _ D.initialSlope_pos))

theorem modelACandidate_value {lam b : ℝ} (hl : 0 < lam) (hb : b ∈ D.scalarRoots lam) :
    optimalValue D .unconditional lam =
      ((D.modelACandidate b).moments .unconditional).mean/2+lam/D.slopePrimitive b := by
  let m := D.modelACandidate b
  let J := D.slopePrimitive b
  have hf := D.modelACandidate_feasible hb.1
  have hj : J ≠ 0 := (D.slopePrimitive_pos hb.1).ne'
  have he (q : ℝ) : D.truncatedSlope b q*m.payment q = D.envelopeSlope b*m.payment q-J*(m.payment q)^2 := by
    have hp : J*m.payment q = D.envelopeSlope b-D.truncatedSlope b q := by
      dsimp only [m,J,modelACandidate,truncatedSlope]
      rw [mul_comm,div_mul_cancel₀ _ hj]
    linear_combination (m.payment q)*hp
  have hscore := D.truncatedSlope_candidate_eq hb.1
  change (∫ q, D.truncatedSlope b q*m.payment q ∂quantileMeasure) = 1 at hscore
  simp_rw [he] at hscore
  rw [integral_sub (hf.payment_integrable.const_mul _) (hf.payment_sq_integrable.const_mul _),
    integral_const_mul,integral_const_mul] at hscore
  change D.envelopeSlope b*(m.moments .unconditional).mean-J*(m.moments .unconditional).second = 1 at hscore
  have hs := D.modelACandidate_benchmark hb
  change (m.moments .unconditional).mean+1/(2*lam) = D.envelopeSlope b/J at hs
  rw [eq_div_iff hj] at hs
  rw [optimalValue_eq_of_optimal (D.modelACandidate_optimal hl hb)]
  change (m.moments .unconditional).payoff lam = (m.moments .unconditional).mean/2+lam/J
  unfold Moments.payoff Moments.variance
  field_simp at hs ⊢
  linear_combination 2*lam*hscore + (m.moments .unconditional).mean*hs

end Demand
end MV
