import MV.ModelACandidateScore
import MV.ModelAPooling
import MV.OptimalValue

/-! # Global verification under unconditional payments

The first-order score is bounded for every feasible competitor. The exact
remainder is minus the risk weight times the variance of the fee difference.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV
variable {D : Demand} {m n : Schedule}

theorem Feasible.modelA_payoff_difference (hm : Feasible D m) (hn : Feasible D n)
    {lam : ℝ} (hl : 0 < lam) :
    let μ := (m.moments .unconditional).mean
    let δ := (n.moments .unconditional).mean-μ
    let s := μ+1/(2*lam)
    (n.moments .unconditional).payoff lam-(m.moments .unconditional).payoff lam =
      2*lam*(∫ q, (s-m.payment q)*(n.payment q-m.payment q) ∂quantileMeasure) -
      lam*∫ q, ((n.payment q-m.payment q)-δ)^2 ∂quantileMeasure := by
  let μ := (m.moments .unconditional).mean
  let δ := (n.moments .unconditional).mean-μ
  let s := μ+1/(2*lam)
  let d q := n.payment q-m.payment q
  have hd : MemLp d 2 quantileMeasure := hn.payment_memLp_two.sub hm.payment_memLp_two
  have hdi : Integrable d quantileMeasure := hn.payment_integrable.sub hm.payment_integrable
  have hi : Integrable (fun q => (s-m.payment q)*d q) quantileMeasure :=
    ((memLp_const s).sub hm.payment_memLp_two).integrable_mul hd
  have hz : Integrable (fun q => (d q-δ)^2) quantileMeasure := (hd.sub (memLp_const δ)).integrable_sq
  have hS : Integrable (fun q => (n.payment q)^2-(m.payment q)^2) quantileMeasure := hn.payment_sq_integrable.sub hm.payment_sq_integrable
  have hdiff : ∫ q, d q ∂quantileMeasure = δ := integral_sub hn.payment_integrable hm.payment_integrable
  have hsq : (∫ q, ((n.payment q)^2-(m.payment q)^2) ∂quantileMeasure) =
      (n.moments .unconditional).second-(m.moments .unconditional).second :=
    integral_sub hn.payment_sq_integrable hm.payment_sq_integrable
  have he : (∫ q, 2*lam*((s-m.payment q)*d q)-lam*(d q-δ)^2 ∂quantileMeasure) =
      ∫ q, (2*lam*(s+δ)*d q-lam*((n.payment q)^2-(m.payment q)^2))-lam*δ^2 ∂quantileMeasure := by
    apply integral_congr_ae (.of_forall fun q => ?_)
    dsimp [d]
    ring
  have hR : Integrable (fun q => 2*lam*(s+δ)*d q-lam*((n.payment q)^2-(m.payment q)^2)) quantileMeasure :=
    (hdi.const_mul _).sub (hS.const_mul _)
  rw [integral_sub (hi.const_mul _) (hz.const_mul _),integral_sub hR (integrable_const _),
    integral_sub (hdi.const_mul _) (hS.const_mul _)] at he
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,hdiff,hsq] at he
  change _ = 2*lam*(∫ q, (s-m.payment q)*d q ∂quantileMeasure) - lam*∫ q, (d q-δ)^2 ∂quantileMeasure
  rw [he]
  dsimp only [s,δ,μ,Moments.payoff,Moments.variance]
  field_simp
  ring

namespace Demand
variable (D : Demand)

theorem modelACandidate_variation {lam b : ℝ} (hb : b ∈ D.scalarRoots lam) {n : Schedule} (hn : Feasible D n) :
    let m := D.modelACandidate b
    let s := (m.moments .unconditional).mean+1/(2*lam)
    (∫ q, (s-m.payment q)*(n.payment q-m.payment q) ∂quantileMeasure) ≤ 0 := by
  let m := D.modelACandidate b
  let h := D.truncatedSlope b
  let J := D.slopePrimitive b
  have hj : 0 < J := D.slopePrimitive_pos hb.1
  have hf := D.modelACandidate_feasible hb.1
  have hh : MemLp h 2 quantileMeasure :=
    memLp_of_bounded (.of_forall fun q => ⟨(D.envelopeSlope_pos ((min_le_right q b).trans_lt hb.1.2)).le,
      D.envelopeSlope_monotone_before_one ((min_le_right q b).trans_lt hb.1.2) hb.1.2 (min_le_right q b)⟩)
      (D.truncatedSlope_continuous hb.1.2).aestronglyMeasurable 2
  have d (q : ℝ) : ((m.moments .unconditional).mean+1/(2*lam)-m.payment q)*(n.payment q-m.payment q) =
      (h q*n.payment q-h q*m.payment q)/J := by
    rw [D.modelACandidate_benchmark hb]
    dsimp only [h,m,modelACandidate,truncatedSlope,J]
    ring
  change (∫ q, ((m.moments .unconditional).mean+1/(2*lam)-m.payment q)*(n.payment q-m.payment q) ∂quantileMeasure) ≤ 0
  simp_rw [d]
  have hnI : Integrable (fun q => h q*n.payment q) quantileMeasure := hh.integrable_mul hn.payment_memLp_two
  have hmI : Integrable (fun q => h q*m.payment q) quantileMeasure := hh.integrable_mul hf.payment_memLp_two
  rw [integral_div,integral_sub hnI hmI]
  change ((∫ q, D.truncatedSlope b q*n.payment q ∂quantileMeasure)-(∫ q, D.truncatedSlope b q*(D.modelACandidate b).payment q ∂quantileMeasure))/J ≤ 0
  rw [D.truncatedSlope_candidate_eq hb.1]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (D.truncatedSlope_feasible_bound hb.1 hn)) hj.le

theorem modelACandidate_optimal {lam b : ℝ} (hl : 0 < lam) (hb : b ∈ D.scalarRoots lam) :
    OptimalAt {m | Feasible D m} (fun m => m.moments .unconditional) lam (D.modelACandidate b) := by
  have hf := D.modelACandidate_feasible hb.1
  refine ⟨hf,fun n hn => sub_nonpos.mp ?_⟩
  rw [hf.modelA_payoff_difference hn hl]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hl.le)
    (D.modelACandidate_variation hb hn)).trans (mul_nonneg hl.le (integral_nonneg fun q => sq_nonneg _)))

theorem modelACandidate_feeDifference_constant {lam b : ℝ} (hl : 0 < lam) (hb : b ∈ D.scalarRoots lam)
    {n : Schedule} (hn : OptimalAt {m | Feasible D m} (fun m => m.moments .unconditional) lam n) :
    let m := D.modelACandidate b
    (fun q => n.payment q-m.payment q) =ᵐ[quantileMeasure] (fun _ => (n.moments .unconditional).mean-(m.moments .unconditional).mean) := by
  let m := D.modelACandidate b
  let δ := (n.moments .unconditional).mean-(m.moments .unconditional).mean
  let z q := (n.payment q-m.payment q)-δ
  have hf := D.modelACandidate_feasible hb.1
  have hn' : Feasible D n := hn.1
  have hz : MemLp z 2 quantileMeasure := (hn'.payment_memLp_two.sub hf.payment_memLp_two).sub (memLp_const δ)
  have hzero : (∫ q, (z q)^2 ∂quantileMeasure) = 0 := by
    have eq := hf.modelA_payoff_difference hn' hl
    have hv := D.modelACandidate_variation hb hn'
    have ho := hn.2 _ hf
    have hh : lam*(∫ q, (z q)^2 ∂quantileMeasure) ≤ 0 := by
      change _ ≤ (n.moments .unconditional).payoff lam at ho
      linarith only [eq,ho,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ)≤2) hl.le) hv]
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hl) (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun q => sq_nonneg (z q)) hz.integrable_sq).mp hzero
  exact hae.mono fun q h => sub_eq_zero.mp (sq_eq_zero_iff.mp h)

end Demand
end MV
