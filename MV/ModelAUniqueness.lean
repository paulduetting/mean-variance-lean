import MV.ModelAShape
import MV.PaymentIdentity

/-! # Identification of the optimal fee and allocation, up to null sets

A zero quadratic remainder identifies a fee difference up to a constant.
The lowest values force that constant to zero. With equal fees the normalized
difference of utilities has zero right derivative in the interior. Full trade
and exclusion at opposite ends identify the remaining allocation constant.
-/

noncomputable section
open Set Filter MeasureTheory Topology

namespace MV

private theorem payment_at_one {D : Demand} {m : Schedule} (hm : Feasible D m) :
    Tendsto m.payment (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hmem : ∀ᶠ q in 𝓝[<] (1:ℝ), q ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hv : Tendsto D.value (𝓝[<] (1:ℝ)) (𝓝 0) := by
    rw [← D.bottom]
    exact (D.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_le_iff.mpr (hmem.mono fun _ h => Ioo_subset_Icc_self h))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
  · exact hmem.mono fun q h => hm.payment_nonneg ⟨q,Ioo_subset_Icc_self h⟩
  · filter_upwards [hmem] with q h
    let t : Quantile := ⟨q,Ioo_subset_Icc_self h⟩
    exact (hm.payment_le t).trans (mul_le_of_le_one_right (D.value_nonneg t) (hm.allocation_mem t).2)

/-- For two right-continuous feasible allocations with identical fees in the
interior, their difference is constant there. -/
private theorem allocation_difference_constant {D : Demand} {m n : Schedule} (hm : Feasible D m) (hn : Feasible D n)
    (hcm : ∀ q ∈ Ioo (0:ℝ) 1, ContinuousWithinAt m.allocation (Ici q) q)
    (hcn : ∀ q ∈ Ioo (0:ℝ) 1, ContinuousWithinAt n.allocation (Ici q) q)
    (hp : EqOn n.payment m.payment (Ioo 0 1)) {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    n.allocation a-m.allocation a=n.allocation b-m.allocation b := by
  let f q := (n.truthfulUtility D q-m.truthfulUtility D q)/D.value q
  have hv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : D.value x ≠ 0 :=
    (D.value_pos_of_lt_one (q := ⟨x,hx.1.le,hx.2.le⟩) hx.2).ne'
  have hf {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : f x=n.allocation x-m.allocation x := by
    dsimp only [f,Schedule.truthfulUtility]
    rw [hp hx,div_eq_iff (hv hx)]
    ring
  have hd {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivWithinAt f 0 (Ioi q) q := by
    have hu := ((hn.hasDerivWithinAt_truthfulUtility hq (hcn _ hq)).sub
      (hm.hasDerivWithinAt_truthfulUtility hq (hcm _ hq))).div
      (D.differentiableAt_value hq).hasDerivAt.hasDerivWithinAt (hv hq)
    have eq : ((deriv D.value q*n.allocation q-deriv D.value q*m.allocation q)*D.value q-
        (n.truthfulUtility D q-m.truthfulUtility D q)*deriv D.value q)/(D.value q)^2 = 0 := by
      dsimp only [Schedule.truthfulUtility]
      rw [hp hq]
      ring
    exact eq ▸ hu.mono Ioi_subset_Ici_self
  have ordered {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv' : v ∈ Ioo (0:ℝ) 1) (huv : u ≤ v) : f u=f v := by
    have hdom : Icc u v ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨hu.1.trans_le h.1,h.2.trans_lt hv'.2⟩
    have hc : ContinuousOn f (Icc u v) :=
      ((hn.continuousOn_truthfulUtility.sub hm.continuousOn_truthfulUtility).mono (hdom.trans Ioo_subset_Icc_self)).div
        (D.continuousOn.mono (hdom.trans Ioo_subset_Icc_self)) (fun _ h => hv (hdom h))
    have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f' := fun _ => 0) huv hc
      (fun _ h => hd (hdom (Ioo_subset_Icc_self h))) intervalIntegrable_const
    simpa using (sub_eq_zero.mp (by simpa using he.symm) : f v=f u).symm
  rw [← hf ha,← hf hb]
  rcases le_total a b with h | h
  · exact ordered ha hb h
  · exact (ordered hb ha h).symm

theorem Demand.modelACandidate_unique (D : Demand) {lam b : ℝ} (hl : 0 < lam) (hb : b ∈ D.scalarRoots lam)
    {n : Schedule} (hn : OptimalAt {m | Feasible D m} (fun m => m.moments .unconditional) lam n) :
    n.AgreesAE (D.modelACandidate b) := by
  let hfeas : Feasible D n := hn.1
  let j := mixture D hfeas.cutoffLaw
  let m := D.modelACandidate b
  have hj : Feasible D j := mixture_feasible _ _
  have hm : Feasible D m := D.modelACandidate_feasible hb.1
  have he := hfeas.cutoffLaw_represents
  have hjo : OptimalAt {m | Feasible D m} (fun m => m.moments .unconditional) lam j :=
    ⟨hj,fun y hy => (hn.2 y hy).trans_eq (congrArg (Moments.payoff · lam) (he.moments .unconditional))⟩
  let δ := (j.moments .unconditional).mean-(m.moments .unconditional).mean
  have hd : (fun q => j.payment q-m.payment q) =ᵐ[quantileMeasure] (fun _ => δ) :=
    D.modelACandidate_feeDifference_constant hl hb hjo
  obtain ⟨hx,hp⟩ := D.modelACandidate_lipschitz hb.1
  have hpm {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : ContinuousAt m.payment q := hp.choose_spec.continuousOn.continuousAt (Icc_mem_nhds hq.1 hq.2)
  have hxm {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : ContinuousAt m.allocation q := hx.choose_spec.continuousOn.continuousAt (Icc_mem_nhds hq.1 hq.2)
  have hpd {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : j.payment q-m.payment q=δ :=
    eq_of_ae_eq_rightContinuous hd ⟨hq.1.le,hq.2⟩
      ((mixture_payment_rightContinuous _ _ _).sub (hpm hq).continuousWithinAt) continuousWithinAt_const
  have hlim : Tendsto (fun q => j.payment q-m.payment q) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa only [sub_zero] using (payment_at_one hj).sub (payment_at_one hm)
  have hlim' : Tendsto (fun q => j.payment q-m.payment q) (𝓝[<] (1:ℝ)) (𝓝 δ) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with q hq using (hpd hq).symm
  have hzero := tendsto_nhds_unique hlim' hlim
  have hpay : EqOn j.payment m.payment (Ioo 0 1) := fun _ h => sub_eq_zero.mp ((hpd h).trans hzero)
  have hc {a c : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hc : c ∈ Ioo (0:ℝ) 1) :
      j.allocation a-m.allocation a=j.allocation c-m.allocation c :=
    allocation_difference_constant hm hj (fun _ h => (hxm h).continuousWithinAt)
      (fun _ _ => mixture_allocation_rightContinuous _ _ _) hpay ha hc
  have ha := D.monopolyQuantile_mem_Ioo
  have hbi : b ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans hb.1.1,hb.1.2⟩
  have halloc {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : j.allocation q=m.allocation q := by
    have h₁ := hc hq ha
    have h₂ := hc hq hbi
    have hfull : m.allocation D.monopolyQuantile=1 := (D.modelACandidate_full hb.1 (right_mem_Icc.mpr ha.1.le)).1
    have hnull : m.allocation b=0 := (D.modelACandidate_excluded (b := b) le_rfl).1
    rw [hfull] at h₁
    rw [hnull] at h₂
    linarith only [h₁,h₂,(hj.allocation_mem D.monopolyQuantile).2,(hj.allocation_mem ⟨b,hbi.1.le,hbi.2.le⟩).1]
  exact ⟨he.allocation.trans (ae_quantile_interior.mono fun _ h => halloc h),
    he.payment.trans (ae_quantile_interior.mono fun _ h => hpay h)⟩

end MV
