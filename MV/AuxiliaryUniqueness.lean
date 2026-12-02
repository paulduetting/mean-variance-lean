import MV.TruthfulEnvelope
import MV.AuxiliaryPerspective
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniqueness of the auxiliary optimizer

Compare an optimizer with the midpoint of two optimizers. On positive midpoint
utility the ratio of truthful utilities has zero right derivative. The
allocations and payments are therefore proportional, including where one
schedule stops trading. Equal, strictly positive objective values fix the scale.
-/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV

variable {D : Demand} {m j : Schedule}

/-- On any closed interior interval where the denominator is positive, the ratio is constant. -/
private theorem ratio_eq (hm : Feasible D m) (hj : Feasible D j)
    (hx : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt m.allocation (Ici x) x ∧ ContinuousWithinAt j.allocation (Ici x) x)
    (hcross : ∀ x ∈ Ioo (0 : ℝ) 1, m.payment x*j.allocation x = j.payment x*m.allocation x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hpos : 0 < j.truthfulUtility D b) :
    m.truthfulUtility D b / j.truthfulUtility D b = m.truthfulUtility D a / j.truthfulUtility D a := by
  let f (x : ℝ) := m.truthfulUtility D x / j.truthfulUtility D x
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
  have pos (x : ℝ) (hh : x ∈ Icc a b) : 0 < j.truthfulUtility D x :=
    hpos.trans_le (hj.truthfulUtility_antitoneOn (hsub hh) ⟨ha.le.trans hab,hb.le⟩ hh.2)
  have hc : ContinuousOn f (Icc a b) := (hm.continuousOn_truthfulUtility.mono hsub).div
    (hj.continuousOn_truthfulUtility.mono hsub) (fun x hh => (pos x hh).ne')
  have hd (x : ℝ) (hh : x ∈ Ico a b) : HasDerivWithinAt f 0 (Ici x) x := by
    have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hh.1,hh.2.trans hb⟩
    have H := (hm.hasDerivWithinAt_truthfulUtility hi (hx x hi).1).div
      (hj.hasDerivWithinAt_truthfulUtility hi (hx x hi).2) (pos x (Ico_subset_Icc_self hh)).ne'
    convert H using 1
    apply (div_eq_zero_iff.mpr (Or.inl ?_)).symm
    unfold Schedule.truthfulUtility
    linarith only [congrArg (· * deriv D.value x) (hcross x hi)]
  have bound := norm_image_sub_le_of_norm_deriv_right_le_segment (C := 0) hc hd (fun _ _ => by simp) b ⟨hab,le_rfl⟩
  change f b = f a
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using bound))

private theorem proportional_to_midpoint (hm : Feasible D m) (hj : Feasible D j)
    (hx : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt m.allocation (Ici x) x ∧ ContinuousWithinAt j.allocation (Ici x) x)
    (hcross : ∀ x ∈ Ioo (0 : ℝ) 1, m.payment x*j.allocation x = j.payment x*m.allocation x)
    (hdom : ∀ q : Quantile, m.allocation q ≤ 2*j.allocation q) :
    ∃ c : ℝ, ∀ q ∈ Ioo (0 : ℝ) 1, m.allocation q = c*j.allocation q ∧ m.payment q = c*j.payment q := by
  let f (x : ℝ) := m.truthfulUtility D x / j.truthfulUtility D x
  refine ⟨f 0,fun q hq => ?_⟩
  let t : Quantile := ⟨q,Ioo_subset_Icc_self hq⟩
  rcases (hj.allocation_mem t).1.eq_or_lt with hz | hpos
  · have hzero := le_antisymm ((hdom t).trans_eq (by rw [← hz]; ring)) (hm.allocation_mem t).1
    change m.allocation t = f 0*j.allocation t ∧ m.payment t = f 0*j.payment t
    simp [hzero, hz.symm, hm.payment_zero_of_no_allocation t hzero, hj.payment_zero_of_no_allocation t hz.symm]
  have hu := hj.truthfulUtility_pos_of_rightContinuous ⟨hq.1.le,hq.2⟩ (hx q hq).2 hpos
  have hs : Icc (0 : ℝ) q ⊆ Icc 0 1 := Icc_subset_Icc_right hq.2.le
  have hc : ContinuousOn f (Icc 0 q) := (hm.continuousOn_truthfulUtility.mono hs).div
    (hj.continuousOn_truthfulUtility.mono hs) (fun x hh => (hu.trans_le (hj.truthfulUtility_antitoneOn (hs hh) t.property hh.2)).ne')
  have he : f 0 = f q := by
    have hcl : (0 : ℝ) ∈ closure (Ioo 0 q) := by rw [closure_Ioo hq.1.ne]; exact ⟨le_rfl,hq.1.le⟩
    have hmap : MapsTo f (Ioo 0 q) {f q} := fun x hh => (ratio_eq hm hj hx hcross hh.1 hh.2.le hq.2 hu).symm
    simpa using ((hc 0 ⟨le_rfl,hq.1.le⟩).mono Ioo_subset_Icc_self).mem_closure hcl hmap
  have hscale : m.truthfulUtility D q = f 0*j.truthfulUtility D q := by
    rw [he]; exact (div_mul_cancel₀ _ hu.ne').symm
  have hmul : m.allocation q * j.truthfulUtility D q = m.truthfulUtility D q * j.allocation q := by
    unfold Schedule.truthfulUtility
    linarith only [hcross q hq]
  have ha : m.allocation q = f 0*j.allocation q := by
    apply mul_right_cancel₀ hu.ne'
    rw [hmul,hscale]; ring
  refine ⟨ha,?_⟩
  unfold Schedule.truthfulUtility at hscale
  rw [ha] at hscale
  linarith only [hscale]

theorem auxiliary_eq_of_proportional_ae (m j : Schedule) (s c : ℝ)
    (h : ∀ᵐ q ∂quantileMeasure, m.allocation q = c*j.allocation q ∧ m.payment q = c*j.payment q) :
    (m.moments .onAllocation).auxiliary s = c*(j.moments .onAllocation).auxiliary s := by
  have hm : (m.moments .onAllocation).mean = c*(j.moments .onAllocation).mean := by
    change (∫ q, m.payment q ∂quantileMeasure) = c*∫ q, j.payment q ∂quantileMeasure
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun _ hh => hh.2)
  have hs : (m.moments .onAllocation).second = c*(j.moments .onAllocation).second := by
    change (∫ q, PayRule.onAllocation.secondAt m q ∂quantileMeasure) = c*∫ q, PayRule.onAllocation.secondAt j q ∂quantileMeasure
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h] with q hh
    simp only [PayRule.secondAt,hh.1,hh.2]
    by_cases hc : c = 0
    · simp [hc]
    by_cases hx : j.allocation q = 0
    · simp [hx]
    field_simp
  unfold Moments.auxiliary
  rw [hm,hs]; ring

/-- A positive auxiliary benchmark has at most one optimal probability law over cutoffs. -/
theorem auxiliary_cutoffLaw_unique {s : ℝ} (hs : 0 < s) {ν ρ : CutoffLaw}
    (hm : IsAuxiliaryOptimal D s (mixture D ν)) (hn : IsAuxiliaryOptimal D s (mixture D ρ)) : ν = ρ := by
  let m := mixture D ν
  let n := mixture D ρ
  let j := m.mix n (1/2)
  obtain ⟨hj,hae⟩ := auxiliary_midpoint_equality hm hn
  have hxm (q : ℝ) := mixture_allocation_rightContinuous D ν q
  have hpm (q : ℝ) := mixture_payment_rightContinuous D ν q
  have hxj (q : ℝ) : ContinuousWithinAt j.allocation (Ici q) q :=
    (continuousWithinAt_const.mul (hxm q)).add (continuousWithinAt_const.mul (mixture_allocation_rightContinuous D ρ q))
  have hpj (q : ℝ) : ContinuousWithinAt j.payment (Ici q) q :=
    (continuousWithinAt_const.mul (hpm q)).add (continuousWithinAt_const.mul (mixture_payment_rightContinuous D ρ q))
  obtain ⟨c,hc⟩ := proportional_to_midpoint hm.1 hj.1 (fun q _ => ⟨hxm q,hxj q⟩) (fun q hq =>
    eq_of_ae_eq_rightContinuous hae ⟨hq.1.le,hq.2⟩ ((hpm q).mul (hxj q)) ((hpj q).mul (hxm q))) (by
      intro q; change m.allocation q ≤ 2*((1-1/2)*m.allocation q+(1/2)*n.allocation q)
      linarith only [(hn.1.allocation_mem q).1])
  have hscale := auxiliary_eq_of_proportional_ae m j s c (ae_quantile_interior.mono hc)
  change (m.moments .onAllocation).auxiliary s = c*(j.moments .onAllocation).auxiliary s at hscale
  rw [← hm.value_eq, ← hj.value_eq] at hscale
  have hc1 : c = 1 := mul_right_cancel₀ (auxiliaryValue_pos D hs).ne' (by simpa using hscale.symm : c*auxiliaryValue D s = 1*auxiliaryValue D s)
  apply cutoffLaw_eq_of_allocation_ae D
  filter_upwards [ae_quantile_interior] with q hq
  have h := (hc q hq).1
  change m.allocation q = c*((1-1/2)*m.allocation q+(1/2)*n.allocation q) at h
  rw [hc1] at h
  change m.allocation q = n.allocation q
  linarith only [h]

theorem IsAuxiliaryOptimal.canonical {s : ℝ} {m : Schedule} (h : IsAuxiliaryOptimal D s m) :
    IsAuxiliaryOptimal D s (mixture D h.1.cutoffLaw) :=
  ⟨mixture_feasible _ _, fun n hn => (h.2 n hn).trans_eq (congrArg (fun z : Moments => z.auxiliary s) (h.1.cutoffLaw_represents.moments _))⟩

/-- The general canonical uniqueness clause of Theorem 2, expressed as unique existence. -/
theorem auxiliary_optimizer_existsUnique (D : Demand) {s : ℝ} (hs : 0 < s) :
    ∃! ν : CutoffLaw, IsAuxiliaryOptimal D s (mixture D ν) := by
  obtain ⟨m,hm⟩ := auxiliary_optimizer_exists D s
  exact ⟨hm.1.cutoffLaw, hm.canonical, fun _ h => auxiliary_cutoffLaw_unique hs h hm.canonical⟩

/-- All maximizing schedules agree almost everywhere, including allocation and interim payments. -/
theorem auxiliary_optimizers_agreeAE {s : ℝ} (hs : 0 < s) {m n : Schedule}
    (hm : IsAuxiliaryOptimal D s m) (hn : IsAuxiliaryOptimal D s n) : m.AgreesAE n := by
  have he := auxiliary_cutoffLaw_unique hs hm.canonical hn.canonical
  have h := hm.1.cutoffLaw_represents
  rw [he] at h
  exact ⟨h.allocation.trans hn.1.cutoffLaw_represents.allocation.symm,
    h.payment.trans hn.1.cutoffLaw_represents.payment.symm⟩

end MV
