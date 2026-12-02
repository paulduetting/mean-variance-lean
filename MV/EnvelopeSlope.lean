import MV.EnvelopeContacts
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The slope of the greatest convex minorant

The derivative has the intermediate-value property and is monotone. When
two slopes differ, each is attained at a contact in the closed interval.
This controls the Lipschitz constant even across accumulating affine gaps.
-/

noncomputable section
open Set Filter Topology
open scoped NNReal

namespace MV
namespace Demand
variable (D : Demand)

private theorem slope_intermediate {a b m : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hab : a ≤ b) (hl : D.envelopeSlope a < m) (hr : m < D.envelopeSlope b) :
    ∃ t ∈ Ioo a b, D.envelopeSlope t = m :=
  exists_hasDerivWithinAt_eq_of_gt_of_lt hab (fun _ hx =>
    (D.envelopeSlope_hasDeriv ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩).hasDerivWithinAt) hl hr

theorem envelopeSlope_continuousAt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ContinuousAt D.envelopeSlope x := by
  apply tendsto_order.mpr
  constructor
  · intro m hm
    obtain ⟨a,ha,hax⟩ := exists_between hx.1
    have haI : a ∈ Ioo (0:ℝ) 1 := ⟨ha,hax.trans hx.2⟩
    have ht : ∃ t ∈ Ioo (0:ℝ) 1, t < x ∧ m < D.envelopeSlope t := by
      by_cases h : m < D.envelopeSlope a
      · exact ⟨a,haI,hax,h⟩
      obtain ⟨s,hms,hs⟩ := exists_between hm
      obtain ⟨t,ht,he⟩ := D.slope_intermediate haI hx hax.le ((le_of_not_gt h).trans_lt hms) hs
      exact ⟨t,⟨ha.trans ht.1,ht.2.trans hx.2⟩,ht.2,he ▸ hms⟩
    obtain ⟨t,ht,htx,hmt⟩ := ht
    filter_upwards [Ioo_mem_nhds htx hx.2] with y hy
    exact hmt.trans_le (D.envelopeSlope_monotone ht ⟨ht.1.trans hy.1,hy.2⟩ hy.1.le)
  · intro m hm
    obtain ⟨b,hxb,hb⟩ := exists_between hx.2
    have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans hxb,hb⟩
    have ht : ∃ t ∈ Ioo (0:ℝ) 1, x < t ∧ D.envelopeSlope t < m := by
      by_cases h : D.envelopeSlope b < m
      · exact ⟨b,hbI,hxb,h⟩
      obtain ⟨s,hs,hsm⟩ := exists_between hm
      obtain ⟨t,ht,he⟩ := D.slope_intermediate hx hbI hxb.le hs (hsm.trans_le (le_of_not_gt h))
      exact ⟨t,⟨hx.1.trans ht.1,ht.2.trans hb⟩,ht.1,he ▸ hsm⟩
    obtain ⟨t,ht,hxt,htm⟩ := ht
    filter_upwards [Ioo_mem_nhds hx.1 hxt] with y hy
    exact (D.envelopeSlope_monotone ⟨hy.1,hy.2.trans ht.2⟩ ht hy.2.le).trans_lt htm

/-- The extreme points of the two endpoint level sets are contacts. -/
theorem envelopeSlope_bracketing_contacts {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hxy : x ≤ y) (hchange : D.envelopeSlope x < D.envelopeSlope y) :
    ∃ a ∈ Icc x y, ∃ b ∈ Icc x y, a ≤ b ∧
      D.reciprocalEnvelope a = D.reciprocalObstacle a ∧ D.reciprocalEnvelope b = D.reciprocalObstacle b ∧
      D.envelopeSlope a = D.envelopeSlope x ∧ D.envelopeSlope b = D.envelopeSlope y := by
  let level (t : ℝ) := {z ∈ Icc x y | D.envelopeSlope z = D.envelopeSlope t}
  have subI : Icc x y ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨hx.1.trans_le h.1,h.2.trans_lt hy.2⟩
  have hc (t : ℝ) : IsCompact (level t) := isCompact_Icc.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed (f := D.envelopeSlope)
      (fun _ hz => (D.envelopeSlope_continuousAt (subI hz)).continuousWithinAt) isClosed_Icc (isClosed_singleton (x := D.envelopeSlope t))) (fun _ h => h.1)
  obtain ⟨ha,hmax⟩ := (hc x).isGreatest_sSup (show (level x).Nonempty from ⟨x,left_mem_Icc.mpr hxy,rfl⟩)
  obtain ⟨hb,hmin⟩ := (hc y).isLeast_sInf (show (level y).Nonempty from ⟨y,right_mem_Icc.mpr hxy,rfl⟩)
  let a := sSup (level x)
  let b := sInf (level y)
  have ha' : a ∈ level x := ha
  have hb' : b ∈ level y := hb
  have hab : a ≤ b := by
    by_contra! hn
    exact hchange.not_ge (hb'.2 ▸ ha'.2 ▸ D.envelopeSlope_monotone (subI hb'.1) (subI ha'.1) hn.le)
  refine ⟨a,ha'.1,b,hb'.1,hab,?_,?_,ha'.2,hb'.2⟩
  · apply (D.reciprocalEnvelope_isMinorant.2 _ ⟨(subI ha'.1).1.le,(subI ha'.1).2⟩).eq_of_not_lt
    intro hg
    have hay : a < y := lt_of_le_of_ne ha'.1.2 (fun he => hchange.ne (ha'.2.symm.trans (congrArg D.envelopeSlope he)))
    obtain ⟨l,u,hi,hn⟩ := mem_nhds_iff_exists_Ioo_subset.mp (D.envelopeSlope_locally_constant (subI ha'.1) hg)
    obtain ⟨z,haz,hz⟩ := exists_between (lt_min hi.2 hay)
    exact haz.not_ge (hmax (show z ∈ level x from ⟨⟨ha'.1.1.trans haz.le,(hz.trans_le (min_le_right _ _)).le⟩,
      (hn ⟨hi.1.trans haz,hz.trans_le (min_le_left _ _)⟩).trans ha'.2⟩))
  · apply (D.reciprocalEnvelope_isMinorant.2 _ ⟨(subI hb'.1).1.le,(subI hb'.1).2⟩).eq_of_not_lt
    intro hg
    have hxb : x < b := lt_of_le_of_ne hb'.1.1 (fun he => hchange.ne ((congrArg D.envelopeSlope he).trans hb'.2))
    obtain ⟨l,u,hi,hn⟩ := mem_nhds_iff_exists_Ioo_subset.mp (D.envelopeSlope_locally_constant (subI hb'.1) hg)
    obtain ⟨z,hz,hzb⟩ := exists_between (max_lt hi.1 hxb)
    exact hzb.not_ge (hmin (show z ∈ level y from ⟨⟨((le_max_right _ _).trans_lt hz).le,hzb.le.trans hb'.1.2⟩,
      (hn ⟨(le_max_left _ _).trans_lt hz,hzb.trans hi.2⟩).trans hb'.2⟩))

theorem envelopeSlope_locallyLipschitz : LocallyLipschitzOn (Ioo 0 1) D.envelopeSlope := by
  intro x hx
  have hd : ContDiffOn ℝ 1 (deriv D.reciprocalObstacle) (Ioo 0 1) :=
    D.reciprocalObstacle_smooth.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨K,N,hN,hK⟩ := (hd.contDiffAt (isOpen_Ioo.mem_nhds hx)).exists_lipschitzOnWith
  obtain ⟨l,u,hi,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (isOpen_Ioo.mem_nhds hx) hN)
  refine ⟨K,Ioo l u,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hi.1 hi.2),?_⟩
  have ordered {r s : ℝ} (hr : r ∈ Ioo l u) (hs : s ∈ Ioo l u) (hrs : r ≤ s) :
      dist (D.envelopeSlope r) (D.envelopeSlope s) ≤ K*dist r s := by
    have hmono := D.envelopeSlope_monotone (hsub hr).1 (hsub hs).1 hrs
    rcases hmono.eq_or_lt with he | he
    · rw [he,dist_self]; positivity
    obtain ⟨a,ha,b,hb,hab,hca,hcb,hea,heb⟩ := D.envelopeSlope_bracketing_contacts (hsub hr).1 (hsub hs).1 hrs he
    have inside {z : ℝ} (hz : z ∈ Icc r s) : z ∈ Ioo l u := ⟨hr.1.trans_le hz.1,hz.2.trans_lt hs.2⟩
    have hbnd := hK.dist_le_mul a (hsub (inside ha)).2 b (hsub (inside hb)).2
    rw [← hea,← heb,envelopeSlope,envelopeSlope,(D.reciprocalEnvelope_deriv_contact (hsub (inside ha)).1 hca).deriv,
      (D.reciprocalEnvelope_deriv_contact (hsub (inside hb)).1 hcb).deriv]
    apply hbnd.trans (mul_le_mul_of_nonneg_left _ K.property)
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab),abs_of_nonpos (sub_nonpos.mpr hrs)]
    linarith only [ha.1,hb.2]
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rcases le_total a b with h | h
  · exact ordered ha hb h
  · simpa only [dist_comm (D.envelopeSlope b),dist_comm b] using ordered hb ha h

theorem envelopeSlope_initial {x : ℝ} (hx : x ≤ D.monopolyQuantile.val) :
    D.envelopeSlope x = D.initialSlope := by
  have left {y : ℝ} (hy : y < D.monopolyQuantile.val) : D.envelopeSlope y = D.initialSlope := by
    have he : D.reciprocalEnvelope =ᶠ[𝓝 y] (fun r => D.initialSlope*r) :=
      by filter_upwards [Iio_mem_nhds hy] with z hz using D.reciprocalEnvelope_initial (le_of_lt hz)
    exact he.deriv_eq.trans (by simpa using ((hasDerivAt_id y).const_mul D.initialSlope).deriv)
  rcases hx.lt_or_eq with h | rfl
  · exact left h
  · apply tendsto_nhds_unique ((D.envelopeSlope_continuousAt D.monopolyQuantile_mem_Ioo).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio D.monopolyQuantile.val)))
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (left hy).symm

theorem envelope_le_quantile_mul_slope {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    D.reciprocalEnvelope x ≤ x*D.envelopeSlope x := by
  have hb := D.reciprocalEnvelope_isMinorant.1.slope_le_of_hasDerivAt ⟨le_rfl,zero_lt_one⟩
    ⟨hx.1.le,hx.2⟩ hx.1 (D.envelopeSlope_hasDeriv hx)
  rw [slope_def_field,D.reciprocalEnvelope_zero,sub_zero,sub_zero] at hb
  simpa only [mul_comm] using (div_le_iff₀ hx.1).mp hb

theorem envelopeSlope_at_one : Tendsto D.envelopeSlope (𝓝[<] (1:ℝ)) atTop := by
  apply tendsto_atTop_mono' _ _ D.reciprocalEnvelope_at_one
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hx
  have hCx := D.initialLine_le ⟨hx.1.le,hx.2⟩
  have hb := D.envelope_le_quantile_mul_slope hx
  have hp : 0 ≤ D.envelopeSlope x := nonneg_of_mul_nonneg_right ((mul_nonneg D.initialSlope_pos.le hx.1.le).trans (hCx.trans hb)) hx.1
  exact hb.trans (mul_le_of_le_one_left hp hx.2.le)

theorem envelopeSlope_strict_after_monopoly {x : ℝ} (hx : x ∈ Ioo D.monopolyQuantile.val 1) :
    D.initialSlope < D.envelopeSlope x := by
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans hx.1,hx.2⟩
  have hle := D.envelopeSlope_monotone D.monopolyQuantile_mem_Ioo hi hx.1.le
  rw [D.envelopeSlope_initial le_rfl] at hle
  refine lt_of_le_of_ne hle ?_
  intro he
  obtain ⟨y,hxy,hy⟩ := ((show ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ Ioo x 1 from Ioo_mem_nhdsLT hx.2).and
    (D.envelopeSlope_at_one.eventually (eventually_gt_atTop (D.envelopeSlope x)))).exists
  obtain ⟨a,ha,_,_,_,hc,_,hs,_⟩ := D.envelopeSlope_bracketing_contacts hi ⟨hi.1.trans hxy.1,hxy.2⟩ hxy.1.le hy
  have haI : a ∈ Ioo (0:ℝ) 1 := ⟨hi.1.trans_le ha.1,ha.2.trans_lt hxy.2⟩
  have hb := D.envelope_le_quantile_mul_slope haI
  rw [hc,hs,← he,reciprocalObstacle,if_neg haI.1.ne'] at hb
  let t : Quantile := ⟨a,haI.1.le,haI.2.le⟩
  have hv := D.value_pos_of_lt_one (q := t) haI.2
  have hr : D.revenue D.monopolyQuantile ≤ D.revenue a := by
    rw [initialSlope,← one_div (D.value a),← div_eq_mul_inv,div_le_div_iff₀ hv D.monopolyRevenue_pos] at hb
    simpa [revenue] using hb
  exact (hx.1.trans_le ha.1).not_ge (D.monopolyQuantile_spec.2 t fun u => (D.monopolyQuantile_spec.1 u).trans hr)

end Demand
end MV
