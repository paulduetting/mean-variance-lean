import MV.ModelARiskLimits
import MV.PaymentIdentity

/-! # Buyer surplus and interim fees under Model A -/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV

/-- Expected value received before subtracting payments. -/
def Schedule.grossAllocatedValue (m : Schedule) (D : Demand) : ℝ :=
  ∫ q, D.value q * m.allocation q ∂quantileMeasure

theorem Feasible.truthfulUtility_integral {D : Demand} {m : Schedule} (h : Feasible D m) (q : Quantile) :
    m.truthfulUtility D q = -(∫ t in q.val..1, m.allocation t * deriv D.value t) := by
  rw [Schedule.truthfulUtility,h.payment_identity q]
  ring

namespace Demand
variable (D : Demand)

theorem modelA_trade_monotone : MonotoneOn (fun k => (D.modelAContract k).tradeProbability) (Ioi 0) := by
  intro k hk l hl hkl
  apply integral_mono_ae (D.modelAContract_feasible hk).allocation_integrable (D.modelAContract_feasible hl).allocation_integrable
  exact ae_quantile_interior.mono fun q hq => D.modelA_allocation_monotone ⟨q,hq.1.le,hq.2.le⟩ hk hl hkl

theorem modelA_grossValue_monotone : MonotoneOn (fun k => (D.modelAContract k).grossAllocatedValue D) (Ioi 0) := by
  have hi {k : ℝ} (hk : 0 < k) : Integrable (fun q => D.value q * (D.modelAContract k).allocation q) quantileMeasure := by
    have h := D.modelAContract_feasible hk
    simpa only [mul_comm] using integrable_allocation_mul (D.continuousOn.integrableOn_Icc : Integrable D.value quantileMeasure)
      h.allocation_integrable.aestronglyMeasurable h.allocation_mem
  intro k hk l hl hkl
  apply integral_mono_ae (hi hk) (hi hl)
  filter_upwards [ae_quantile_interior] with x hx
  let q : Quantile := ⟨x,hx.1.le,hx.2.le⟩
  exact mul_le_mul_of_nonneg_left (D.modelA_allocation_monotone q hk hl hkl) (D.value_nonneg q)

theorem modelA_truthfulUtility_monotone (q : Quantile) :
    MonotoneOn (fun k => (D.modelAContract k).truthfulUtility D q) (Ioi 0) := by
  have hi {k : ℝ} (hk : 0 < k) : IntervalIntegrable (fun t => (D.modelAContract k).allocation t * deriv D.value t)
      volume q.val 1 := by
    have h := D.modelAContract_feasible hk
    exact quantile_intervalIntegrable (integrable_allocation_mul D.integrable_deriv
      h.allocation_integrable.aestronglyMeasurable h.allocation_mem) q ⊤ le_top
  intro k hk l hl hkl
  simp only [(D.modelAContract_feasible hk).truthfulUtility_integral q,
    (D.modelAContract_feasible hl).truthfulUtility_integral q,neg_le_neg_iff]
  apply intervalIntegral.integral_mono_on_of_le_Ioo q.property.2 (hi hl) (hi hk)
  intro t ht
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨q.property.1.trans_lt ht.1,ht.2⟩
  exact mul_le_mul_of_nonpos_right (D.modelA_allocation_monotone ⟨t,ht'.1.le,ht'.2.le⟩ hk hl hkl) (D.deriv_neg _ ht').le

theorem modelA_payment_pos_iff {k : ℝ} (hk : 0 < k) (q : Quantile) :
    0 < (D.modelAContract k).payment q ↔ q.val < D.modelAExclusion k := by
  have hb := (D.modelAExclusion_mem hk).1
  refine ⟨fun hp => lt_of_not_ge fun h => hp.ne' (D.modelACandidate_excluded h).2, fun hq => ?_⟩
  have he := (D.modelACandidate_positive_parts hb ⟨q.property.1,hq.trans hb.2⟩).2
  change 0 < (D.modelACandidate (D.modelAExclusion k)).payment q
  rw [he]
  exact div_pos ((sub_pos.mpr (D.slope_lt_at_smallest_root hk hq)).trans_le (le_max_left _ _)) (D.slopePrimitive_pos hb)

/-- For a tail type the fee is zero at small weights, positive after entry, and eventually below any positive peak. -/
theorem modelA_screened_payment_witnesses {q : Quantile} (hq : q.val ∈ Ioo D.monopolyQuantile.val 1) :
    ∃ k l j : ℝ, 0 < k ∧ k < l ∧ l < j ∧ (D.modelAContract k).payment q = 0 ∧
      0 < (D.modelAContract l).payment q ∧ (D.modelAContract j).payment q < (D.modelAContract l).payment q := by
  obtain ⟨w,hw,hr⟩ := D.exists_weight_of_tail hq
  have hlow : 0 < w/2 := by positivity
  have hlw : w/2 < w := by linarith
  have hwh : w < w+1 := lt_add_one _
  have hhigh := hw.trans hwh
  have hb := (D.scalarRoots_ordered hlow hlw (D.modelAExclusion_mem hlow) hr).1
  have he := (D.modelACandidate_excluded hb.le).2
  have hp := (D.modelA_payment_pos_iff hhigh q).2 (D.scalarRoots_ordered hw hwh hr (D.modelAExclusion_mem hhigh)).1
  obtain ⟨j,hj,hfee⟩ := ((eventually_gt_atTop (w+1)).and ((D.modelA_payment_atTop q).eventually (Iio_mem_nhds hp))).exists
  exact ⟨w/2,w+1,j,hlow,hlw.trans hwh,hj,he,hp,hfee⟩

theorem modelA_screened_payment_nonmonotone {q : Quantile} (hq : q.val ∈ Ioo D.monopolyQuantile.val 1) :
    ¬ MonotoneOn (fun k => (D.modelAContract k).payment q) (Ioi 0) ∧
    ¬ AntitoneOn (fun k => (D.modelAContract k).payment q) (Ioi 0) := by
  obtain ⟨k,l,j,hk,hkl,hlj,hzero,hpos,hd⟩ := D.modelA_screened_payment_witnesses hq
  have hl := hk.trans hkl
  exact ⟨fun h => hd.not_ge (h hl (hl.trans hlj) hlj.le),fun h => hpos.not_ge ((h hk hl hkl.le).trans_eq hzero)⟩

end Demand
end MV
