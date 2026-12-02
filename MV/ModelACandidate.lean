import MV.ScalarRootSet
import MV.TruthfulEnvelope

/-! # The Model A contract associated with a scalar root

Truncating the quantile at the exclusion boundary gives a formula valid at
one. The incentive inequalities follow from the contact identity under dh.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV
namespace Demand
variable (D : Demand)

def modelACandidate (b : ℝ) : Schedule where
  allocation q := (D.slopePrimitive b-D.slopePrimitive (min q b))/D.slopePrimitive b
  payment q := (D.envelopeSlope b-D.envelopeSlope (min q b))/D.slopePrimitive b

/-- The successive payment and allocation increments satisfy both IC bounds. -/
theorem slopePrimitive_value_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    D.value b*(D.slopePrimitive b-D.slopePrimitive a) ≤ D.envelopeSlope b-D.envelopeSlope a ∧
    D.envelopeSlope b-D.envelopeSlope a ≤ D.value a*(D.slopePrimitive b-D.slopePrimitive a) := by
  let g (q : ℝ) := D.reciprocalEnvelope q*deriv D.envelopeSlope q
  have hi := D.primitive_integrable (hab.trans_lt hb) hb
  have hc := D.envelopeSlope_absolutelyContinuous (hab.trans_lt hb) hb
  have he : D.slopePrimitive b-D.slopePrimitive a = ∫ q in a..b, g q := by
    unfold slopePrimitive
    linarith only [intervalIntegral.integral_add_adjacent_intervals (D.primitive_integrable zero_lt_one (hab.trans_lt hb)) hi]
  have point {q : ℝ} (hq : q ∈ Ioo a b) :
      D.value b*g q ≤ deriv D.envelopeSlope q ∧ deriv D.envelopeSlope q ≤ D.value a*g q := by
    have hqi : q ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt hq.1,hq.2.trans hb⟩
    have hv := D.value_pos_of_lt_one (q := ⟨q,hqi.1.le,hqi.2.le⟩) hqi.2
    rcases (D.reciprocalEnvelope_isMinorant.2 q ⟨hqi.1.le,hqi.2⟩).lt_or_eq with hg | hg
    · have hz := (D.envelopeSlope_locally_constant hqi hg).deriv_eq.trans (deriv_const q _)
      simp [g,hz]
    · have hC : D.reciprocalEnvelope q = (D.value q)⁻¹ := by simpa [reciprocalObstacle,hqi.1.ne'] using hg
      have hr : 0 ≤ g q := by dsimp [g]; rw [hC]; exact mul_nonneg (inv_nonneg.mpr hv.le) (D.slope_deriv_nonneg hqi.2)
      have hqg : D.value q*g q=deriv D.envelopeSlope q := by dsimp [g]; rw [hC,← mul_assoc,mul_inv_cancel₀ hv.ne',one_mul]
      rw [← hqg]
      exact ⟨mul_le_mul_of_nonneg_right (D.strictAntiOn.antitoneOn (Ioo_subset_Icc_self hqi) ⟨ha.trans hab,hb.le⟩ hq.2.le) hr,
        mul_le_mul_of_nonneg_right (D.strictAntiOn.antitoneOn ⟨ha,(hab.trans_lt hb).le⟩ (Ioo_subset_Icc_self hqi) hq.1.le) hr⟩
  rw [he,← hc.integral_deriv_eq_sub,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on_of_le_Ioo hab (hi.const_mul _) hc.intervalIntegrable_deriv (fun _ hx => (point hx).1),
    intervalIntegral.integral_mono_on_of_le_Ioo hab hc.intervalIntegrable_deriv (hi.const_mul _) (fun _ hx => (point hx).2)⟩

theorem modelACandidate_excluded {b q : ℝ} (hbq : b ≤ q) :
    (D.modelACandidate b).allocation q = 0 ∧ (D.modelACandidate b).payment q = 0 := by
  simp [modelACandidate,min_eq_right hbq]

theorem modelACandidate_feasible {b : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) :
    Feasible D (D.modelACandidate b) := by
  let m := D.modelACandidate b
  have bpos := D.monopolyQuantile_mem_Ioo.1.trans hb.1
  have hJ := D.slopePrimitive_pos hb
  have clip (q : Quantile) : min q.val b ∈ Ico (0:ℝ) 1 :=
    ⟨le_min q.property.1 bpos.le,(min_le_right _ _).trans_lt hb.2⟩
  have pair {q r : Quantile} (hqr : q ≤ r) :
      D.value r*(m.allocation q-m.allocation r) ≤ m.payment q-m.payment r ∧
      m.payment q-m.payment r ≤ D.value q*(m.allocation q-m.allocation r) := by
    by_cases hq : b ≤ q.val
    · obtain ⟨eqx,eqp⟩ := D.modelACandidate_excluded hq
      obtain ⟨erx,erp⟩ := D.modelACandidate_excluded (hq.trans hqr)
      simp [m,eqx,eqp,erx,erp]
    have hqb := le_of_not_ge hq
    let t := min r.val b
    have hqt : q.val ≤ t := le_min hqr hqb
    have ht := clip r
    have hd := D.slopePrimitive_value_bounds q.property.1 hqt ht.2
    have hj := sub_nonneg.mpr (D.slopePrimitive_monotone ⟨q.property.1,hqb.trans_lt hb.2⟩ ht hqt)
    have hv := D.strictAntiOn.antitoneOn ⟨ht.1,ht.2.le⟩ r.property (min_le_left r.val b)
    have ex : m.allocation q-m.allocation r = (D.slopePrimitive t-D.slopePrimitive q)/D.slopePrimitive b := by
      dsimp only [m,modelACandidate,t]; rw [min_eq_left hqb]; ring
    have ep : m.payment q-m.payment r = (D.envelopeSlope t-D.envelopeSlope q)/D.slopePrimitive b := by
      dsimp only [m,modelACandidate,t]; rw [min_eq_left hqb]; ring
    rw [ex,ep,← mul_div_assoc,← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hv hj).trans hd.1) hJ.le,
      div_le_div_of_nonneg_right hd.2 hJ.le⟩
  have ic (q r : Quantile) : m.utility D q r ≤ m.utility D q q := by
    rcases le_total q r with h | h
    · unfold Schedule.utility
      linarith only [(pair h).2]
    · unfold Schedule.utility
      linarith only [(pair h).1]
  refine ⟨?_,?_,ic,?_⟩
  · intro q
    have hx := D.slopePrimitive_monotone (clip q) ⟨bpos.le,hb.2⟩ (min_le_right q.val b)
    have hx' := D.slopePrimitive_monotone (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩) (clip q) (clip q).1
    rw [D.slopePrimitive_zero] at hx'
    exact ⟨div_nonneg (sub_nonneg.mpr hx) hJ.le,(div_le_one hJ).mpr (sub_le_self _ hx')⟩
  · intro q
    exact div_nonneg (sub_nonneg.mpr (D.envelopeSlope_monotone_before_one (clip q).2 hb.2 (min_le_right q.val b))) hJ.le
  · intro q
    obtain ⟨ex,ep⟩ := D.modelACandidate_excluded (q := 1) hb.2.le
    simpa only [m,Schedule.utility,show (⊤ : Quantile).val = 1 from rfl,ex,ep,mul_zero,sub_zero] using ic q ⊤

/-- Equation (9), including the original positive-part convention below one. -/
theorem modelACandidate_positive_parts {b q : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) (hq : q ∈ Ico (0:ℝ) 1) :
    (D.modelACandidate b).allocation q = max (1-D.slopePrimitive q/D.slopePrimitive b) 0 ∧
    (D.modelACandidate b).payment q = max (D.envelopeSlope b-D.envelopeSlope q) 0/D.slopePrimitive b := by
  have hj := D.slopePrimitive_pos hb
  have bi : b ∈ Ico (0:ℝ) 1 := ⟨(D.monopolyQuantile_mem_Ioo.1.trans hb.1).le,hb.2⟩
  rcases le_total q b with h | h
  · have hJ := D.slopePrimitive_monotone hq bi h
    have hh := D.envelopeSlope_monotone_before_one hq.2 hb.2 h
    simp only [modelACandidate,min_eq_left h,max_eq_left (sub_nonneg.mpr ((div_le_one hj).mpr hJ)),
      max_eq_left (sub_nonneg.mpr hh),sub_div,div_self hj.ne',and_self]
  · obtain ⟨ex,ep⟩ := D.modelACandidate_excluded h
    rw [ex,ep,max_eq_right (sub_nonpos.mpr ((one_le_div hj).mpr (D.slopePrimitive_monotone bi hq h))),
      max_eq_right (sub_nonpos.mpr (D.envelopeSlope_monotone_before_one hb.2 hq.2 h)),zero_div]
    exact ⟨rfl,rfl⟩

theorem modelACandidate_root_independent {lam a b : ℝ} (ha : a ∈ D.scalarRoots lam) (hb : b ∈ D.scalarRoots lam) :
    EqOn (D.modelACandidate a).allocation (D.modelACandidate b).allocation (Icc 0 1) ∧
    EqOn (D.modelACandidate a).payment (D.modelACandidate b).payment (Icc 0 1) := by
  have ordered {u v : ℝ} (hu : u ∈ D.scalarRoots lam) (hv : v ∈ D.scalarRoots lam) (huv : u ≤ v) :
      D.envelopeSlope v=D.envelopeSlope u ∧ D.slopePrimitive v=D.slopePrimitive u := by
    have he := (D.modelAScalar_compare hu.1 hv.1 huv).2.mp (hv.2.trans hu.2.symm)
    have hi := D.slopePrimitive_increment huv hv.1.2
    simp only [he,sub_self,mul_zero] at hi
    exact ⟨he,sub_eq_zero.mp (le_antisymm hi.2 hi.1)⟩
  have he : D.envelopeSlope a=D.envelopeSlope b ∧ D.slopePrimitive a=D.slopePrimitive b := by
    rcases le_total b a with h | h
    · exact ordered hb ha h
    · exact ⟨(ordered ha hb h).1.symm,(ordered ha hb h).2.symm⟩
  have point {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
      (D.modelACandidate a).allocation q=(D.modelACandidate b).allocation q ∧
      (D.modelACandidate a).payment q=(D.modelACandidate b).payment q := by
    rcases hq.2.lt_or_eq with h | rfl
    · have ea := D.modelACandidate_positive_parts ha.1 ⟨hq.1,h⟩
      have eb := D.modelACandidate_positive_parts hb.1 ⟨hq.1,h⟩
      rw [ea.1,ea.2,eb.1,eb.2,he.1,he.2]
      exact ⟨rfl,rfl⟩
    · have ea := D.modelACandidate_excluded ha.1.2.le
      have eb := D.modelACandidate_excluded hb.1.2.le
      exact ⟨ea.1.trans eb.1.symm,ea.2.trans eb.2.symm⟩
  exact ⟨fun _ h => (point h).1,fun _ h => (point h).2⟩

theorem modelACandidate_full {b q : ℝ} (hb : b ∈ Ioo D.monopolyQuantile.val 1) (hq : q ∈ Icc 0 D.monopolyQuantile.val) :
    (D.modelACandidate b).allocation q = 1 ∧
    (D.modelACandidate b).payment q = (D.envelopeSlope b-D.initialSlope)/D.slopePrimitive b := by
  simp [modelACandidate,min_eq_left (hq.2.trans hb.1.le),D.slopePrimitive_initial hq,D.envelopeSlope_initial hq.2,
    (D.slopePrimitive_pos hb).ne']

theorem modelACandidate_screens {lam q : ℝ} (hl : 0 < lam) (hq : q ∈ Ioo D.monopolyQuantile.val (sInf (D.scalarRoots lam))) :
    (D.modelACandidate (sInf (D.scalarRoots lam))).allocation q ∈ Ioo (0:ℝ) 1 := by
  let b := sInf (D.scalarRoots lam)
  have hb : b ∈ D.scalarRoots lam := (D.scalarRoots_interval hl).1
  have hqi : q ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans hq.1,hq.2.trans hb.1.2⟩
  have hC := (mul_pos D.initialSlope_pos hqi.1).trans_le (D.initialLine_le ⟨hqi.1.le,hqi.2⟩)
  have hJ := (mul_pos hC (sub_pos.mpr (D.slope_lt_at_smallest_root hl hq.2))).trans_le (D.slopePrimitive_increment hq.2.le hb.1.2).1
  change (D.slopePrimitive b-D.slopePrimitive (min q b))/D.slopePrimitive b ∈ Ioo 0 1
  rw [min_eq_left hq.2.le]
  exact ⟨div_pos hJ (D.slopePrimitive_pos hb.1),(div_lt_one (D.slopePrimitive_pos hb.1)).mpr
    (sub_lt_self _ (D.slopePrimitive_pos ⟨hq.1,hqi.2⟩))⟩

end Demand
end MV
