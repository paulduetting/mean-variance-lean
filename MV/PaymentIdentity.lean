import MV.TruthfulEnvelope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The payment identity in Section 2

The monotone inverse demand has integrable derivative up to both endpoints.
The right-sided fundamental theorem applied to the canonical schedule
recovers the envelope at every type. The converse uses the two integrated
bounds from allocation monotonicity.
-/

noncomputable section
open MeasureTheory Set

namespace MV

theorem Demand.integrable_deriv (D : Demand) : Integrable (deriv D.value) quantileMeasure := by
  have h := intervalIntegral.integrableOn_deriv_of_nonneg D.continuousOn.neg
    (fun x hx => (D.differentiableAt_value hx).hasDerivAt.neg) (fun x hx => neg_nonneg.mpr (D.deriv_neg x hx).le)
  change IntegrableOn (deriv D.value) (Icc 0 1)
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  have he : -(fun x => -deriv D.value x) = deriv D.value := funext fun x => neg_neg _
  exact he ▸ h.neg

theorem quantile_intervalIntegrable {g : ℝ → ℝ} (hg : Integrable g quantileMeasure)
    (a b : Quantile) (hab : a ≤ b) : IntervalIntegrable g volume a.1 b.1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr
    ((show IntegrableOn g (Icc 0 1) volume from hg).mono_set (Icc_subset_Icc a.property.1 b.property.2))

theorem Demand.integral_deriv (D : Demand) (a b : Quantile) (hab : a ≤ b) :
    ∫ z in a.1..b.1, deriv D.value z = D.value b - D.value a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (D.continuousOn.mono (Icc_subset_Icc a.property.1 b.property.2))
    (fun _ hx => (D.differentiableAt_value ⟨a.property.1.trans_lt hx.1,hx.2.trans_le b.property.2⟩).hasDerivAt)
    (quantile_intervalIntegrable D.integrable_deriv a b hab)

theorem integrable_allocation_mul {x g : ℝ → ℝ} (hg : Integrable g quantileMeasure)
    (hx : AEStronglyMeasurable x quantileMeasure) (hb : ∀ q : Quantile, x q ∈ Icc (0 : ℝ) 1) :
    Integrable (fun q => x q*g q) quantileMeasure :=
  hg.bdd_mul hx ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono
    fun q hq => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hb ⟨q,hq⟩).1] using (hb ⟨q,hq⟩).2)

theorem Feasible.payment_identity {D : Demand} {m : Schedule} (h : Feasible D m) (q : Quantile) :
    m.payment q = D.value q*m.allocation q + ∫ z in q.1..1, m.allocation z*deriv D.value z := by
  let n := mixture D h.cutoffLaw
  have hn := mixture_feasible D h.cutoffLaw
  have hi := integrable_allocation_mul D.integrable_deriv hn.allocation_integrable.aestronglyMeasurable hn.allocation_mem
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := n.truthfulUtility D)
    (f' := fun z => n.allocation z*deriv D.value z) q.property.2
    (hn.continuousOn_truthfulUtility.mono (Icc_subset_Icc_left q.property.1)) (fun z hz => by
      simpa only [mul_comm (n.allocation z)] using
        (hn.hasDerivWithinAt_truthfulUtility ⟨q.property.1.trans_lt hz.1,hz.2⟩ (mixture_allocation_rightContinuous D h.cutoffLaw z)).mono Ioi_subset_Ici_self)
    (quantile_intervalIntegrable hi q ⊤ le_top)
  have he : (∫ z in q.1..1, m.allocation z*deriv D.value z) = ∫ z in q.1..1, n.allocation z*deriv D.value z := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le q.property.2]
    exact ae_restrict_of_ae_restrict_of_subset (show Ioc q.1 1 ⊆ Icc 0 1 from fun _ hz => ⟨q.property.1.trans hz.1.le,hz.2⟩)
      (h.cutoffLaw_represents.allocation.mul (Filter.EventuallyEq.rfl (f := deriv D.value)))
  have htop : n.truthfulUtility D 1 = 0 := hn.utility_zero_of_value_zero ⊤ D.bottom
  have hut : m.truthfulUtility D q = n.truthfulUtility D q := h.cutoffLaw_utility q
  rw [he,hint,htop,← hut]
  unfold Schedule.truthfulUtility; ring

/-- The two incentive bounds from a monotone allocation and its payment identity. -/
private theorem utility_bounds_of_payment_identity {D : Demand} {m : Schedule}
    (hx : AntitoneOn m.allocation (Icc 0 1)) (hb : ∀ q : Quantile, m.allocation q ∈ Icc (0 : ℝ) 1)
    (hp : ∀ q : Quantile, m.payment q = D.value q*m.allocation q + ∫ z in q.1..1, m.allocation z*deriv D.value z)
    (a b : Quantile) (hab : a ≤ b) :
    (D.value a-D.value b)*m.allocation b ≤ m.truthfulUtility D a-m.truthfulUtility D b ∧
    m.truthfulUtility D a-m.truthfulUtility D b ≤ (D.value a-D.value b)*m.allocation a := by
  let g (q : ℝ) := m.allocation q*deriv D.value q
  have hg := integrable_allocation_mul D.integrable_deriv
    (aemeasurable_restrict_of_antitoneOn measurableSet_Icc hx).aestronglyMeasurable hb
  have hut (q : Quantile) : m.truthfulUtility D q = -(∫ z in q.1..1, g z) := by
    unfold Schedule.truthfulUtility
    rw [hp q]; ring
  rw [hut,hut]
  have hsum := intervalIntegral.integral_add_adjacent_intervals (quantile_intervalIntegrable hg a b hab)
    (quantile_intervalIntegrable hg b ⊤ le_top)
  change (∫ z in a.1..b.1, g z) + (∫ z in b.1..1, g z) = ∫ z in a.1..1, g z at hsum
  have hi := quantile_intervalIntegrable D.integrable_deriv a b hab
  have compare₁ : (∫ z in a.1..b.1, m.allocation a * deriv D.value z) ≤ ∫ z in a.1..b.1, g z := by
    apply intervalIntegral.integral_mono_ae_restrict hab (hi.const_mul _) (quantile_intervalIntegrable hg a b hab)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (0 : ℝ)), ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with z hz hz0 hz1
    have hzi : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (a.property.1.trans hz.1) hz0.symm,lt_of_le_of_ne (hz.2.trans b.property.2) hz1⟩
    exact mul_le_mul_of_nonpos_right (hx a.property (Ioo_subset_Icc_self hzi) hz.1) (D.deriv_neg _ hzi).le
  have compare₂ : (∫ z in a.1..b.1, g z) ≤ ∫ z in a.1..b.1, m.allocation b * deriv D.value z := by
    apply intervalIntegral.integral_mono_ae_restrict hab (quantile_intervalIntegrable hg a b hab) (hi.const_mul _)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (0 : ℝ)), ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with z hz hz0 hz1
    have hzi : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (a.property.1.trans hz.1) hz0.symm,lt_of_le_of_ne (hz.2.trans b.property.2) hz1⟩
    exact mul_le_mul_of_nonpos_right (hx (Ioo_subset_Icc_self hzi) b.property hz.2) (D.deriv_neg _ hzi).le
  rw [intervalIntegral.integral_const_mul, D.integral_deriv a b hab] at compare₁ compare₂
  constructor <;> linarith only [hsum,compare₁,compare₂]

/-- Section 2, equation (1), in both directions with IC and IR at every report. -/
theorem feasible_iff_payment_identity (D : Demand) (m : Schedule)
    (hb : ∀ q : Quantile, m.allocation q ∈ Icc (0 : ℝ) 1) :
    Feasible D m ↔ AntitoneOn m.allocation (Icc 0 1) ∧
      ∀ q : Quantile, m.payment q = D.value q*m.allocation q + ∫ z in q.1..1, m.allocation z*deriv D.value z := by
  constructor
  · exact fun h => ⟨h.allocation_antitoneOn,h.payment_identity⟩
  rintro ⟨hx,hp⟩
  have ht : m.truthfulUtility D 1 = 0 := by
    have he := hp ⊤
    change m.payment 1 = _ + ∫ z in (1 : ℝ)..1, _ at he
    simp [Schedule.truthfulUtility,D.bottom,show m.payment 1 = 0 from by simpa [D.bottom] using he]
  refine ⟨hb,?_,?_,?_⟩
  · intro q
    have hh := (utility_bounds_of_payment_identity hx hb hp q ⊤ le_top).2
    change m.truthfulUtility D q - m.truthfulUtility D 1 ≤ (D.value q-D.value 1)*m.allocation q at hh
    rw [ht,D.bottom,sub_zero,sub_zero] at hh
    unfold Schedule.truthfulUtility at hh
    linarith only [hh]
  · intro q t
    rcases le_total q t with h | h
    · have hh := (utility_bounds_of_payment_identity hx hb hp q t h).1
      unfold Schedule.truthfulUtility at hh
      unfold Schedule.utility
      linarith only [hh]
    · have hh := (utility_bounds_of_payment_identity hx hb hp t q h).2
      unfold Schedule.truthfulUtility at hh
      unfold Schedule.utility
      linarith only [hh]
  · intro q
    have hh := (utility_bounds_of_payment_identity hx hb hp q ⊤ le_top).1
    change (D.value q - D.value 1)*m.allocation 1 ≤ m.truthfulUtility D q - m.truthfulUtility D 1 at hh
    rw [ht,D.bottom,sub_zero,sub_zero] at hh
    exact (mul_nonneg (D.value_nonneg q) (hb ⊤).1).trans hh

end MV
