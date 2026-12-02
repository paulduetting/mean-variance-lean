import MV.EnvelopePrimitive

/-! # Monotonicity, flat intervals, and limits of the Model A scalar map -/

noncomputable section
open Set Filter MeasureTheory Topology

namespace MV
namespace Demand
variable (D : Demand)

def scalarNumerator (b : ℝ) : ℝ := (1-b)*D.envelopeSlope b+D.reciprocalEnvelope b

def modelAScalar (b : ℝ) : ℝ := D.scalarNumerator b/D.slopePrimitive b

private theorem envelope_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < D.reciprocalEnvelope x :=
  (mul_pos D.initialSlope_pos hx.1).trans_le (D.initialLine_le ⟨hx.1.le,hx.2⟩)

theorem scalarNumerator_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < D.scalarNumerator x :=
  add_pos (mul_pos (sub_pos.mpr hx.2) (D.envelopeSlope_pos hx.2)) (D.envelope_pos hx)

private theorem scalarNumerator_continuousAt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContinuousAt D.scalarNumerator x :=
  ((continuousAt_const.sub continuousAt_id).mul (D.envelopeSlope_continuousAt hx)).add
    (D.reciprocalEnvelope_continuousInterior.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem modelAScalar_continuous : ContinuousOn D.modelAScalar (Ioo D.monopolyQuantile.val 1) := by
  intro x hx
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans hx.1,hx.2⟩
  exact ((D.scalarNumerator_continuousAt hi).div (D.slopePrimitive_continuousAt hi) (D.slopePrimitive_pos hx).ne').continuousWithinAt

theorem scalarNumerator_increment {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (hab : a ≤ b) :
    (1-b)*(D.envelopeSlope b-D.envelopeSlope a) ≤ D.scalarNumerator b-D.scalarNumerator a ∧
    D.scalarNumerator b-D.scalarNumerator a ≤ (1-a)*(D.envelopeSlope b-D.envelopeSlope a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have h₁ := D.reciprocalEnvelope_isMinorant.1.le_slope_of_hasDerivAt ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩
    hab (D.envelopeSlope_hasDeriv ha)
  have h₂ := D.reciprocalEnvelope_isMinorant.1.slope_le_of_hasDerivAt ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩
    hab (D.envelopeSlope_hasDeriv hb)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hab)] at h₁
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hab)] at h₂
  unfold scalarNumerator
  constructor <;> linarith only [h₁,h₂]

/-- The coefficient controlling strict decrease is strictly positive. -/
theorem scalar_cross_gap {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    (1-a)*D.slopePrimitive a < D.scalarNumerator a*D.reciprocalEnvelope a := by
  rw [D.slopePrimitive_parts ha.2,scalarNumerator]
  have hI : 0 ≤ ∫ t in 0..a, (D.envelopeSlope t)^2 :=
    intervalIntegral.integral_nonneg_of_forall ha.1.le fun _ => sq_nonneg _
  linarith only [mul_nonneg (sub_nonneg.mpr ha.2.le) hI,sq_pos_of_pos (D.envelope_pos ha)]

/-- Two risk-equation values agree precisely when the two envelope slopes agree. -/
theorem modelAScalar_compare {a b : ℝ} (ha : a ∈ Ioo D.monopolyQuantile.val 1)
    (hb : b ∈ Ioo D.monopolyQuantile.val 1) (hab : a ≤ b) :
    D.modelAScalar b ≤ D.modelAScalar a ∧ (D.modelAScalar b = D.modelAScalar a ↔ D.envelopeSlope b=D.envelopeSlope a) := by
  have ai : a ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans ha.1,ha.2⟩
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans hb.1,hb.2⟩
  have hN := D.scalarNumerator_increment ai bi hab
  have hJ := D.slopePrimitive_increment hab hb.2
  rcases (D.envelopeSlope_monotone ai bi hab).eq_or_lt with he | he
  · have hz : D.envelopeSlope b-D.envelopeSlope a = 0 := sub_eq_zero.mpr he.symm
    simp only [hz,mul_zero] at hN hJ
    have en := sub_eq_zero.mp (le_antisymm hN.2 hN.1)
    have ej := sub_eq_zero.mp (le_antisymm hJ.2 hJ.1)
    simp [modelAScalar,en,ej,he]
  · have h₁ := mul_le_mul_of_nonneg_right hN.2 (D.slopePrimitive_pos ha).le
    have h₂ := mul_lt_mul_of_pos_right (D.scalar_cross_gap ai) (sub_pos.mpr he)
    have h₃ := mul_le_mul_of_nonneg_left hJ.1 (D.scalarNumerator_pos ai).le
    have hs : D.modelAScalar b < D.modelAScalar a := by
      apply (div_lt_div_iff₀ (D.slopePrimitive_pos hb) (D.slopePrimitive_pos ha)).mpr
      linarith only [h₁,h₂,h₃]
    exact ⟨hs.le,iff_of_false hs.ne he.ne'⟩

theorem modelAScalar_antitone : AntitoneOn D.modelAScalar (Ioo D.monopolyQuantile.val 1) :=
  fun _ ha _ hb hab => (D.modelAScalar_compare ha hb hab).1

theorem modelAScalar_at_monopoly : Tendsto D.modelAScalar (𝓝[>] D.monopolyQuantile.val) atTop := by
  let a := D.monopolyQuantile.val
  have ha := D.monopolyQuantile_mem_Ioo
  have en : D.scalarNumerator a = D.initialSlope := by
    dsimp [scalarNumerator,a]
    rw [D.envelopeSlope_initial le_rfl,D.reciprocalEnvelope_monopoly]
    ring
  have hN := (D.scalarNumerator_continuousAt ha).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))
  have hJ : Tendsto D.slopePrimitive (𝓝[>] a) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have he := D.slopePrimitive_initial (right_mem_Icc.mpr ha.1.le)
      simpa only [he] using (D.slopePrimitive_continuousAt ha).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))
    · filter_upwards [Ioo_mem_nhdsGT ha.2] with x hx using D.slopePrimitive_pos hx
  rw [en] at hN
  simpa only [modelAScalar,div_eq_mul_inv] using hN.pos_mul_atTop D.initialSlope_pos hJ.inv_tendsto_nhdsGT_zero

theorem primitive_div_slope_at_one : Tendsto (fun q => D.slopePrimitive q/D.envelopeSlope q) (𝓝[<] (1:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro M
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hmem : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo D.monopolyQuantile.val 1 := Ioo_mem_nhdsLT D.monopolyQuantile_mem_Ioo.2
  obtain ⟨d,hd,hC⟩ := (hmem.and (D.reciprocalEnvelope_at_one.eventually (eventually_ge_atTop (2*B)))).exists
  filter_upwards [Ioo_mem_nhdsLT hd.2,D.envelopeSlope_at_one.eventually (eventually_gt_atTop (2*D.envelopeSlope d))] with q hq hh
  apply (le_div_iff₀ (D.envelopeSlope_pos hq.2)).mpr
  have hdiff := sub_nonneg.mpr (D.envelopeSlope_monotone_before_one hd.2 hq.2 hq.1.le)
  have hj := (D.slopePrimitive_increment hq.1.le hq.2).1
  linarith only [mul_le_mul_of_nonneg_right hC hdiff,hj,D.slopePrimitive_pos hd,
    mul_nonneg hB (sub_nonneg.mpr hh.le),mul_le_mul_of_nonneg_right (show M ≤ B from le_max_left _ _) (D.envelopeSlope_pos hq.2).le]

theorem modelAScalar_at_one : Tendsto D.modelAScalar (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hlim := D.primitive_div_slope_at_one.inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [Ioo_mem_nhdsLT D.monopolyQuantile_mem_Ioo.2] with q hq
    exact (div_pos (D.scalarNumerator_pos ⟨D.monopolyQuantile_mem_Ioo.1.trans hq.1,hq.2⟩) (D.slopePrimitive_pos hq)).le
  · filter_upwards [Ioo_mem_nhdsLT D.monopolyQuantile_mem_Ioo.2] with q hq
    change D.scalarNumerator q/D.slopePrimitive q ≤ (D.slopePrimitive q/D.envelopeSlope q)⁻¹
    rw [inv_div]
    apply div_le_div_of_nonneg_right _ (D.slopePrimitive_pos hq).le
    unfold scalarNumerator
    linarith only [D.envelope_le_quantile_mul_slope ⟨D.monopolyQuantile_mem_Ioo.1.trans hq.1,hq.2⟩]

/-- The a.e. derivative displayed in the appendix also holds across ironing intervals. -/
theorem modelAScalar_ae_deriv : ∀ᵐ x : ℝ, x ∈ Ioo D.monopolyQuantile.val 1 →
    HasDerivAt D.modelAScalar
      (-(deriv D.envelopeSlope x)*((D.reciprocalEnvelope x)^2+
        (1-x)*(∫ t in 0..x, (D.envelopeSlope t)^2))/(D.slopePrimitive x)^2) x := by
  have bounded (r : ℚ) : ∀ᵐ x : ℝ, x ∈ Ioo 0 (r:ℝ) → (r:ℝ)<1 → DifferentiableAt ℝ D.envelopeSlope x := by
    by_cases hr : (r:ℝ)<1
    · filter_upwards [(D.envelopeSlope_absolutelyContinuous zero_lt_one hr).ae_differentiableAt] with x h hx _
      exact h (Icc_subset_uIcc ⟨hx.1.le,hx.2.le⟩)
    · exact ae_of_all _ (fun _ _ h => False.elim (hr h))
  filter_upwards [ae_all_iff.mpr bounded,D.slopePrimitive_ae_deriv] with x hd hJ hx
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨D.monopolyQuantile_mem_Ioo.1.trans hx.1,hx.2⟩
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hx.2
  have hh := (hd r ⟨hi.1,hr⟩ hr').hasDerivAt
  have hN := ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).mul hh).add (D.envelopeSlope_hasDeriv hi))
  have hT := hN.div (hJ hi) (D.slopePrimitive_pos hx).ne'
  convert hT using 1
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,id_eq]
  rw [D.slopePrimitive_parts hx.2]
  ring

end Demand
end MV
