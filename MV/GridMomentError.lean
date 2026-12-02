import MV.ScalarReduction

/-! # Error in Model B moments, including at zero allocation -/

noncomputable section
open Set MeasureTheory

namespace MV

private theorem perspective_support {V x p : ℝ} (hp : p ∈ Icc 0 (V*x)) (c : ℝ) :
    p^2/x - (2*c*p-c^2*x) = x*(p/x-c)^2 := by
  by_cases h : x = 0
  · have hz : p = 0 := le_antisymm (by simpa [h] using hp.2) hp.1
    simp [h,hz]
  · field_simp
    ring

private theorem perspective_difference_le {V x y p u : ℝ} (hV : 0 ≤ V) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : p ∈ Icc 0 (V*x)) (hu : u ∈ Icc 0 (V*y)) :
    p^2/x-u^2/y ≤ 2*V*|p-u|+V^2*|x-y| := by
  let c := p/x
  have hc : c ∈ Icc 0 V := by
    refine ⟨div_nonneg hp.1 hx,?_⟩
    rcases hx.eq_or_lt with he | he
    · simpa [c,← he] using hV
    · exact (div_le_iff₀ he).mpr hp.2
  have hm := perspective_support hp c
  have hn := perspective_support hu c
  have hz : p/x-c = 0 := sub_self _
  rw [hz,zero_pow (by decide),mul_zero] at hm
  have gap := mul_nonneg hy (sq_nonneg (u/y-c))
  have p₁ := mul_le_mul_of_nonneg_left (le_abs_self (p-u)) (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hc.1)
  have x₁ := mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) (sq_nonneg c)
  have p₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 (by norm_num : 0 ≤ (2:ℝ))) (abs_nonneg (p-u))
  have x₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.1 hc.2 2) (abs_nonneg (x-y))
  nlinarith only [hm,hn,gap,p₁,x₁,p₂,x₂]

/-- The perspective extends to (0,0) with the same bound on the whole closed payment cone. -/
theorem perspective_error_on_cone {V x y p u : ℝ} (hV : 0 ≤ V) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : p ∈ Icc 0 (V*x)) (hu : u ∈ Icc 0 (V*y)) :
    |p^2/x-u^2/y| ≤ 2*V*|p-u|+V^2*|x-y| := by
  refine abs_sub_le_iff.mpr ⟨perspective_difference_le hV hx hy hp hu,?_⟩
  simpa only [abs_sub_comm u p,abs_sub_comm y x] using perspective_difference_le hV hy hx hu hp

theorem contingent_second_point_error {D : Demand} {m n : Schedule} (hm : Feasible D m) (hn : Feasible D n)
    (q : Quantile) :
    |PayRule.onAllocation.secondAt m q - PayRule.onAllocation.secondAt n q| ≤
      2*D.value 0*|m.payment q-n.payment q|+(D.value 0)^2*|m.allocation q-n.allocation q| := by
  have cone {j : Schedule} (hj : Feasible D j) : j.payment q ∈ Icc 0 (D.value 0*j.allocation q) :=
    ⟨hj.payment_nonneg q,(hj.payment_le q).trans (mul_le_mul_of_nonneg_right
      (D.strictAntiOn.antitoneOn ⟨le_rfl,zero_le_one⟩ q.property q.property.1) (hj.allocation_mem q).1)⟩
  exact perspective_error_on_cone D.top_pos.le (hm.allocation_mem q).1 (hn.allocation_mem q).1 (cone hm) (cone hn)

private theorem abs_integral_sub_le {f g : ℝ → ℝ} (hf : Integrable f quantileMeasure)
    (hg : Integrable g quantileMeasure) : |(∫ q, f q ∂quantileMeasure)-(∫ q, g q ∂quantileMeasure)| ≤
      ∫ q, |f q-g q| ∂quantileMeasure := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs

private theorem mean_le_top {D : Demand} {m : Schedule} (hm : Feasible D m) :
    (m.moments .onAllocation).mean ≤ D.value 0 := by
  let t := D.monopolyQuantile
  exact (hm.mean_le_monopoly _).trans ((mul_le_of_le_one_left (D.value_nonneg t) t.property.2).trans
    (D.strictAntiOn.antitoneOn ⟨le_rfl,zero_le_one⟩ t.property t.property.1))

/-- Perturbing allocation and interim payment in L¹ controls the full mean–variance payoff. -/
theorem contingent_payoff_error {D : Demand} {m n : Schedule} {lam e δ : ℝ} (hm : Feasible D m)
    (hn : Feasible D n) (hl : 0 ≤ lam)
    (hp : (∫ q, |m.payment q-n.payment q| ∂quantileMeasure) ≤ e)
    (hx : (∫ q, |m.allocation q-n.allocation q| ∂quantileMeasure) ≤ δ) :
    |(m.moments .onAllocation).payoff lam-(n.moments .onAllocation).payoff lam| ≤
      (1+4*lam*D.value 0)*e+lam*(D.value 0)^2*δ := by
  let V := D.value 0
  let M := m.moments .onAllocation
  let N := n.moments .onAllocation
  have hμ : |M.mean-N.mean| ≤ e := (abs_integral_sub_le hm.payment_integrable hn.payment_integrable).trans hp
  have hS : |M.second-N.second| ≤ 2*V*e+V^2*δ := by
    have im := hm.contingent_second_integrable hm.allocation_integrable hm.payment_integrable
    have iN := hn.contingent_second_integrable hn.allocation_integrable hn.payment_integrable
    have ip : Integrable (fun q => 2*V*|m.payment q-n.payment q|) quantileMeasure :=
      ((hm.payment_integrable.sub hn.payment_integrable).abs).const_mul _
    have ix : Integrable (fun q => V^2*|m.allocation q-n.allocation q|) quantileMeasure :=
      ((hm.allocation_integrable.sub hn.allocation_integrable).abs).const_mul _
    refine (abs_integral_sub_le im iN).trans ?_
    have hb := integral_mono_ae (im.sub iN).abs (ip.add ix)
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono
        (fun q hq => contingent_second_point_error hm hn ⟨q,hq⟩))
    refine hb.trans ?_
    simp only [Pi.add_apply]
    rw [integral_add ip ix, integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) D.top_pos.le))
      (mul_le_mul_of_nonneg_left hx (sq_nonneg V))
  have hμ₂ : |M.mean^2-N.mean^2| ≤ 2*V*e := by
    rw [show M.mean^2-N.mean^2 = (M.mean+N.mean)*(M.mean-N.mean) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hm.mean_nonneg _) (hn.mean_nonneg _))]
    exact mul_le_mul (by linarith only [(mean_le_top hm : M.mean ≤ V),(mean_le_top hn : N.mean ≤ V)])
      hμ (abs_nonneg _) (mul_nonneg (by norm_num) D.top_pos.le)
  have h₁ := abs_sub_le_iff.mp hμ
  have h₂ := abs_sub_le_iff.mp hS
  have h₃ := abs_sub_le_iff.mp hμ₂
  change |M.payoff lam-N.payoff lam| ≤ (1+4*lam*V)*e+lam*V^2*δ
  unfold Moments.payoff Moments.variance
  apply abs_sub_le_iff.mpr
  constructor
  · nlinarith only [h₁.1,mul_le_mul_of_nonneg_left h₂.2 hl,mul_le_mul_of_nonneg_left h₃.1 hl]
  · nlinarith only [h₁.2,mul_le_mul_of_nonneg_left h₂.1 hl,mul_le_mul_of_nonneg_left h₃.2 hl]

end MV
