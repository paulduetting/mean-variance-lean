import MV.UniformBenchmark
import MV.ModelACutoffLimits
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Real.Sqrt

/-! # Comparative statics of the uniform benchmark following Table 1 -/

noncomputable section
open Set Filter Topology

namespace MV.UniformBenchmark

private abbrev D := uniformValuationDistribution.demand

/-- For a strictly increasing residual, the signs on either side of a root persist when k varies. -/
private theorem continuousAt_root {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hroot : ∀ t, 0 < t → f t ∈ Ioo 0 (1/2) ∧ F t (f t) = 0)
    (hmono : ∀ t, 0 < t → StrictMonoOn (F t) (Ioo 0 (1/2)))
    (hc : ∀ x, ContinuousAt (fun t => F t x) k) : ContinuousAt f k := by
  obtain ⟨hfk,hz⟩ := hroot k hk
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c,hac,hc'⟩ := exists_between (max_lt ha hfk.1)
    have hcin : c ∈ Ioo (0:ℝ) (1/2) := ⟨(le_max_right _ _).trans_lt hac,hc'.trans hfk.2⟩
    have hneg : F k c < 0 := (hmono k hk hcin hfk hc').trans_eq hz
    filter_upwards [Ioi_mem_nhds hk,(hc c).eventually (gt_mem_nhds hneg)] with t ht h
    apply ((le_max_left _ _).trans_lt hac).trans
    by_contra! hle
    obtain ⟨hft,he⟩ := hroot t ht
    exact h.not_ge (he ▸ (hmono t ht).monotoneOn hft hcin hle)
  · intro b hb
    obtain ⟨c,hc',hcb⟩ := exists_between (lt_min hb hfk.2)
    have hcin : c ∈ Ioo (0:ℝ) (1/2) := ⟨hfk.1.trans hc',hcb.trans_le (min_le_right _ _)⟩
    have hpos : 0 < F k c := hz ▸ hmono k hk hfk hcin hc'
    filter_upwards [Ioi_mem_nhds hk,(hc c).eventually (lt_mem_nhds hpos)] with t ht h
    apply lt_trans _ (hcb.trans_le (min_le_left _ _))
    by_contra! hle
    obtain ⟨hft,he⟩ := hroot t ht
    exact h.not_ge (he ▸ (hmono t ht).monotoneOn hcin hft hle)

theorem cutoff_continuousAt {k : ℝ} (hk : 0 < k) : ContinuousAt cutoff k :=
  continuousAt_root (F := fun t x => 8*x^3+6*t*x^2-1) hk (fun _ ht => cutoff_root ht)
    (fun _ ht => (UniformModelA.cubic_strictMono ht).mono Ioo_subset_Ioi_self) (fun _ => by fun_prop)

theorem price_continuousAt {k : ℝ} (hk : 0 < k) : ContinuousAt price k :=
  continuousAt_root (F := pricePolynomial) hk (fun _ ht => ⟨(price_root ht).1,(price_root ht).2.1⟩)
    (fun _ ht => (pricePolynomial_strictMono ht).mono Ioo_subset_Icc_self) (fun _ => by unfold pricePolynomial; fun_prop)

/-- A factored secant identity avoids assuming differentiability before differentiating the root. -/
private theorem derivative_of_secant {f den : ℝ → ℝ} {k c : ℝ} (hd : ContinuousAt den k)
    (hn : den k ≠ 0) (he : ∀ᶠ t in 𝓝 k, (f t-f k)*den t = (t-k)*c) :
    HasDerivAt f (c/den k) k := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h : Tendsto (fun t => c/den t) (𝓝[≠] k) (𝓝 (c/den k)) :=
    (continuousAt_const.div hd hn).continuousWithinAt
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds he,mem_nhdsWithin_of_mem_nhds (hd.eventually_ne hn),
    self_mem_nhdsWithin] with t h₁ h₂ ht
  rw [slope_def_field]
  apply (div_eq_div_iff h₂ (sub_ne_zero.mpr ht)).mpr
  linarith only [h₁]

theorem cutoff_hasDerivAt {k : ℝ} (hk : 0 < k) :
    HasDerivAt cutoff (-(cutoff k)/(4*cutoff k+2*k)) k := by
  let r := cutoff k
  let den (t : ℝ) := 8*((cutoff t)^2+cutoff t*r+r^2)+6*t*(cutoff t+r)
  have cr := cutoff_continuousAt hk
  have hd : ContinuousAt den k :=
    (continuousAt_const.mul (((cr.pow 2).add (cr.mul_const r)).add continuousAt_const)).add
      ((continuousAt_const.mul continuousAt_id).mul (cr.add continuousAt_const))
  have hr : 0 < r := (cutoff_root hk).1.1
  have d0 : den k = 6*r*(4*r+2*k) := by dsimp [den,r]; ring
  have hn : den k ≠ 0 := d0 ▸ (by positivity)
  have diff : ∀ᶠ t in 𝓝 k, (cutoff t-cutoff k)*den t = (t-k)*(-6*r^2) := by
    filter_upwards [Ioi_mem_nhds hk] with t ht
    dsimp [den,r]
    linarith only [(cutoff_root (k := t) ht).2,(cutoff_root hk).2]
  apply (derivative_of_secant hd hn diff).congr_deriv
  rw [d0]
  change -6*r^2/(6*r*(4*r+2*k)) = -r/(4*r+2*k)
  field_simp [hr.ne']

theorem price_hasDerivAt {k : ℝ} (hk : 0 < k) :
    HasDerivAt price (-(price k)^2*(3-4*price k)/(2+6*k*price k*(1-2*price k))) k := by
  let p := price k
  let den (t : ℝ) := 2+t*(3*(price t+p)-4*((price t)^2+price t*p+p^2))
  have cp := price_continuousAt hk
  have hd : ContinuousAt den k :=
    continuousAt_const.add (continuousAt_id.mul ((continuousAt_const.mul (cp.add continuousAt_const)).sub
      (continuousAt_const.mul (((cp.pow 2).add (cp.mul_const p)).add continuousAt_const))))
  have hp : 0 < p := (price_root hk).1.1
  have hhalf : p < 1/2 := (price_root hk).1.2
  have hslack : 0 < 1-2*p := by linarith only [hhalf]
  have d0 : den k = 2+6*k*p*(1-2*p) := by dsimp [den,p]; ring
  have hn : den k ≠ 0 := d0 ▸ (by positivity)
  have diff : ∀ᶠ t in 𝓝 k, (price t-price k)*den t = (t-k)*(-p^2*(3-4*p)) := by
    filter_upwards [Ioi_mem_nhds hk] with t ht
    have h₁ := (price_root (k := t) ht).2.1
    have h₂ := (price_root hk).2.1
    unfold pricePolynomial at h₁ h₂
    dsimp [den,p]
    linarith only [h₁,h₂]
  simpa only [d0] using derivative_of_secant hd hn diff

theorem derivatives_negative {k : ℝ} (hk : 0 < k) : deriv cutoff k < 0 ∧ deriv price k < 0 := by
  rw [(cutoff_hasDerivAt hk).deriv,(price_hasDerivAt hk).deriv]
  have hr := (cutoff_root hk).1.1
  have hp := (price_root hk).1.1
  have hp' := (price_root hk).1.2
  have hs : 0 < 1-2*price k := by linarith
  have hs' : 0 < 3-4*price k := by linarith
  exact ⟨div_neg_of_neg_of_pos (neg_neg_of_pos hr) (by positivity),
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hp)) hs') (by positivity)⟩

private theorem ratio_of_scaled_square {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ k, 0 < k → 0 ≤ f k)
    (h : Tendsto (fun k => c*k*(f k)^2) atTop (𝓝 1)) :
    Tendsto (fun k => f k/(1/Real.sqrt (c*k))) atTop (𝓝 1) := by
  have hs : Tendsto (fun k => Real.sqrt (c*k*(f k)^2)) atTop (𝓝 1) := by
    simpa using (Real.continuous_sqrt.tendsto 1).comp h
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  rw [Real.sqrt_mul (mul_nonneg hc.le hk.le),Real.sqrt_sq (hf k hk)]
  simp [div_eq_mul_inv,mul_comm]

/-- All three equivalents below use v6's ratio-to-one definition. -/
theorem high_risk_equivalents :
    Tendsto (fun k => cutoff k/(1/Real.sqrt (6*k))) atTop (𝓝 1) ∧
    Tendsto (fun k => D.modelABenchmark k/Real.sqrt (3/(8*k))) atTop (𝓝 1) ∧
    Tendsto (fun k => price k/(1/Real.sqrt (3*k))) atTop (𝓝 1) := by
  have hr : Tendsto cutoff atTop (𝓝 0) := by
    simpa [cutoff] using (tendsto_const_nhds (x := (1:ℝ))).sub D.modelAExclusion_atTop
  have hp : Tendsto price atTop (𝓝 0) := (bestPosted_price_limits D revenue_concave).2
  have ha : Tendsto (fun k => cutoff k/(1/Real.sqrt (6*k))) atTop (𝓝 1) := by
    apply ratio_of_scaled_square (by norm_num) (fun _ hk => (cutoff_root hk).1.1.le)
    have h : Tendsto (fun k => 1-8*(cutoff k)^3) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((hr.pow 3).const_mul 8)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    linarith only [(cutoff_root hk).2]
  refine ⟨ha,?_,?_⟩
  · have h : Tendsto (fun k => (cutoff k/(1/Real.sqrt (6*k)))⁻¹) atTop (𝓝 1) := by
      simpa using ha.inv₀ (by norm_num)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    obtain ⟨_,_,hs,_,_⟩ := UniformModelA.cutoff_cubic hk
    change D.modelABenchmark k = 1/(4*k*cutoff k) at hs
    rw [hs]
    have hr' : 0 < cutoff k := (cutoff_root hk).1.1
    have hs' : Real.sqrt (6*k) = 4*k*Real.sqrt (3/(8*k)) := by
      have h₁ := Real.sq_sqrt (show 0 ≤ 6*k by positivity)
      have h₂ := Real.sq_sqrt (show 0 ≤ 3/(8*k) by positivity)
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow,h₂,h₁]
      field_simp
      ring
    rw [hs']
    field_simp [hr'.ne',hk.ne']
  · apply ratio_of_scaled_square (by norm_num) (fun _ hk => (price_root hk).1.1.le)
    have h : Tendsto (fun k => 3*(1-2*price k)/(3-4*price k)) atTop (𝓝 1) := by
      convert ((tendsto_const_nhds.sub (hp.const_mul 2)).const_mul 3).div
        (tendsto_const_nhds.sub (hp.const_mul 4)) (by norm_num : (3-4*(0:ℝ)) ≠ 0) using 1
      norm_num
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    have hden : 0 < 3-4*price k := by linarith only [(price_root hk).1.2]
    apply (div_eq_iff hden.ne').mpr
    have hz := (price_root hk).2.1
    unfold pricePolynomial at hz
    linarith only [hz]

end MV.UniformBenchmark
