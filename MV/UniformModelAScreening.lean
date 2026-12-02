import MV.ModelARegularScreening
import MV.UniformDistribution

/-! # The Model A screening contract and the cubic in the uniform example -/

noncomputable section
open Set Filter Topology

namespace MV.UniformModelA

private abbrev D := uniformValuationDistribution.demand

private theorem value_at {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : D.value q = 1-q :=
  uniform_distribution_value ⟨q,hq⟩

private theorem value_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : deriv D.value q = -1 := by
  apply (((hasDerivAt_id q).const_sub 1).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Icc_mem_nhds hq.1 hq.2] with y hy
  exact value_at hy

private theorem kappa_at {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : D.kappa q = q-1 := by
  rw [Demand.kappa,value_at (Ioo_subset_Icc_self hq),value_deriv hq]
  ring

theorem risk_regular : uniformValuationDistribution.demand.RiskRegular := by
  intro q hq
  have hd : HasDerivAt D.kappa 1 q := by
    apply ((hasDerivAt_id q).sub_const 1).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hq] with y hy
    exact kappa_at hy
  rw [hd.deriv]
  norm_num

theorem monopoly : uniformValuationDistribution.demand.monopolyQuantile.val = 1/2 := by
  have hm := D.monopolyQuantile_spec.1 (⟨1/2,by constructor <;> norm_num⟩ : Quantile)
  change (1/2)*D.value (1/2) ≤ D.monopolyQuantile.val*D.value D.monopolyQuantile at hm
  rw [value_at (by constructor <;> norm_num : (1/2:ℝ) ∈ Icc 0 1),value_at D.monopolyQuantile.property] at hm
  have z : (D.monopolyQuantile.val-1/2)^2 ≤ 0 := by linarith only [hm]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _)))

private theorem tail_mem {q : ℝ} (hq : q ∈ Ico (1/2:ℝ) 1) : q ∈ Ico D.monopolyQuantile.val 1 := monopoly ▸ hq

private theorem slope_at {q : ℝ} (hq : q ∈ Ico (1/2:ℝ) 1) : D.envelopeSlope q = 1/(1-q)^2 := by
  have hi := D.tail_subset_interior (tail_mem hq)
  have h := (uniformValuationDistribution.modelA_no_ironing.tail_formula (D.tailRiskRegular_of_global risk_regular) q (tail_mem hq)).2
  rw [value_deriv hi,value_at (Ioo_subset_Icc_self hi),neg_neg] at h
  exact h

private theorem primitive_derivative {q : ℝ} (hq : q ∈ Ioo (1/2:ℝ) 1) :
    HasDerivAt D.slopePrimitive (2/(1-q)^4) q := by
  have hi := D.tail_subset_interior (tail_mem (Ioo_subset_Ico_self hq))
  have hv := (sub_pos.mpr hq.2).ne'
  have hs : HasDerivAt D.envelopeSlope (2/(1-q)^3) q := by
    have he : D.envelopeSlope =ᶠ[𝓝 q] (fun t : ℝ => 1/(1-t)^2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
      exact slope_at (Ioo_subset_Ico_self ht)
    have h := ((hasDerivAt_const q (1:ℝ)).div (((hasDerivAt_id q).const_sub 1).fun_pow 2) (pow_ne_zero _ hv)).congr_of_eventuallyEq he
    convert h using 1
    simp
    field_simp
  have he := (uniformValuationDistribution.modelA_no_ironing.tail_formula (D.tailRiskRegular_of_global risk_regular) q
    (tail_mem (Ioo_subset_Ico_self hq))).1
  convert D.hasDerivAt_slopePrimitive_of_slope hq.2 hs using 1
  rw [he,value_at (Ioo_subset_Icc_self hi)]
  field_simp

private theorem cubic_primitive_derivative {q : ℝ} (hq : q < 1) :
    HasDerivAt (fun t : ℝ => (2/3)/(1-t)^3) (2/(1-q)^4) q := by
  have hv := (sub_pos.mpr hq).ne'
  have h := (hasDerivAt_const q (2/3:ℝ)).div (((hasDerivAt_id q).const_sub 1).fun_pow 3) (pow_ne_zero _ hv)
  convert h using 1
  simp
  field_simp

/-- The uniform normalizer, evaluated from the actual probability law. -/
theorem normalizer {b : ℝ} (hb : b ∈ Ico (1/2:ℝ) 1) :
    uniformValuationDistribution.demand.slopePrimitive b = (2/3)*(1/(1-b)^3-8) := by
  have hz := D.slopePrimitive_initial (right_mem_Icc.mpr D.monopolyQuantile.property.1)
  rw [monopoly] at hz
  rcases hb.1.eq_or_lt with rfl | hb'
  · norm_num at hz ⊢
    exact hz
  let f (q : ℝ) := D.slopePrimitive q - (2/3)/(1-q)^3
  have hc : ContinuousOn f (Icc (1/2) b) := by
    intro q hq
    have hqi : q ∈ Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<1/2).trans_le hq.1,hq.2.trans_lt hb.2⟩
    exact ((D.slopePrimitive_continuousAt hqi).sub (cubic_primitive_derivative hqi.2).continuousAt).continuousWithinAt
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hb' hc (fun t ht => by
    have hi : t ∈ Ioo (1/2:ℝ) 1 := ⟨ht.1,ht.2.trans hb.2⟩
    simpa only [sub_self] using (primitive_derivative hi).sub (cubic_primitive_derivative hi.2))
  have h := (eq_div_iff (sub_pos.mpr hb').ne').mp he
  dsimp [f] at h
  rw [hz] at h
  norm_num at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem cubic_strictMono {k : ℝ} (hk : 0 < k) : StrictMonoOn (fun z : ℝ => 8*z^3+6*k*z^2-1) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  have hp : 0 < 8*(b^2+b*a+a^2)+6*k*(b+a) := by positivity
  linarith only [mul_pos (sub_pos.mpr hab) hp]

/-- At every positive weight the cutoff value is the unique root in (0,1/2) of the manuscript's cubic. -/
theorem cutoff_cubic {k : ℝ} (hk : 0 < k) :
    let D := uniformValuationDistribution.demand
    let b := D.modelAExclusion k
    let r := 1-b
    let s := D.modelABenchmark k
    r ∈ Ioo (0:ℝ) (1/2) ∧ s = 3*r/(2*(1-8*r^3)) ∧ s = 1/(4*k*r) ∧
    ((D.modelAContract k).moments .unconditional).mean = s*(1-2*r) ∧
    (∀ z ∈ Ioo (0:ℝ) (1/2), 8*z^3+6*k*z^2-1=0 ↔ z=r) := by
  let b := D.modelAExclusion k
  let r := 1-b
  let s := D.modelABenchmark k
  have hb := (D.modelAExclusion_mem hk).1
  rw [monopoly] at hb
  have hr : r ∈ Ioo (0:ℝ) (1/2) := ⟨sub_pos.mpr hb.2,by dsimp [r,b]; linarith only [hb.1]⟩
  have hr0 : 0 < r := hr.1
  have hcube : 0 < 1-8*r^3 := by
    have h := pow_lt_pow_left₀ hr.2 hr.1.le (by decide : 3 ≠ 0)
    linarith only [h]
  have hs : s = 3*r/(2*(1-8*r^3)) := by
    change D.modelABenchmark k = _
    rw [D.modelABenchmark_eq hk,slope_at (Ioo_subset_Ico_self hb),normalizer (Ioo_subset_Ico_self hb)]
    change (1/r^2)/((2/3)*(1/r^3-8)) = _
    field_simp [hr.1.ne',hcube.ne']
  have hb0 : b ∈ Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) < 1/2).trans hb.1,hb.2⟩
  have hm := D.modelA_boundary_mean hk
  change _ = s*(b+D.kappa b) at hm
  rw [kappa_at hb0] at hm
  have hmean : ((D.modelAContract k).moments .unconditional).mean = s*(1-2*r) := by
    rw [hm]; dsimp [r]; ring
  have hbmk : s = ((D.modelAContract k).moments .unconditional).mean + 1/(2*k) := rfl
  rw [hmean] at hbmk
  have hs' : s = 1/(4*k*r) := by
    apply (eq_div_iff (by positivity)).mpr
    field_simp [hk.ne'] at hbmk
    linarith only [hbmk]
  have eqc := (div_eq_div_iff (by positivity : 2*(1-8*r^3)≠0) (by positivity : 4*k*r≠0)).mp (hs.symm.trans hs')
  have root : 8*r^3+6*k*r^2-1=0 := by linarith only [eqc]
  refine ⟨hr,hs,hs',hmean,fun z hz => ⟨fun he => ?_,fun e => e ▸ root⟩⟩
  exact (cubic_strictMono hk).injOn hz.1 hr.1 (he.trans root.symm)

/-- Explicit screening allocation and payment throughout the closed interval in Example 1. -/
theorem screening_contract {k q : ℝ} (hk : 0 < k)
    (hq : q ∈ Icc (1/2) (uniformValuationDistribution.demand.modelAExclusion k)) :
    let D := uniformValuationDistribution.demand
    let r := 1-D.modelAExclusion k
    (D.modelAContract k).payment q = D.modelABenchmark k*(1-r^2/(1-q)^2) ∧
    (D.modelAContract k).allocation q = (1/r^3-1/(1-q)^3)/(1/r^3-8) := by
  have hb := (D.modelAExclusion_mem hk).1
  rw [monopoly] at hb
  have hi : q ∈ Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) < 1/2).trans_le hq.1,hq.2.trans_lt hb.2⟩
  have hbi : D.modelAExclusion k ∈ Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) < 1/2).trans hb.1,hb.2⟩
  constructor
  · have h := (uniformValuationDistribution.modelA_closed_form hk).fee (D.tailRiskRegular_of_global risk_regular)
      q (show q ∈ Icc D.monopolyQuantile.val (D.modelAExclusion k) from monopoly ▸ hq)
    rw [value_deriv hi,value_deriv hbi,value_at (Ioo_subset_Icc_self hi),value_at (Ioo_subset_Icc_self hbi)] at h
    simpa only [div_div_div_cancel_right₀ (by norm_num : (-1:ℝ) ≠ 0)] using h
  · change (D.slopePrimitive _-D.slopePrimitive (min q (D.modelAExclusion k)))/D.slopePrimitive _ = _
    rw [min_eq_left hq.2,normalizer (Ioo_subset_Ico_self hb),normalizer ⟨hq.1,hi.2⟩,
      ← mul_sub,mul_div_mul_left _ _ (by norm_num : (2/3:ℝ) ≠ 0)]
    ring

/-- A rational enclosure certifies the four-decimal cutoff quoted at risk weight two. -/
theorem cutoff_two_enclosure :
    let D := uniformValuationDistribution.demand
    26604/100000 < 1-D.modelAExclusion 2 ∧ 1-D.modelAExclusion 2 < 26605/100000 := by
  let r := 1-D.modelAExclusion 2
  obtain ⟨hr,_,_,_,hu⟩ := cutoff_cubic (by norm_num : (0:ℝ)<2)
  have root : 8*r^3+6*2*r^2-1=0 := (hu r hr).mpr rfl
  have mono := (cubic_strictMono (by norm_num : (0:ℝ)<2)).monotoneOn
  constructor
  · by_contra! h
    have hle := mono hr.1 (by norm_num : (26604/100000:ℝ) ∈ Ioi 0) h
    change 8*r^3+6*2*r^2-1 ≤ _ at hle
    rw [root] at hle
    norm_num at hle
  · by_contra! h
    have hle := mono (by norm_num : (26605/100000:ℝ) ∈ Ioi 0) hr.1 h
    change _ ≤ 8*r^3+6*2*r^2-1 at hle
    rw [root] at hle
    norm_num at hle

end MV.UniformModelA
