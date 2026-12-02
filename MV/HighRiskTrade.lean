import MV.OptimalCutoffLimits

/-! # Trade at large risk weights

A post with price K divided by the risk weight makes the scaled optimal payoff
arbitrarily large. The second-moment bound then forces the probability of trade
to one. These statements allow a different global maximizer at every weight.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {m : Schedule}

theorem Feasible.tradeProbability_mem (hm : Feasible D m) : m.tradeProbability ∈ Icc (0:ℝ) 1 := by
  have hq := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Icc (0:ℝ) 1) measurableSet_Icc
  refine ⟨integral_nonneg_of_ae (hq.mono fun q h => (hm.allocation_mem ⟨q,h⟩).1),?_⟩
  have h := integral_mono_ae hm.allocation_integrable (integrable_const (μ := quantileMeasure) (1:ℝ))
    (hq.mono fun q h => (hm.allocation_mem ⟨q,h⟩).2)
  simpa only [integral_const,probReal_univ,one_smul,Schedule.tradeProbability] using h

/-- The fixed-trade upper bound in the proof of Corollary 8, written without endpoint divisions. -/
theorem Feasible.trade_payoff_bound (hm : Feasible D m) {k : ℝ} :
    4*k*(1-m.tradeProbability)*((m.moments .onAllocation).payoff k) ≤ m.tradeProbability := by
  let A := m.tradeProbability
  let z := m.moments .onAllocation
  have hA := hm.tradeProbability_mem
  rcases hA.1.eq_or_lt with hz | ha
  · have he := hm.moments_zero_of_no_trade hz.symm .onAllocation
    simp [he,Moments.payoff,Moments.variance,← hz]
  · have hb : z.mean^2 ≤ z.second*A := (div_le_iff₀ ha).mp (hm.second_moment_bound ha).1
    have he : A*(A-4*k*(1-A)*z.payoff k) =
        (A-2*k*(1-A)*z.mean)^2+4*k^2*(1-A)*(z.second*A-z.mean^2) := by
      unfold Moments.payoff Moments.variance
      ring
    have hn : 0 ≤ A*(A-4*k*(1-A)*z.payoff k) := he ▸ add_nonneg (sq_nonneg _) (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hA.2)) (sub_nonneg.mpr hb))
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn ha)

/-- A tail cutoff realizes every posted price between zero and the value at its left endpoint. -/
private theorem posted_price_in_tail (D : Demand) (d : Quantile) {P : ℝ} (hP : P ∈ Icc 0 (D.value d)) :
    ∃ t : Quantile, d ≤ t ∧ D.value t = P := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' d.property.2 (D.continuousOn.mono
    (Icc_subset_Icc_left d.property.1)) (show P ∈ Icc (D.value 1) (D.value d) from D.bottom ▸ hP)
  exact ⟨⟨x,d.property.1.trans hx.1,hx.2⟩,hx.1,he⟩

/-- Even the best posted benchmark has unbounded risk-weight-scaled payoff. -/
theorem scaled_postedValue_atTop (D : Demand) :
    Tendsto (fun k => k*postedValue D k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  let K := 4*(|C|+1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hb : max (1/2 : ℝ) (1-(1/2)/K) < 1 :=
    max_lt (by norm_num) (sub_lt_self _ (div_pos (by norm_num) hK))
  obtain ⟨d,hd,hd1⟩ := exists_between hb
  have hd₁ := (le_max_left _ _).trans_lt hd
  let a : Quantile := ⟨d,by linarith only [hd₁],hd1.le⟩
  have hv : 0 < D.value a := D.value_pos_of_lt_one hd1
  have hdK : (1-d)*K ≤ 1/2 := (le_div_iff₀ hK).mp (by linarith only [(le_max_right _ _).trans_lt hd])
  filter_upwards [eventually_gt_atTop (K/D.value a)] with k hk
  have hk' := (div_pos hK hv).trans hk
  have hP : K/k ≤ D.value a := (div_le_iff₀ hk').mpr
    (by linarith only [(div_lt_iff₀ hv).mp hk])
  obtain ⟨t,hat,ht⟩ := posted_price_in_tail D a ⟨(div_pos hK hk').le,hP⟩
  have htK : (1/2 : ℝ) ≤ 1-(1-t.val)*K := by
    have hx : d ≤ t.val := hat
    linarith only [hdK,mul_nonneg (sub_nonneg.mpr hx) hK.le]
  have hpost : k*D.postedObjective k t = t.val*K*(1-(1-t.val)*K) := by
    rw [postedObjective_eq,Demand.revenue,ht]
    field_simp [hk'.ne']
  obtain ⟨q,hq,hbest⟩ := postedValue_attained D k
  calc
    C ≤ (1/2)*K*(1/2) := by dsimp [K]; linarith only [le_abs_self C]
    _ ≤ t.val*K*(1-(1-t.val)*K) := mul_le_mul
      (mul_le_mul_of_nonneg_right (hd₁.le.trans hat) hK.le) htK (by norm_num) (mul_nonneg t.property.1 hK.le)
    _ = _ := hpost.symm
    _ ≤ k*postedValue D k := mul_le_mul_of_nonneg_left ((hbest t).trans_eq hq.symm) hk'.le

variable {f : ℝ → Schedule}

theorem IsModelBOptimalSelection.scaled_payoff_atTop (h : IsModelBOptimalSelection D f) :
    Tendsto (fun k => k*((f k).moments .onAllocation).payoff k) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (scaled_postedValue_atTop D)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  obtain ⟨t,ht,_⟩ := postedValue_attained D k
  apply mul_le_mul_of_nonneg_left _ hk.le
  rw [ht,postedObjective_eq,← posted_payoff D t .onAllocation]
  exact (h k hk).2 _ (posted_feasible D t)

/-- Aggregate trade tends to one, even on irregular demands with multiple global optima. -/
theorem IsModelBOptimalSelection.tradeProbability_atTop (h : IsModelBOptimalSelection D f) :
    Tendsto (fun k => (f k).tradeProbability) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let C := 4*(1-b)
    have hC : 0 < C := mul_pos (by norm_num) (sub_pos.mpr hb)
    filter_upwards [h.scaled_payoff_atTop.eventually (eventually_gt_atTop (1/C)),eventually_gt_atTop (0:ℝ)] with k hk hpos
    let hm : Feasible D (f k) := (h k hpos).1
    have hV : 0 < k*((f k).moments .onAllocation).payoff k := (one_div_pos.mpr hC).trans hk
    by_contra! hsmall
    have hu := hm.trade_payoff_bound (k := k)
    have hh := (div_lt_iff₀ hC).mp hk
    dsimp only [C] at hh
    linarith only [hu,hh,hm.tradeProbability_mem.2,
      mul_nonneg (sub_nonneg.mpr hsmall) hV.le]
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact (show Feasible D (f k) from (h k hk).1).tradeProbability_mem.2.trans_lt hb

theorem IsModelBOptimalSelection.cutoffLaw_atTop (h : IsModelBOptimalSelection D f) :
    Tendsto h.cutoffLaw atTop (𝓝 (diracCutoff ⊤)) := by
  apply tendsto_cutoffLaw_dirac_of_loss (fun t => 1-t.val) (continuous_const.sub continuous_subtype_val) ⊤
    (fun t => sub_nonneg.mpr t.property.2) (fun _ ht => Subtype.ext (sub_eq_zero.mp ht).symm)
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub h.tradeProbability_atTop
  apply (show Tendsto (fun k => 1-(f k).tradeProbability) atTop (𝓝 0) by simpa only [sub_self] using hlim).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  have hi := continuous_subtype_val.integrable_of_hasCompactSupport (μ := (h.cutoffLaw k : Measure Quantile))
    (HasCompactSupport.of_compactSpace (fun t : Quantile => t.val))
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,(h.represents hk).tradeProbability,mixture_tradeProbability]

/-- Monotonicity controls the allocation at each report by the aggregate trade deficit. -/
theorem Feasible.pointwise_trade_deficit (hm : Feasible D m) (q : Quantile) :
    (1-q.val)*(1-m.allocation q) ≤ 1-m.tradeProbability := by
  let c := 1-m.allocation q
  let g (z : ℝ) := if z < q.val then c else 0
  have hg : Integrable g quantileMeasure := (integrable_const c).indicator measurableSet_Iio
  have hb : m.tradeProbability ≤ ∫ z, g z+m.allocation q ∂quantileMeasure := by
    apply integral_mono_ae hm.allocation_integrable (hg.add (integrable_const _))
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with z hz
    by_cases h : z < q.val
    · simpa [g,c,h] using (hm.allocation_mem ⟨z,hz⟩).2
    · simpa [g,h] using hm.allocation_antitoneOn q.property hz (le_of_not_gt h)
  have he : (∫ z, g z ∂quantileMeasure) = q.val*c := integral_on_sale q c
  rw [integral_add hg (integrable_const _),integral_const,probReal_univ,one_smul,he] at hb
  dsimp [c] at hb
  linarith only [hb]

theorem IsModelBOptimalSelection.allocation_atTop (h : IsModelBOptimalSelection D f) (q : Quantile) (hq : q.val < 1) :
    Tendsto (fun k => (f k).allocation q) atTop (𝓝 1) := by
  have hc := tendsto_const_nhds (x := (1:ℝ)) |>.sub ((tendsto_const_nhds (x := (1:ℝ)) |>.sub h.tradeProbability_atTop).div_const (1-q.val))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_self,zero_div,sub_zero] using hc) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    have hb := (show Feasible D (f k) from (h k hk).1).pointwise_trade_deficit q
    have hh := (le_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith only [hb] : (1-(f k).allocation q)*(1-q.val) ≤ 1-(f k).tradeProbability)
    linarith only [hh]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact ((show Feasible D (f k) from (h k hk).1).allocation_mem q).2

end MV
