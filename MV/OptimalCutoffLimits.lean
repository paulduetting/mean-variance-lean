import MV.OptimalStructure
import MV.OptimalValue

/-! # Selection of the rightmost monopoly cutoff in the risk-neutral limit

A positive-risk optimum puts all its cutoffs to the right of the rightmost
monopoly quantile. Near-maximal revenue then forces weak convergence of the
whole cutoff law, even if several cutoffs maximize ordinary revenue.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

/-- The selection can choose any global optimum separately at each positive weight. -/
def IsModelBOptimalSelection (D : Demand) (m : ℝ → Schedule) : Prop :=
  ∀ k : ℝ, 0 < k → OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) k (m k)

variable {D : Demand} {m : ℝ → Schedule}

/-- The representative cutoff law, extended by the null post outside the positive parameter domain. -/
def IsModelBOptimalSelection.cutoffLaw (h : IsModelBOptimalSelection D m) (k : ℝ) : CutoffLaw :=
  if hk : 0 < k then (show Feasible D (m k) from (h k hk).1).cutoffLaw else diracCutoff ⊥

theorem IsModelBOptimalSelection.represents (h : IsModelBOptimalSelection D m) {k : ℝ} (hk : 0 < k) :
    (m k).AgreesAE (mixture D (h.cutoffLaw k)) := by
  rw [IsModelBOptimalSelection.cutoffLaw,dif_pos hk]
  exact (show Feasible D (m k) from (h k hk).1).cutoffLaw_represents

theorem IsModelBOptimalSelection.monopoly_lt_first (h : IsModelBOptimalSelection D m) {k : ℝ} (hk : 0 < k) :
    D.monopolyQuantile < firstCutoff (h.cutoffLaw k) := by
  rw [IsModelBOptimalSelection.cutoffLaw,dif_pos hk]
  obtain ⟨hs,ho⟩ := canonical_auxiliary_of_global hk (h k hk)
  exact (optimal_cutoff_structure hs ho).boundaries.1

/-- A nonnegative continuous loss with a unique zero detects weak concentration at that cutoff. -/
theorem tendsto_cutoffLaw_dirac_of_loss {ι : Type*} {l : Filter ι} {ν : ι → CutoffLaw}
    (loss : Quantile → ℝ) (hc : Continuous loss) (t : Quantile) (hn : ∀ z, 0 ≤ loss z)
    (hz : ∀ z, loss z = 0 → z = t)
    (hlim : Tendsto (fun i => ∫ z, loss z ∂(ν i : Measure Quantile)) l (𝓝 0)) :
    Tendsto ν l (𝓝 (diracCutoff t)) := by
  let E (ρ : CutoffLaw) := ∫ z, loss z ∂(ρ : Measure Quantile)
  have hE : Continuous E := ProbabilityMeasure.continuous_integral_continuousMap (⟨loss,hc⟩ : C(Quantile,ℝ))
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ρ hρ
  let L := 𝓝 ρ ⊓ Filter.map ν l
  haveI : L.NeBot := hρ
  have hzero : E ρ = 0 := tendsto_nhds_unique
    ((hE.tendsto ρ).mono_left (show L ≤ 𝓝 ρ from inf_le_left))
    ((tendsto_map' (show Tendsto (E ∘ ν) l (𝓝 0) from hlim)).mono_left inf_le_right)
  have hi := hc.integrable_of_hasCompactSupport (μ := (ρ : Measure Quantile)) (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hn) hi).mp hzero
  have hid : id =ᵐ[(ρ : Measure Quantile)] fun _ => t := hae.mono (fun z h => hz z h)
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul,diracCutoff] using Measure.map_congr hid

/-- Expected revenue converges to monopoly revenue along every selection. -/
theorem IsModelBOptimalSelection.mean_at_zero (h : IsModelBOptimalSelection D m) :
    Tendsto (fun k => ((m k).moments .onAllocation).mean) (𝓝[>] (0:ℝ)) (𝓝 (D.revenue D.monopolyQuantile)) := by
  let a := D.monopolyQuantile
  let v := ((posted D a).moments .onAllocation).variance
  have hl : Tendsto (fun k : ℝ => D.revenue a-k*v) (𝓝[>] 0) (𝓝 (D.revenue a)) := by
    have hc : Continuous (fun k : ℝ => D.revenue a-k*v) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hh := h k hk
    have hb := (hh.2 _ (posted_feasible D a)).trans ((show Feasible D (m k) from hh.1).payoff_le_mean .onAllocation hk.le)
    simpa only [Moments.payoff,posted_mean] using hb
  · filter_upwards [self_mem_nhdsWithin] with k hk
    exact (show Feasible D (m k) from (h k hk).1).mean_le_monopoly _

/-- Weak convergence to the rightmost monopoly post under arbitrary Section 2 demand. -/
theorem IsModelBOptimalSelection.cutoffLaw_at_zero (h : IsModelBOptimalSelection D m) :
    Tendsto h.cutoffLaw (𝓝[>] (0:ℝ)) (𝓝 (diracCutoff D.monopolyQuantile)) := by
  let a := D.monopolyQuantile
  let loss (t : Quantile) := D.revenue a-D.revenue t+max (a.val-t.val) 0
  have hc : Continuous loss := (continuous_const.sub D.continuousOn_revenue.restrict).add
    ((continuous_const.sub continuous_subtype_val).max continuous_const)
  have hR (t : Quantile) : 0 ≤ D.revenue a-D.revenue t := sub_nonneg.mpr (D.monopolyQuantile_spec.1 t)
  apply tendsto_cutoffLaw_dirac_of_loss loss hc a (fun t => add_nonneg (hR t) (le_max_right _ _))
  · intro t ht
    change D.revenue a-D.revenue t+max (a.val-t.val) 0=0 at ht
    have he : D.revenue a = D.revenue t := by linarith only [ht,hR t,le_max_right (a.val-t.val) 0]
    refine le_antisymm (D.monopolyQuantile_spec.2 t (fun b => (D.monopolyQuantile_spec.1 b).trans_eq he)) ?_
    change a.val ≤ t.val
    linarith only [ht,hR t,le_max_left (a.val-t.val) 0]
  · have hlim := (tendsto_const_nhds (x := D.revenue a)).sub h.mean_at_zero
    apply (show Tendsto (fun k => D.revenue a-((m k).moments .onAllocation).mean) (𝓝[>] 0) (𝓝 0) by
      simpa only [a,sub_self] using hlim).congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    let ν := h.cutoffLaw k
    have hr : Integrable (fun t : Quantile => D.revenue t) (ν : Measure Quantile) :=
      D.continuousOn_revenue.restrict.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = D.revenue a-((mixture D ν).moments .onAllocation).mean :=
        congrArg (fun z : Moments => D.revenue a-z.mean) ((h.represents hk).moments _)
      _ = ∫ t : Quantile, D.revenue a-D.revenue t ∂(ν : Measure Quantile) := by
        rw [mixture_mean,integral_sub (integrable_const _) hr,integral_const,probReal_univ,one_smul]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Quantile))] with t ht
        have hle : a.val ≤ t.val := (h.monopoly_lt_first hk).le.trans ((firstCutoff_isLeast ν).2 ht)
        simp only [loss,max_eq_right (sub_nonpos.mpr hle),add_zero]

end MV
