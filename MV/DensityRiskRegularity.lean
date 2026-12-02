import MV.ReciprocalCurvature
import MV.ValuationDistribution

/-! # Tail risk regularity below the monopoly reserve in valuation coordinates -/

noncomputable section
open Set Filter Topology

namespace MV.ValuationDistribution
variable (G : ValuationDistribution)

private theorem interior_value {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : G.demand.value q ∈ Ioo 0 G.top :=
  ⟨G.demand.value_pos_interior hq,
    (G.demand.strictAntiOn (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hq) hq.1).trans_eq G.demand_top⟩

private theorem value_density_derivative {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt G.demand.value (-(deriv G.F (G.demand.value q))⁻¹) q := by
  have hi : 1-q ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [hq.1,hq.2]
  simpa only [id_eq,mul_neg_one] using (G.hasDerivAt_inverseCdf hi).comp q ((hasDerivAt_id q).const_sub 1)

private theorem kappa_eq_density {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    G.demand.kappa q = -G.demand.value q * deriv G.F (G.demand.value q) := by
  rw [Demand.kappa,(G.value_density_derivative hq).deriv]
  simp [div_eq_mul_inv]

/-- In terms of the density f and interior value v, the quantile curvature is 2 + v f'(v)/f(v). -/
theorem risk_curvature_density {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    1 + deriv G.demand.kappa q =
      2 + G.demand.value q * deriv (deriv G.F) (G.demand.value q) / deriv G.F (G.demand.value q) := by
  have he : G.demand.kappa =ᶠ[𝓝 q] (fun t => -G.demand.value t * deriv G.F (G.demand.value t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
    exact G.kappa_eq_density ht
  have hf : ContDiffOn ℝ 1 (deriv G.F) (Ioo 0 G.top) := G.smoothOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd := (hf.contDiffAt (isOpen_Ioo.mem_nhds (G.interior_value hq))).differentiableAt (by norm_num)
  have hv := G.value_density_derivative hq
  have h := (hv.neg.mul (hd.hasDerivAt.comp q hv)).congr_of_eventuallyEq he
  rw [h.deriv]
  simp only [Pi.neg_apply,Function.comp_apply,neg_neg]
  field_simp [(G.density_pos _ (G.interior_value hq)).ne']
  ring

private theorem curvature_nonneg_iff_density {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    0 ≤ 1+deriv G.demand.kappa q ↔
      -2*deriv G.F (G.demand.value q)/G.demand.value q ≤ deriv (deriv G.F) (G.demand.value q) := by
  have hf := G.density_pos _ (G.interior_value hq)
  rw [G.risk_curvature_density hq,← neg_le_iff_add_nonneg',le_div_iff₀ hf,
    div_le_iff₀ (G.demand.value_pos_interior hq),mul_comm (G.demand.value q)]

/-- The price interval includes the monopoly reserve and ranges down to arbitrarily small positive values. -/
theorem tailRiskRegular_iff_density :
    G.demand.TailRiskRegular ↔ ∀ v ∈ Ioc 0 (G.demand.value G.demand.monopolyQuantile),
      -2*deriv G.F v/v ≤ deriv (deriv G.F) v := by
  let D := G.demand
  constructor
  · intro h v hv
    have hm := G.interior_value D.monopolyQuantile_mem_Ioo
    have hvi : v ∈ Icc 0 G.top := ⟨hv.1.le,(hv.2.trans_lt hm.2).le⟩
    have hpos : 0 < G.F v := G.F_zero ▸ G.cdf_strictMonoOn (left_mem_Icc.mpr G.top_pos.le) hvi hv.1
    have hbound := (G.cdf_mono hv.2).trans_eq (G.cdf_demand_value D.monopolyQuantile)
    have hq : 1-G.F v ∈ Ico D.monopolyQuantile.val 1 := ⟨by linarith only [hbound],by linarith only [hpos]⟩
    have hd := (G.curvature_nonneg_iff_density (D.tail_subset_interior hq)).mp (h _ hq)
    rwa [G.value_upperQuantile hvi] at hd
  · intro h q hq
    have hi := D.tail_subset_interior hq
    exact (G.curvature_nonneg_iff_density hi).mpr (h _ ⟨D.value_pos_interior hi,
      D.strictAntiOn.antitoneOn D.monopolyQuantile.property (Ioo_subset_Icc_self hi) hq.1⟩)

end MV.ValuationDistribution
