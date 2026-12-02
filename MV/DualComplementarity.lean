import MV.DualScore
import Mathlib.MeasureTheory.Measure.Support

/-! # Equality in the Model B dual certificate

The square gap is integrated against the buyer distribution. Continuity gives
pointwise contact on the support of the seller's cutoff law, including at its
nonatomic support points.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {m : Schedule} {z : ℝ → ℝ}

/-- The auxiliary certificate agrees with the winning price almost everywhere on trade. -/
def MatchesOnTrade (m : Schedule) (z : ℝ → ℝ) : Prop :=
  ∀ᵐ q ∂quantileMeasure, 0 < m.allocation q → z q = m.conditionalPrice q

/-- Every support point of the seller's law attains the global maximum cutoff score. -/
def CutoffsMaximize (D : Demand) (s : ℝ) (z : ℝ → ℝ) (ν : CutoffLaw) : Prop :=
  ∀ t ∈ (ν : Measure Quantile).support, cutoffScore D s z t = dualBound D s z

theorem dualFunctional_eq_auxiliary_iff (hm : Feasible D m) (hz : DualPrice D z) (s : ℝ) :
    dualFunctional m s z = (m.moments .onAllocation).auxiliary s ↔ MatchesOnTrade m z := by
  let g q := m.allocation q*(z q-m.conditionalPrice q)^2
  have hq := ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc (s := Icc (0:ℝ) 1)
  have hi : Integrable g quantileMeasure :=
    ((integrable_dualIntegrand hm hz s).sub (integrable_auxiliaryAt hm s)).congr
      (hq.mono fun q h => dualIntegrand_gap hm s z ⟨q,h⟩)
  have hn : 0 ≤ᵐ[quantileMeasure] g := hq.mono fun q h => mul_nonneg (hm.allocation_mem ⟨q,h⟩).1 (sq_nonneg _)
  rw [← sub_eq_zero, dualFunctional_gap hm hz]
  change (∫ q, g q ∂quantileMeasure) = 0 ↔ _
  rw [integral_eq_zero_iff_of_nonneg_ae hn hi]
  constructor
  · intro he
    filter_upwards [he] with q h hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hx.ne'))
  · intro he
    filter_upwards [he,hq] with q h hmem
    by_cases hx : 0 < m.allocation q
    · simp [g,h hx]
    · simp [g,le_antisymm (le_of_not_gt hx) (hm.allocation_mem ⟨q,hmem⟩).1]

theorem dualFunctional_eq_bound_iff (hz : DualPrice D z) (s : ℝ) (ν : CutoffLaw) :
    dualFunctional (mixture D ν) s z = dualBound D s z ↔ CutoffsMaximize D s z ν := by
  let M := cutoffScore D s z
  let B := dualBound D s z
  have hc : Continuous M := hz.continuous_score s
  have hi := hc.integrable_of_hasCompactSupport (μ := (ν : Measure Quantile)) (HasCompactSupport.of_compactSpace _)
  rw [dualFunctional_mixture hz]
  constructor
  · intro hv
    have hn : ∀ᵐ t ∂(ν : Measure Quantile), 0 ≤ B-M t := .of_forall fun t => sub_nonneg.mpr (hz.score_le s t)
    have he : (∫ t, B-M t ∂(ν : Measure Quantile)) = 0 := by
      rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
        show (∫ t, M t ∂(ν : Measure Quantile)) = B from hv, sub_self]
    have ha := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const _).sub hi)).mp he
    exact fun t ht => Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const)
      (ha.mono fun _ h => (sub_eq_zero.mp h).symm) ht
  · intro hall
    have he : M =ᵐ[(ν : Measure Quantile)] fun _ => B := by
      filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Quantile))] with t ht
      exact hall t ht
    simpa using integral_congr_ae he

theorem Schedule.AgreesAE.dualFunctional {n : Schedule} (h : m.AgreesAE n) (s : ℝ) (z : ℝ → ℝ) :
    MV.dualFunctional m s z = MV.dualFunctional n s z :=
  integral_congr_ae (by filter_upwards [h.payment,h.allocation] with q hp hx; simp only [dualIntegrand,hp,hx])

/-- The duality gap is the sum of the weighted price error and the average cutoff-score slack. -/
theorem primal_dual_gap (hm : Feasible D m) (ν : CutoffLaw) (hν : m.AgreesAE (mixture D ν))
    (hz : DualPrice D z) (s : ℝ) :
    dualBound D s z - (m.moments .onAllocation).auxiliary s =
      (∫ q, m.allocation q*(z q-m.conditionalPrice q)^2 ∂quantileMeasure) +
      ∫ t, dualBound D s z-cutoffScore D s z t ∂(ν : Measure Quantile) := by
  have hi := (hz.continuous_score s).integrable_of_hasCompactSupport (μ := (ν : Measure Quantile))
    (HasCompactSupport.of_compactSpace _)
  rw [← dualFunctional_gap hm hz, integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    ← dualFunctional_mixture hz, ← hν.dualFunctional]
  ring

/-- An arbitrary representing law may be used, including when an allocation tie was resolved differently. -/
theorem primal_dual_value_eq_iff (hm : Feasible D m) (ν : CutoffLaw) (hν : m.AgreesAE (mixture D ν))
    (hz : DualPrice D z) (s : ℝ) :
    (m.moments .onAllocation).auxiliary s = dualBound D s z ↔
      MatchesOnTrade m z ∧ CutoffsMaximize D s z ν := by
  have he := hν.dualFunctional s z
  have hlo := hm.auxiliary_le_dualFunctional hz s
  have hhi := dualFunctional_mixture_le hz s ν
  rw [← dualFunctional_eq_auxiliary_iff hm hz s, ← dualFunctional_eq_bound_iff hz s ν]
  constructor
  · intro h
    exact ⟨by linarith only [he,hlo,hhi,h], by linarith only [he,hlo,hhi,h]⟩
  · rintro ⟨ha,hb⟩
    exact ha.symm.trans (he.trans hb)

end MV
