import MV.DualScore

/-! # Convexity and continuous upper bounds in Appendix E

An upper envelope for all cutoff scores gives a certified auxiliary gap.
Upper estimates at two scalar benchmarks give the quadratic interval bound
used in the paper's outer search.
-/

noncomputable section
open Set MeasureTheory

namespace MV

variable {D : Demand} {u v z : ℝ → ℝ}

theorem convex_dualPrice (D : Demand) : Convex ℝ {z | DualPrice D z} := by
  intro u hu v hv a b ha hb hab
  refine ⟨(aemeasurable_const.mul hu.measurable_ae).add (aemeasurable_const.mul hv.measurable_ae), fun q => ?_⟩
  change a*u q+b*v q ∈ Icc 0 (D.value 0)
  obtain ⟨hu₀,hu₁⟩ := hu.bounds q
  obtain ⟨hv₀,hv₁⟩ := hv.bounds q
  exact ⟨add_nonneg (mul_nonneg ha hu₀) (mul_nonneg hb hv₀),
    (add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hv₁ hb)).trans_eq
      (by rw [← add_mul,hab,one_mul])⟩

private theorem integrable_score_slice (hz : DualPrice D z) (s : ℝ) (t : Quantile) :
    Integrable (fun q => 2*(s-z q)*D.value t+(z q)^2) quantileMeasure :=
  ((((integrable_const s).sub hz.integrable.1).const_mul 2).mul_const _).add hz.integrable.2

theorem convexOn_dualBound (D : Demand) (s : ℝ) : ConvexOn ℝ {z | DualPrice D z} (dualBound D s) := by
  refine ⟨convex_dualPrice D, ?_⟩
  intro u hu v hv a b ha hb hab
  let z := a • u + b • v
  have hz : DualPrice D z := convex_dualPrice D hu hv ha hb hab
  obtain ⟨t,ht⟩ := (hz.maximum s).1
  change dualBound D s z ≤ a*dualBound D s u+b*dualBound D s v
  rw [← ht]
  have hcut : cutoffScore D s z t ≤ a*cutoffScore D s u t+b*cutoffScore D s v t := by
    unfold cutoffScore
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_score_slice hu s t).integrableOn.const_mul a) ((integrable_score_slice hv s t).integrableOn.const_mul b)]
    apply integral_mono (integrable_score_slice hz s t).integrableOn
      (((integrable_score_slice hu s t).const_mul a).add ((integrable_score_slice hv s t).const_mul b)).integrableOn
    intro q
    change 2*(s-(a*u q+b*v q))*D.value t + (a*u q+b*v q)^2 ≤ _
    have hgap : a*(2*(s-u q)*D.value t+(u q)^2)+b*(2*(s-v q)*D.value t+(v q)^2) -
        (2*(s-(a*u q+b*v q))*D.value t+(a*u q+b*v q)^2) = a*b*(u q-v q)^2 := by
      rw [show b = 1-a by linarith only [hab]]
      ring
    exact sub_nonneg.mp (hgap.ge.trans' (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)))
  exact hcut.trans (add_le_add (mul_le_mul_of_nonneg_left (hu.score_le s t) ha)
    (mul_le_mul_of_nonneg_left (hv.score_le s t) hb))

/-- Any verified upper bound over all cutoffs certifies the loss of any feasible candidate. -/
theorem auxiliary_gap_certificate {s U : ℝ} {m : Schedule} (hm : Feasible D m) (hz : DualPrice D z)
    (hU : ∀ t, cutoffScore D s z t ≤ U) :
    auxiliaryValue D s - (m.moments .onAllocation).auxiliary s ∈
      Icc 0 (U-(m.moments .onAllocation).auxiliary s) :=
  ⟨sub_nonneg.mpr (hm.auxiliary_le_value s), sub_le_sub_right ((auxiliaryValue_le_dualBound hz s).trans
    (ciSup_le hU)) _⟩

/-- The affine chord between endpoint upper bounds, less the known quadratic, bounds the outer objective. -/
theorem modelB_outer_chord_bound {lam l r θ L U : ℝ} (hlam : 0 ≤ lam) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hl : auxiliaryValue D (l+1/(2*lam)) ≤ L) (hr : auxiliaryValue D (r+1/(2*lam)) ≤ U) :
    lam*outerObjective D lam ((1-θ)*l+θ*r+1/(2*lam)) ≤
      lam*((1-θ)*L+θ*U)-lam*((1-θ)*l+θ*r)^2 := by
  let c := 1/(2*lam)
  have h₁ := sub_nonneg.mpr hθ.2
  have hc := (convexOn_auxiliaryValue D).2 (x := l+c) (mem_univ _) (y := r+c) (mem_univ _) h₁ hθ.1
    (show (1-θ)+θ=1 by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1-θ)*(l+c)+θ*(r+c) = (1-θ)*l+θ*r+c by ring] at hc
  have hh := hc.trans (add_le_add (mul_le_mul_of_nonneg_left hl h₁) (mul_le_mul_of_nonneg_left hr hθ.1))
  unfold outerObjective
  rw [add_sub_cancel_right,mul_sub]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hh hlam) _

end MV
