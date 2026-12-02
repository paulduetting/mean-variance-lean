import MV.ModelBExistence
import MV.RiskNeutral

/-! # The attained scalar value formula in Theorem 2

Completing the square selects the benchmark `s = μ + 1/(2λ)` of a global
optimizer. Conversely, every auxiliary optimizer at every maximizing
benchmark is globally optimal and satisfies the same consistency equation.
The value and optimal-pair results allow ties in the auxiliary problem.
-/

noncomputable section

open Set MeasureTheory

namespace MV

def Moments.auxiliary (z : Moments) (s : ℝ) : ℝ := 2*s*z.mean - z.second

def IsAuxiliaryOptimal (D : Demand) (s : ℝ) (m : Schedule) : Prop :=
  Feasible D m ∧ ∀ n : Schedule, Feasible D n →
    (n.moments .onAllocation).auxiliary s ≤ (m.moments .onAllocation).auxiliary s

def auxiliaryValue (D : Demand) (s : ℝ) : ℝ :=
  ⨆ m : {n : Schedule // Feasible D n}, (m.val.moments .onAllocation).auxiliary s

def outerInterval (D : Demand) (lam : ℝ) : Set ℝ :=
  Icc (1/(2*lam)) (1/(2*lam)+D.revenue D.monopolyQuantile)

def outerObjective (D : Demand) (lam s : ℝ) : ℝ := auxiliaryValue D s - (s-1/(2*lam))^2

theorem auxiliary_optimizer_exists (D : Demand) (s : ℝ) : ∃ m, IsAuxiliaryOptimal D s m := by
  obtain ⟨m, hm, hh⟩ := contingent_optimizer_exists D (fun x => 2*s*x)
    (continuous_const.mul continuous_id) 1 zero_le_one
  exact ⟨m, hm, fun n hn => by simpa [Moments.auxiliary] using hh n hn⟩

private theorem feasible_iSup_eq {D : Demand} {score : Schedule → ℝ} {m : Schedule}
    (hm : Feasible D m) (h : ∀ n, Feasible D n → score n ≤ score m) :
    (⨆ n : {n : Schedule // Feasible D n}, score n.val) = score m := by
  letI : Nonempty {n : Schedule // Feasible D n} := ⟨⟨m,hm⟩⟩
  have hbd : BddAbove (range fun n : {n : Schedule // Feasible D n} => score n.val) := by
    refine ⟨score m, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact h n.val n.property
  exact le_antisymm (ciSup_le fun n => h n.val n.property) (le_ciSup hbd ⟨m,hm⟩)

theorem IsAuxiliaryOptimal.value_eq {D : Demand} {s : ℝ} {m : Schedule} (h : IsAuxiliaryOptimal D s m) :
    auxiliaryValue D s = (m.moments .onAllocation).auxiliary s := feasible_iSup_eq h.1 h.2

theorem Feasible.auxiliary_le_value {D : Demand} {m : Schedule} (hm : Feasible D m) (s : ℝ) :
    (m.moments .onAllocation).auxiliary s ≤ auxiliaryValue D s := by
  obtain ⟨n,hn⟩ := auxiliary_optimizer_exists D s
  exact (hn.2 m hm).trans_eq hn.value_eq.symm

theorem optimalValue_eq_of_optimal {D : Demand} {rule : PayRule} {lam : ℝ} {m : Schedule}
    (h : OptimalAt {n | Feasible D n} (fun n => n.moments rule) lam m) :
    optimalValue D rule lam = (m.moments rule).payoff lam := feasible_iSup_eq h.1 h.2

theorem optimal_schedule_exists (D : Demand) (rule : PayRule) {lam : ℝ} (hl : 0 ≤ lam) :
    ∃ m : Schedule, OptimalAt {n | Feasible D n} (fun n => n.moments rule) lam m := by
  cases rule with
  | unconditional => exact modelA_optimizer_exists D lam
  | onAllocation => exact modelB_optimizer_exists D hl

theorem Feasible.payoff_le_value {D : Demand} {m : Schedule} (hm : Feasible D m) (rule : PayRule) {lam : ℝ} (hl : 0 ≤ lam) :
    (m.moments rule).payoff lam ≤ optimalValue D rule lam := by
  obtain ⟨n, hn⟩ := optimal_schedule_exists D rule hl
  exact (hn.2 m hm).trans_eq (optimalValue_eq_of_optimal hn).symm

/-- The exact square identity (B:square). -/
theorem Moments.scalar_square (z : Moments) {lam : ℝ} (hl : 0 < lam) (s : ℝ) :
    z.payoff lam - lam*(z.auxiliary s - (s-1/(2*lam))^2) = lam*(s-1/(2*lam)-z.mean)^2 := by
  have hc : 2*lam*(1/(2*lam)) = 1 := by field_simp
  unfold Moments.payoff Moments.variance Moments.auxiliary
  linarith only [congrArg (· * z.mean) hc]

private theorem scaled_auxiliary_le (z : Moments) {lam : ℝ} (hl : 0 < lam) (s : ℝ) :
    lam*(z.auxiliary s - (s-1/(2*lam))^2) ≤ z.payoff lam :=
  sub_nonneg.mp ((z.scalar_square hl s).ge.trans' (mul_nonneg hl.le (sq_nonneg _)))

private theorem scale_at_mean (z : Moments) {lam : ℝ} (hl : 0 < lam) :
    z.payoff lam = lam*(z.auxiliary (1/(2*lam)+z.mean) - (1/(2*lam)+z.mean-1/(2*lam))^2) := by
  apply sub_eq_zero.mp
  rw [z.scalar_square hl]
  ring

theorem Feasible.mean_nonneg {D : Demand} {m : Schedule} (hm : Feasible D m) (rule : PayRule) :
    0 ≤ (m.moments rule).mean := integral_nonneg_of_ae
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun q hq => hm.payment_nonneg ⟨q,hq⟩)

theorem Feasible.benchmark_mem_outerInterval {D : Demand} {m : Schedule} (hm : Feasible D m) (lam : ℝ) :
    1/(2*lam)+(m.moments .onAllocation).mean ∈ outerInterval D lam :=
  ⟨le_add_of_nonneg_right (hm.mean_nonneg _), add_le_add_right (hm.mean_le_monopoly _) _⟩

theorem scaled_outer_le_value (D : Demand) {lam : ℝ} (hl : 0 < lam) (s : ℝ) :
    lam*outerObjective D lam s ≤ optimalValue D .onAllocation lam := by
  obtain ⟨m, hm⟩ := auxiliary_optimizer_exists D s
  rw [outerObjective, hm.value_eq]
  exact (scaled_auxiliary_le _ hl s).trans (hm.1.payoff_le_value .onAllocation hl.le)

theorem optimal_at_own_benchmark {D : Demand} {lam : ℝ} (hl : 0 < lam) {m : Schedule}
    (ho : OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m) :
    IsAuxiliaryOptimal D (1/(2*lam)+(m.moments .onAllocation).mean) m := by
  refine ⟨ho.1, fun n hn => ?_⟩
  let s := 1/(2*lam)+(m.moments .onAllocation).mean
  have h := (scaled_auxiliary_le (n.moments .onAllocation) hl s).trans ((ho.2 n hn).trans_eq (scale_at_mean _ hl))
  exact (sub_le_sub_iff_right _).mp ((mul_le_mul_iff_right₀ hl).mp h)

/-- An attained maximum in (B:outer), with a benchmark in the manuscript's exact closed interval. -/
theorem scalar_reduction_attained (D : Demand) {lam : ℝ} (hl : 0 < lam) :
    ∃ s ∈ outerInterval D lam, IsMaxOn (outerObjective D lam) (outerInterval D lam) s ∧
      optimalValue D .onAllocation lam = lam*outerObjective D lam s := by
  obtain ⟨m, hm⟩ := modelB_optimizer_exists D hl.le
  let s := 1/(2*lam)+(m.moments .onAllocation).mean
  have haux := optimal_at_own_benchmark hl hm
  have he : optimalValue D .onAllocation lam = lam*outerObjective D lam s := by
    rw [optimalValue_eq_of_optimal hm, outerObjective, show auxiliaryValue D s = _ from haux.value_eq]
    exact scale_at_mean _ hl
  refine ⟨s, (show Feasible D m from hm.1).benchmark_mem_outerInterval _, fun t _ => ?_, he⟩
  exact (mul_le_mul_iff_right₀ hl).mp ((scaled_outer_le_value D hl t).trans_eq he)

/-- An arbitrary maximizing scalar and an arbitrary one of its auxiliary optimizers satisfy (B:fixedpoint). -/
theorem global_and_consistent_of_outer {D : Demand} {lam : ℝ} (hl : 0 < lam) {s : ℝ}
    (hmax : IsMaxOn (outerObjective D lam) (outerInterval D lam) s) {m : Schedule} (hm : IsAuxiliaryOptimal D s m) :
    OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m ∧ s = 1/(2*lam)+(m.moments .onAllocation).mean := by
  obtain ⟨t, ht, _, he⟩ := scalar_reduction_attained D hl
  have hlow : optimalValue D .onAllocation lam ≤ lam*outerObjective D lam s :=
    he ▸ mul_le_mul_of_nonneg_left (hmax ht) hl.le
  rw [outerObjective, hm.value_eq] at hlow
  have hscale := scaled_auxiliary_le (m.moments .onAllocation) hl s
  have hval := hm.1.payoff_le_value .onAllocation hl.le
  refine ⟨⟨hm.1, fun n hn => ((show Feasible D n from hn).payoff_le_value .onAllocation hl.le).trans (hlow.trans hscale)⟩, ?_⟩
  have heq := le_antisymm (hval.trans hlow) hscale
  have hzero := (sub_eq_zero.mpr heq).symm.trans ((m.moments .onAllocation).scalar_square hl s)
  have hz := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero.symm).resolve_left hl.ne')
  linarith only [hz]

/-- The optimizer equivalence in Theorem 2. -/
theorem modelB_optimal_iff_auxiliary_at_outer (D : Demand) {lam : ℝ} (hl : 0 < lam) (m : Schedule) :
    OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m ↔
      ∃ s ∈ outerInterval D lam, IsMaxOn (outerObjective D lam) (outerInterval D lam) s ∧ IsAuxiliaryOptimal D s m := by
  constructor
  · intro hm
    let s := 1/(2*lam)+(m.moments .onAllocation).mean
    have ha := optimal_at_own_benchmark hl hm
    refine ⟨s, (show Feasible D m from hm.1).benchmark_mem_outerInterval _, fun t _ => ?_, ha⟩
    apply (mul_le_mul_iff_right₀ hl).mp
    have he := (optimalValue_eq_of_optimal hm).trans (scale_at_mean _ hl)
    change lam*outerObjective D lam t ≤ lam*(auxiliaryValue D s - (s-1/(2*lam))^2)
    rw [show auxiliaryValue D s = _ from ha.value_eq]
    exact (scaled_outer_le_value D hl t).trans_eq he
  · rintro ⟨_, _, hmax, haux⟩
    exact (global_and_consistent_of_outer hl hmax haux).1

/-- All maximizing selections have nondecreasing mean revenue across distinct auxiliary benchmarks. -/
theorem auxiliary_mean_mono {D : Demand} {s t : ℝ} (hst : s < t) {m n : Schedule}
    (hm : IsAuxiliaryOptimal D s m) (hn : IsAuxiliaryOptimal D t n) :
    (m.moments .onAllocation).mean ≤ (n.moments .onAllocation).mean := by
  have h₁ := hm.2 n hn.1
  have h₂ := hn.2 m hm.1
  unfold Moments.auxiliary at h₁ h₂
  by_contra! h
  linarith only [h₁, h₂, mul_pos (sub_pos.mpr hst) (sub_pos.mpr h)]

theorem convexOn_auxiliaryValue (D : Demand) : ConvexOn ℝ univ (auxiliaryValue D) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  obtain ⟨m, hm⟩ := auxiliary_optimizer_exists D (a • s + b • t)
  rw [hm.value_eq]
  simp only [smul_eq_mul]
  calc
    _ = a*(m.moments .onAllocation).auxiliary s + b*(m.moments .onAllocation).auxiliary t := by
      unfold Moments.auxiliary
      linarith only [congrArg (· * (m.moments .onAllocation).second) hab]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hm.1.auxiliary_le_value s) ha)
      (mul_le_mul_of_nonneg_left (hm.1.auxiliary_le_value t) hb)

theorem continuous_auxiliaryValue (D : Demand) : Continuous (auxiliaryValue D) :=
  continuousOn_univ.mp (by simpa only [interior_univ] using (convexOn_auxiliaryValue D).continuousOn_interior)

/-- At any differentiability point every auxiliary optimizer has mean equal to half the derivative. -/
theorem auxiliaryValue_deriv_of_differentiable {D : Demand} {s : ℝ} {m : Schedule}
    (hm : IsAuxiliaryOptimal D s m) (hd : DifferentiableAt ℝ (auxiliaryValue D) s) :
    deriv (auxiliaryValue D) s = 2*(m.moments .onAllocation).mean := by
  let z := m.moments .onAllocation
  have hmin : IsLocalMin (fun t => auxiliaryValue D t-z.auxiliary t) s := by
    apply IsMinOn.isLocalMin (s := univ) _ Filter.univ_mem
    intro t _
    change auxiliaryValue D s-z.auxiliary s ≤ auxiliaryValue D t-z.auxiliary t
    rw [hm.value_eq, show (m.moments .onAllocation).auxiliary s = z.auxiliary s from rfl, sub_self]
    exact sub_nonneg.mpr (hm.1.auxiliary_le_value t)
  have haux : HasDerivAt z.auxiliary (2*z.mean) s := by
    convert ((((hasDerivAt_id s).const_mul 2).mul_const z.mean).sub_const z.second) using 1
    ring
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub haux))

end MV
