import MV.Representation

/-! # Boundary types and the alternative convention that awards the item on a tie -/

noncomputable section

open Set MeasureTheory

namespace MV

/-- The `q ≤ t` convention in v6, including both boundary cutoffs. -/
def postedIncludingTie (D : Demand) (t : Quantile) : Schedule where
  allocation q := if q ≤ t.1 then 1 else 0
  payment q := if q ≤ t.1 then D.value t else 0

theorem postedIncludingTie_feasible (D : Demand) (t : Quantile) : Feasible D (postedIncludingTie D t) := by
  constructor
  · intro q; by_cases h : q.1 ≤ t.1 <;> simp [postedIncludingTie, h]
  · intro q; by_cases h : q.1 ≤ t.1 <;> simp [postedIncludingTie, h, D.value_nonneg t]
  · intro q r
    by_cases hq : q.1 ≤ t.1
    · have hv := D.strictAntiOn.antitoneOn q.property t.property hq
      by_cases hr : r.1 ≤ t.1 <;> simp [Schedule.utility, postedIncludingTie, hq, hr, sub_nonneg, hv]
    · have hv := (D.strictAntiOn t.property q.property (lt_of_not_ge hq)).le
      by_cases hr : r.1 ≤ t.1 <;> simp [Schedule.utility, postedIncludingTie, hq, hr, hv]
  · intro q
    by_cases hq : q.1 ≤ t.1
    · simpa [Schedule.utility, postedIncludingTie, hq] using D.strictAntiOn.antitoneOn q.property t.property hq
    · simp [Schedule.utility, postedIncludingTie, hq]

/-- A Dirac cutoff represents the inclusive posted price a.e., even though the allocations differ at the tie. -/
theorem postedIncludingTie_representation (D : Demand) (t : Quantile) :
    (postedIncludingTie D t).AgreesAE (mixture D (diracCutoff t)) ∧
      (postedIncludingTie D t).allocation t = 1 ∧ (mixture D (diracCutoff t)).allocation t = 0 := by
  rw [mixture_dirac]
  refine ⟨⟨?_, ?_⟩, by simp [postedIncludingTie], by simp [posted]⟩ <;>
    filter_upwards [(volume.restrict (Icc (0 : ℝ) 1)).ae_ne t.1] with q hqt <;>
    simp [postedIncludingTie, posted, le_iff_lt_or_eq, hqt]

/-- The null atom never sells. The free atom sells at price zero to all strictly positive valuations. -/
theorem endpoint_atoms (D : Demand) (q : Quantile) :
    (mixture D (diracCutoff ⊥)).allocation q = 0 ∧ (mixture D (diracCutoff ⊥)).payment q = 0 ∧
    (mixture D (diracCutoff ⊤)).payment q = 0 ∧
    (q < ⊤ → (mixture D (diracCutoff ⊤)).allocation q = 1) := by
  simp only [mixture_dirac, posted]
  change (if q.1 < 0 then (1 : ℝ) else 0) = 0 ∧ (if q.1 < 0 then D.value 0 else 0) = 0 ∧
    (if q.1 < 1 then D.value 1 else 0) = 0 ∧ (q.1 < 1 → (if q.1 < 1 then (1 : ℝ) else 0) = 1)
  simp [not_lt_of_ge q.property.1, D.bottom]

end MV
