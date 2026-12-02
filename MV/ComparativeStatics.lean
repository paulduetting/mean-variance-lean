import MV.Primitives
import Mathlib.Tactic.Linarith

/-! # Proposition 1: comparisons between two optimizers -/

noncomputable section

open Set

namespace MV

def OptimalAt {α : Type*} (feasible : Set α) (moments : α → Moments) (lam : ℝ) (a : α) : Prop :=
  a ∈ feasible ∧ ∀ b ∈ feasible, (moments b).payoff lam ≤ (moments a).payoff lam

/-- The argument applies to every choice of maximizers, including ties at zero risk weight. -/
theorem optimizer_tradeoff {α : Type*} {feasible : Set α} {moments : α → Moments}
    {lam₁ lam₂ : ℝ} {a b : α} (hpos : 0 ≤ lam₁) (hstrict : lam₁ < lam₂)
    (ha : OptimalAt feasible moments lam₁ a) (hb : OptimalAt feasible moments lam₂ b) :
    (moments b).variance ≤ (moments a).variance ∧
    lam₁ * ((moments a).variance - (moments b).variance) ≤ (moments a).mean - (moments b).mean ∧
    (moments a).mean - (moments b).mean ≤ lam₂ * ((moments a).variance - (moments b).variance) ∧
    (moments b).mean ≤ (moments a).mean := by
  have h₁ := ha.2 b hb.1
  have h₂ := hb.2 a ha.1
  unfold Moments.payoff at h₁ h₂
  have hd : (moments b).variance ≤ (moments a).variance := by
    by_contra! h
    nlinarith only [h₁, h₂, mul_pos (sub_pos.mpr hstrict) (sub_pos.mpr h)]
  have hlo : lam₁ * ((moments a).variance - (moments b).variance) ≤
      (moments a).mean - (moments b).mean := by linarith only [h₁]
  have hup : (moments a).mean - (moments b).mean ≤
      lam₂ * ((moments a).variance - (moments b).variance) := by linarith only [h₂]
  exact ⟨hd, hlo, hup, sub_nonneg.mp ((mul_nonneg hpos (sub_nonneg.mpr hd)).trans hlo)⟩

/-- Specialization to the feasible schedules and realized moments of either manuscript model. -/
theorem schedule_tradeoff (D : Demand) (rule : PayRule) {lam₁ lam₂ : ℝ} {a b : Schedule}
    (hpos : 0 ≤ lam₁) (hstrict : lam₁ < lam₂)
    (ha : OptimalAt {m | Feasible D m} (fun m => m.moments rule) lam₁ a)
    (hb : OptimalAt {m | Feasible D m} (fun m => m.moments rule) lam₂ b) :
    (b.moments rule).variance ≤ (a.moments rule).variance ∧
    lam₁ * ((a.moments rule).variance - (b.moments rule).variance) ≤
      (a.moments rule).mean - (b.moments rule).mean ∧
    (a.moments rule).mean - (b.moments rule).mean ≤
      lam₂ * ((a.moments rule).variance - (b.moments rule).variance) ∧
    (b.moments rule).mean ≤ (a.moments rule).mean :=
  optimizer_tradeoff hpos hstrict ha hb

end MV
