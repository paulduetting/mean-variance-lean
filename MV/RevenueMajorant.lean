import MV.PostedOptimality

/-! # The least concave majorant of the revenue curve on the unit interval -/

noncomputable section

open Set

namespace MV

/-- Both concavity and the upper bound are imposed on the entire unit interval. -/
def Demand.IsRevenueMajorant (D : Demand) (g : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Icc 0 1) g ∧ ∀ x ∈ Icc (0 : ℝ) 1, D.revenue x ≤ g x

/-- Pointwise infimum of all concave majorants. Only its restriction to `[0,1]` is used. -/
def Demand.revenueMajorant (D : Demand) (x : ℝ) : ℝ :=
  sInf ((fun g : ℝ → ℝ => g x) '' {g | D.IsRevenueMajorant g})

private theorem Demand.majorant_family_nonempty (D : Demand) (x : ℝ) :
    ((fun g : ℝ → ℝ => g x) '' {g | D.IsRevenueMajorant g}).Nonempty := by
  use D.revenue D.monopolyQuantile, fun _ => D.revenue D.monopolyQuantile
  exact ⟨⟨concaveOn_const _ (convex_Icc _ _), fun q hq => D.monopolyQuantile_spec.1 ⟨q, hq⟩⟩, rfl⟩

theorem Demand.revenue_le_majorant (D : Demand) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    D.revenue x ≤ D.revenueMajorant x := by
  apply le_csInf (D.majorant_family_nonempty x)
  rintro _ ⟨g, hg, rfl⟩
  exact hg.2 x hx

theorem Demand.revenueMajorant_le (D : Demand) {g : ℝ → ℝ} (hg : D.IsRevenueMajorant g)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : D.revenueMajorant x ≤ g x := by
  refine csInf_le ⟨D.revenue x, ?_⟩ ⟨g, hg, rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hf.2 x hx

theorem Demand.revenueMajorant_isMajorant (D : Demand) : D.IsRevenueMajorant D.revenueMajorant := by
  refine ⟨⟨convex_Icc _ _, ?_⟩, fun _ hx => D.revenue_le_majorant hx⟩
  intro x hx y hy a b ha hb hab
  apply le_csInf (D.majorant_family_nonempty _)
  rintro _ ⟨g, hg, rfl⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left (D.revenueMajorant_le hg hx) ha)
    (mul_le_mul_of_nonneg_left (D.revenueMajorant_le hg hy) hb)).trans (hg.1.2 hx hy ha hb hab)

private theorem revenue_antitoneOn_tail (D : Demand) (hc : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue) :
    AntitoneOn D.revenue (Icc D.monopolyQuantile.1 1) := by
  let r := D.monopolyQuantile
  intro x hx y hy hxy
  have hmax (z : ℝ) (hz : z ∈ Icc r.1 1) := D.monopolyQuantile_spec.1 ⟨z, r.property.1.trans hz.1, hz.2⟩
  rcases hx.1.eq_or_lt with he | hrx
  · exact he ▸ hmax y hy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hsl := hc.slope_anti_adjacent (left_mem_Icc.mpr r.property.2) hy hrx hxy
  have hn : (D.revenue y - D.revenue x) / (y-x) ≤ 0 := hsl.trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax x hx)) (sub_nonneg.mpr hrx.le))
  exact sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr hxy)).mp hn)

/-- Extending the concave tail by constant monopoly revenue gives a global concave majorant. -/
theorem constant_extension_isMajorant (D : Demand) (hc : ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue) :
    D.IsRevenueMajorant (fun x => D.revenue (max D.monopolyQuantile.1 x)) := by
  let r := D.monopolyQuantile
  have toTail {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : max r.1 x ∈ Icc r.1 1 :=
    ⟨le_max_left _ _, max_le r.property.2 hx.2⟩
  constructor
  · refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hc.2 (toTail hx) (toTail hy) ha hb hab
    apply h.trans
    apply revenue_antitoneOn_tail D hc (toTail ((convex_Icc (0 : ℝ) 1) hx hy ha hb hab))
      (hc.1 (toTail hx) (toTail hy) ha hb hab)
    apply max_le
    · calc r.1 = a * r.1 + b * r.1 := by rw [← add_mul, hab, one_mul]
           _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
             (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  · intro x hx
    change D.revenue x ≤ D.revenue (max r.1 x)
    rcases le_total x r.1 with h | h
    · rw [max_eq_left h]
      exact D.monopolyQuantile_spec.1 ⟨x, hx⟩
    · rw [max_eq_right h]

/-- The second and third conditions of Theorem 5. -/
theorem tail_concave_iff_majorant_agrees (D : Demand) :
    ConcaveOn ℝ (Icc D.monopolyQuantile.1 1) D.revenue ↔
      EqOn D.revenueMajorant D.revenue (Icc D.monopolyQuantile.1 1) := by
  have hsub := Icc_subset_Icc_left (b := (1 : ℝ)) D.monopolyQuantile.property.1
  constructor
  · intro hc x hx
    refine le_antisymm ?_ (D.revenue_le_majorant (hsub hx))
    simpa only [max_eq_right hx.1] using D.revenueMajorant_le (constant_extension_isMajorant D hc) (hsub hx)
  · intro he
    exact (D.revenueMajorant_isMajorant.1.subset hsub (convex_Icc _ _)).congr he

end MV
