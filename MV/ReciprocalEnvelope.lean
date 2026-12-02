import MV.TailGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-! # The anchored reciprocal-value envelope of Model A

The greatest convex minorant is constructed on the half-open interval [0,1).
Its affine extension to the left makes the derivative at zero agree with the
right derivative used in the paper. All economic statements use quantiles.
-/

noncomputable section
open Set Filter Topology

namespace MV
namespace Demand

variable (D : Demand)

/-- The anchor at zero is part of the obstacle. -/
def reciprocalObstacle (q : ℝ) : ℝ := if q = 0 then 0 else (D.value q)⁻¹

def initialSlope : ℝ := (D.revenue D.monopolyQuantile)⁻¹

def IsReciprocalMinorant (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Ico 0 1) f ∧ ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ D.reciprocalObstacle x

def reciprocalEnvelope (x : ℝ) : ℝ :=
  if x < 0 then D.initialSlope * x
  else sSup ((fun f : ℝ → ℝ => f x) '' {f | D.IsReciprocalMinorant f})

def envelopeSlope (x : ℝ) : ℝ := deriv D.reciprocalEnvelope x

theorem monopolyRevenue_pos : 0 < D.revenue D.monopolyQuantile := by
  let b : Quantile := ⟨1/2, by constructor <;> norm_num⟩
  exact (mul_pos (show 0 < b.val by norm_num [b])
    (D.value_pos_of_lt_one (q := b) (by norm_num [b]))).trans_le (D.monopolyQuantile_spec.1 b)

theorem monopolyQuantile_mem_Ioo : D.monopolyQuantile.val ∈ Ioo (0:ℝ) 1 := by
  have hp := D.monopolyRevenue_pos
  change 0 < D.monopolyQuantile.val * D.value D.monopolyQuantile at hp
  refine ⟨lt_of_le_of_ne D.monopolyQuantile.property.1 ?_,lt_of_le_of_ne D.monopolyQuantile.property.2 ?_⟩
  · intro e
    rw [← e,zero_mul] at hp
    exact hp.false
  · intro e
    rw [e,D.bottom,mul_zero] at hp
    exact hp.false

theorem initialSlope_pos : 0 < D.initialSlope := inv_pos.mpr D.monopolyRevenue_pos

theorem reciprocalObstacle_nonneg {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ D.reciprocalObstacle x := by
  simp only [reciprocalObstacle]
  split
  · exact le_rfl
  · exact (inv_pos.mpr (D.value_pos_of_lt_one (q := ⟨x,hx.1,hx.2.le⟩) hx.2)).le

theorem affine_convexOn (s : Set ℝ) (hs : Convex ℝ s) (m b : ℝ) :
    ConvexOn ℝ s (fun x : ℝ => m*x+b) := by
  refine ⟨hs,fun x _ y _ a b' _ _ hab => ?_⟩
  simp only [smul_eq_mul]
  linear_combination -b * hab

theorem initialLine_minorant : D.IsReciprocalMinorant (fun x => D.initialSlope*x) := by
  refine ⟨by simpa using affine_convexOn (Ico 0 1) (convex_Ico _ _) D.initialSlope 0, ?_⟩
  intro x hx
  by_cases e : x = 0
  · simp [e,reciprocalObstacle]
  let t : Quantile := ⟨x,hx.1,hx.2.le⟩
  have hv := D.value_pos_of_lt_one (q := t) hx.2
  simp only [reciprocalObstacle,if_neg e,initialSlope]
  rw [← one_div (D.value x),le_div_iff₀ hv,inv_mul_eq_div,div_mul_eq_mul_div,div_le_one D.monopolyRevenue_pos]
  exact D.monopolyQuantile_spec.1 t

theorem minorant_le_envelope {g : ℝ → ℝ} (hg : D.IsReciprocalMinorant g)
    {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : g x ≤ D.reciprocalEnvelope x := by
  rw [reciprocalEnvelope,if_neg hx.1.not_gt]
  refine le_csSup ⟨D.reciprocalObstacle x,?_⟩ ⟨g,hg,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  exact hf.2 x hx

theorem reciprocalEnvelope_isMinorant : D.IsReciprocalMinorant D.reciprocalEnvelope := by
  constructor
  · refine ⟨convex_Ico _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have hz := (convex_Ico (0:ℝ) 1) hx hy ha hb hab
    rw [reciprocalEnvelope,if_neg hz.1.not_gt]
    refine csSup_le ⟨_,_,D.initialLine_minorant,rfl⟩ ?_
    rintro _ ⟨g,hg,rfl⟩
    exact (hg.1.2 hx hy ha hb hab).trans (add_le_add
      (mul_le_mul_of_nonneg_left (D.minorant_le_envelope hg hx) ha)
      (mul_le_mul_of_nonneg_left (D.minorant_le_envelope hg hy) hb))
  · intro x hx
    rw [reciprocalEnvelope,if_neg hx.1.not_gt]
    refine csSup_le ⟨_,_,D.initialLine_minorant,rfl⟩ ?_
    rintro _ ⟨f,hf,rfl⟩
    exact hf.2 x hx

theorem initialLine_le {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    D.initialSlope*x ≤ D.reciprocalEnvelope x := D.minorant_le_envelope D.initialLine_minorant hx

theorem reciprocalEnvelope_zero : D.reciprocalEnvelope 0 = 0 := by
  have hz : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  exact le_antisymm (by simpa [reciprocalObstacle] using D.reciprocalEnvelope_isMinorant.2 0 hz)
    (by simpa using D.initialLine_le hz)

theorem reciprocalEnvelope_monopoly : D.reciprocalEnvelope D.monopolyQuantile =
    D.initialSlope*D.monopolyQuantile.val := by
  have ha := D.monopolyQuantile_mem_Ioo
  refine le_antisymm ((D.reciprocalEnvelope_isMinorant.2 _ ⟨ha.1.le,ha.2⟩).trans_eq ?_)
    (D.initialLine_le ⟨ha.1.le,ha.2⟩)
  simp [reciprocalObstacle,initialSlope,revenue,mul_inv_rev,ha.1.ne']

theorem reciprocalEnvelope_initial {x : ℝ} (hx : x ≤ D.monopolyQuantile.val) :
    D.reciprocalEnvelope x = D.initialSlope*x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [reciprocalEnvelope,h]
  · simp [D.reciprocalEnvelope_zero]
  rcases hx.lt_or_eq with hxa | rfl
  · have ha := D.monopolyQuantile_mem_Ioo
    have hsec := D.reciprocalEnvelope_isMinorant.1.secant_mono_aux1
      (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩) ⟨ha.1.le,ha.2⟩ h hxa
    rw [D.reciprocalEnvelope_zero,D.reciprocalEnvelope_monopoly] at hsec
    refine le_antisymm ?_ (D.initialLine_le ⟨h.le,hxa.trans ha.2⟩)
    apply le_of_mul_le_mul_left (a := D.monopolyQuantile.val) _ ha.1
    linarith only [hsec]
  · exact D.reciprocalEnvelope_monopoly

theorem reciprocalObstacle_smooth : ContDiffOn ℝ 2 D.reciprocalObstacle (Ioo 0 1) := by
  apply (D.smoothOn.inv (fun x hx => (D.value_pos_of_lt_one (q := ⟨x,hx.1.le,hx.2.le⟩) hx.2).ne')).congr
  intro x hx
  simp [reciprocalObstacle,hx.1.ne']

theorem reciprocalEnvelope_continuousInterior : ContinuousOn D.reciprocalEnvelope (Ioo 0 1) :=
  (D.reciprocalEnvelope_isMinorant.1.subset (fun _ h => ⟨h.1.le,h.2⟩) (convex_Ioo _ _)).continuousOn isOpen_Ioo

theorem reciprocalObstacle_at_one : Tendsto D.reciprocalObstacle (𝓝[<] (1:ℝ)) atTop := by
  have hmem : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hv : Tendsto D.value (𝓝[<] (1:ℝ)) (𝓝 0) := by
    rw [← D.bottom]
    exact (D.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_le_iff.mpr (hmem.mono fun _ hx => Ioo_subset_Icc_self hx))
  have hp : Tendsto D.value (𝓝[<] (1:ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hv,hmem.mono fun x hx => D.value_pos_of_lt_one (q := ⟨x,hx.1.le,hx.2.le⟩) hx.2⟩
  apply (tendsto_inv_nhdsGT_zero.comp hp).congr'
  filter_upwards [hmem] with x hx
  simp [reciprocalObstacle,hx.1.ne']

/-- Affine minorants with arbitrarily large terminal value force endpoint blow-up. -/
theorem reciprocalEnvelope_at_one : Tendsto D.reciprocalEnvelope (𝓝[<] (1:ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro M
  let B := max M 0+1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  obtain ⟨d,hd,hbound⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (D.reciprocalObstacle_at_one.eventually (eventually_ge_atTop B))
  let m := B/(1-d)
  let f (x : ℝ) := m*x-m*d
  have hm : 0 < m := div_pos hB (sub_pos.mpr hd)
  have he : m*(1-d)=B := div_mul_cancel₀ _ (sub_ne_zero.mpr hd.ne')
  have hf : D.IsReciprocalMinorant f := by
    refine ⟨by simpa [f,sub_eq_add_neg] using affine_convexOn (Ico 0 1) (convex_Ico _ _) m (-(m*d)),?_⟩
    intro x hx
    rcases le_or_gt x d with hx' | hx'
    · exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hx' hm.le)).trans (D.reciprocalObstacle_nonneg hx)
    · apply le_trans _ (hbound ⟨hx',hx.2⟩)
      dsimp [f]
      linarith only [he,mul_le_mul_of_nonneg_left hx.2.le hm.le]
  have hlim : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 B) := by
    have hc : Continuous f := by dsimp [f]; fun_prop
    have h1 : f 1=B := by dsimp [f]; linarith only [he]
    simpa only [h1] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  filter_upwards [hlim.eventually (Ioi_mem_nhds (show M<B by dsimp [B]; linarith only [le_max_left M 0])),
    Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hM hx
  exact le_trans (le_of_lt hM) (D.minorant_le_envelope hf ⟨hx.1.le,hx.2⟩)

end Demand
end MV
