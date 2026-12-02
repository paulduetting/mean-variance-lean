import MV.ValuationDistribution
import MV.Cutoffs
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Finite grids and the inverse-demand modulus in Theorem 6 -/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

/-- Both endpoints belong to the grid, including when the interval is a singleton. -/
structure IntervalGrid (R : ℝ) where
  nodes : Finset ℝ
  left : 0 ∈ nodes
  right : R ∈ nodes
  bounds : ∀ p ∈ nodes, p ∈ Icc 0 R

namespace IntervalGrid

variable {R : ℝ} (G : IntervalGrid R)

private def widths : Finset ℝ := by
  classical
  exact ((G.nodes ×ˢ G.nodes).filter (fun p => p.1 ≤ p.2 ∧
    ∀ c ∈ G.nodes, ¬ (p.1 < c ∧ c < p.2))).image (fun p => p.2-p.1)

private theorem width_mem {a b : ℝ} (ha : a ∈ G.nodes) (hb : b ∈ G.nodes) (hle : a ≤ b)
    (hgap : ∀ c ∈ G.nodes, ¬(a<c ∧ c<b)) : b-a ∈ G.widths := by
  classical
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hle,hgap⟩,rfl⟩

private theorem zero_width : 0 ∈ G.widths := by
  simpa using G.width_mem G.left G.left le_rfl (fun _ _ h => (lt_asymm h.1 h.2))

/-- Maximum adjacent spacing. -/
def mesh : ℝ := G.widths.max' ⟨0,G.zero_width⟩

theorem mesh_nonneg : 0 ≤ G.mesh := Finset.le_max' _ _ G.zero_width

def upper (q : Icc (0:ℝ) R) : ℝ :=
  (G.nodes.filter (q.val ≤ ·)).min' ⟨R,Finset.mem_filter.mpr ⟨G.right,q.property.2⟩⟩

def lower (q : Icc (0:ℝ) R) : ℝ :=
  (G.nodes.filter (· ≤ q.val)).max' ⟨0,Finset.mem_filter.mpr ⟨G.left,q.property.1⟩⟩

theorem upper_spec (q : Icc (0:ℝ) R) : G.upper q ∈ G.nodes ∧ q.val ≤ G.upper q :=
  Finset.mem_filter.mp (Finset.min'_mem _ _)

theorem lower_spec (q : Icc (0:ℝ) R) : G.lower q ∈ G.nodes ∧ G.lower q ≤ q.val :=
  Finset.mem_filter.mp (Finset.max'_mem _ _)

theorem upper_le {q : Icc (0:ℝ) R} {b : ℝ} (hb : b ∈ G.nodes) (h : q.val ≤ b) : G.upper q ≤ b :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hb,h⟩)

theorem le_lower {q : Icc (0:ℝ) R} {a : ℝ} (ha : a ∈ G.nodes) (h : a ≤ q.val) : a ≤ G.lower q :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha,h⟩)

theorem cell_width_le (q : Icc (0:ℝ) R) : G.upper q - G.lower q ≤ G.mesh := by
  obtain ⟨ha,hl⟩ := G.lower_spec q
  obtain ⟨hb,hu⟩ := G.upper_spec q
  apply Finset.le_max' _ _ (G.width_mem ha hb (hl.trans hu) ?_)
  intro c hc h
  rcases le_total c q.val with hq | hq
  · exact h.1.not_ge (G.le_lower hc hq)
  · exact h.2.not_ge (G.upper_le hc hq)

theorem exists_near (q : Icc (0:ℝ) R) : ∃ p ∈ G.nodes, |p-q.val| ≤ G.mesh/2 := by
  have hl := G.lower_spec q
  have hu := G.upper_spec q
  have hw := G.cell_width_le q
  by_cases h : q.val-G.lower q ≤ G.mesh/2
  · exact ⟨_,hl.1,by rw [abs_of_nonpos (sub_nonpos.mpr hl.2)]; linarith⟩
  · exact ⟨_,hu.1,by rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith⟩

def roundUp (G : IntervalGrid 1) (q : Quantile) : Quantile :=
  ⟨G.upper q,G.bounds _ (G.upper_spec q).1⟩

theorem roundUp_mono (G : IntervalGrid 1) : Monotone G.roundUp :=
  fun _ _ h => G.upper_le (G.upper_spec _).1 (h.trans (G.upper_spec _).2)

theorem roundUp_fixed (G : IntervalGrid 1) {q : Quantile} (h : q.val ∈ G.nodes) : G.roundUp q = q :=
  Subtype.ext (le_antisymm (G.upper_le h le_rfl) (G.upper_spec _).2)

theorem roundUp_null (G : IntervalGrid 1) : G.roundUp ⊥ = ⊥ := G.roundUp_fixed G.left

theorem roundUp_dist (G : IntervalGrid 1) (q : Quantile) : |(G.roundUp q).val-q.val| ≤ G.mesh := by
  change |G.upper q-q.val| ≤ G.mesh
  rw [abs_of_nonneg (sub_nonneg.mpr (G.upper_spec _).2)]
  exact (sub_le_sub_left (G.lower_spec q).2 _).trans (G.cell_width_le q)

end IntervalGrid

private def oscillations (D : Demand) (δ : ℝ) : Set ℝ :=
  {d | ∃ q t : Quantile, |q.val-t.val| ≤ δ ∧ d = |D.value q-D.value t|}

/-- Ordinary uniform modulus on the closed interval, including its endpoints. -/
def Demand.valueModulus (D : Demand) (δ : ℝ) : ℝ := sSup (oscillations D δ)

private theorem modulus_bounded (D : Demand) (δ : ℝ) : BddAbove (oscillations D δ) := by
  refine ⟨D.value 0,?_⟩
  rintro _ ⟨q,t,_,rfl⟩
  have top (u : Quantile) : D.value u ≤ D.value 0 :=
    D.strictAntiOn.antitoneOn ⟨le_rfl,zero_le_one⟩ u.property u.property.1
  exact abs_sub_le_iff.mpr ⟨by linarith only [top q,D.value_nonneg t],by linarith only [top t,D.value_nonneg q]⟩

theorem Demand.le_valueModulus (D : Demand) {δ : ℝ} {q t : Quantile} (h : |q.val-t.val| ≤ δ) :
    |D.value q-D.value t| ≤ D.valueModulus δ := le_csSup (modulus_bounded D δ) ⟨q,t,h,rfl⟩

theorem Demand.valueModulus_nonneg (D : Demand) {δ : ℝ} (h : 0 ≤ δ) : 0 ≤ D.valueModulus δ := by
  simpa using D.le_valueModulus (q := ⊥) (t := ⊥) (by simpa using h : |(⊥:Quantile).val-(⊥:Quantile).val| ≤ δ)

theorem Demand.tendsto_valueModulus (D : Demand) {ι : Type*} {l : Filter ι} {d : ι → ℝ}
    (hd : Tendsto d l (𝓝 0)) (hn : ∀ i, 0 ≤ d i) :
    Tendsto (fun i => D.valueModulus (d i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c,hc,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous D.continuousOn.restrict) (ε/2) (half_pos hε)
  filter_upwards [hd.eventually (gt_mem_nhds hc)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.valueModulus_nonneg (hn i))]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply csSup_le
  · exact ⟨0, ⊥, ⊥, by simpa using hn i, by simp⟩
  · rintro _ ⟨q,t,hqt,rfl⟩
    simpa only [Set.restrict_apply, Real.dist_eq] using
      (h (a := q) (b := t) (by simpa [Subtype.dist_eq,Real.dist_eq] using hqt.trans_lt hi)).le

end MV
