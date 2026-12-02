import MV.FullService
import MV.PowerDistribution

/-! # Continuum screening and the square-root distribution in Corollary 7 -/

noncomputable section
open Set MeasureTheory Filter Topology

namespace MV

variable {D : Demand} {m : Schedule} {ν : CutoffLaw} {s lam : ℝ}

/-- The positive-allocation menu contains every probability in a nontrivial interval ending at one. -/
def ScreensContinuum (m : Schedule) (U : Set ℝ) : Prop :=
  ∃ c ∈ Ioo (0:ℝ) 1, Icc c 1 ⊆ m.allocation '' U

theorem auxiliary_screens_continuum (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν))
    (hab : firstCutoff ν < lastCutoff ν) : ScreensContinuum (mixture D ν) (Ioo 0 (lastCutoff ν).val) := by
  let a := firstCutoff ν
  let b := lastCutoff ν
  obtain ⟨y,hay,hyb⟩ := exists_between (show a.val < b.val from hab)
  let q : Quantile := ⟨y,a.property.1.trans hay.le,hyb.le.trans b.property.2⟩
  have hq := mixture_between_cutoffs D ν (q := q) hay hyb
  obtain ⟨x,hx,hxa⟩ := exists_between (optimal_firstCutoff_pos hs h)
  let p : Quantile := ⟨x,hx.le,hxa.le.trans a.property.2⟩
  have hleft := (mixture_before_first D ν (q := p) hxa).1
  have hxy : x ≤ y := (hxa.trans hay).le
  have hsub : Icc x y ⊆ Ioo 0 b.val := fun _ hx' => ⟨hx.trans_le hx'.1,hx'.2.trans_lt hyb⟩
  have hc : ContinuousOn (mixture D ν).allocation (Icc x y) := fun _ ht =>
    (optimal_allocation_continuousAt h (hsub ht)).continuousWithinAt
  refine ⟨_,hq,?_⟩
  intro z hz
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hxy hc (show z ∈ Icc ((mixture D ν).allocation y)
    ((mixture D ν).allocation x) from ⟨hz.1,hz.2.trans_eq hleft.symm⟩)
  exact ⟨t,hsub ht,he⟩

/-- A monotone feasible representative agrees pointwise with its canonical allocation at
interior continuity points. This lets the continuum assertion quantify over all schedules. -/
theorem Feasible.allocation_eq_of_ae_at (hm : Feasible D m) {f : ℝ → ℝ}
    (he : m.allocation =ᵐ[quantileMeasure] f) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hc : ContinuousAt f x) :
    m.allocation x = f x := by
  have hd := (volume : Measure ℝ).dense_of_ae (ae_imp_of_ae_restrict he)
  refine le_antisymm (ge_of_tendsto_of_frequently (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x))) ?_)
    (le_of_tendsto_of_frequently (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi x))) ?_)
  · intro hn
    obtain ⟨l,hl,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
    obtain ⟨y,heq,hy⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (max_lt hl hx.1))
    have hy0 := (le_max_right _ _).trans_lt hy.1
    have hleft := (le_max_left _ _).trans_lt hy.1
    have hunit : y ∈ Icc (0:ℝ) 1 := ⟨hy0.le,hy.2.le.trans hx.2.le⟩
    exact hs ⟨hleft,hy.2⟩ ((hm.allocation_antitoneOn hunit (Ioo_subset_Icc_self hx) hy.2.le).trans_eq (heq hunit))
  · intro hn
    obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
    obtain ⟨y,heq,hy⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (lt_min hr hx.2))
    have hy1 := hy.2.trans_le (min_le_right _ _)
    have hright := hy.2.trans_le (min_le_left _ _)
    have hunit : y ∈ Icc (0:ℝ) 1 := ⟨hx.1.le.trans hy.1.le,hy1.le⟩
    exact hs ⟨hy.1,hright⟩ ((heq hunit).symm.le.trans (hm.allocation_antitoneOn (Ioo_subset_Icc_self hx) hunit hy.1.le))

theorem canonical_auxiliary_of_global (hl : 0 < lam)
    (h : OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m) :
    let hm : Feasible D m := h.1
    let s := 1/(2*lam)+(m.moments .onAllocation).mean
    0 < s ∧ IsAuxiliaryOptimal D s (mixture D hm.cutoffLaw) := by
  let hm : Feasible D m := h.1
  have ho := optimal_at_own_benchmark hl h
  exact ⟨add_pos_of_pos_of_nonneg (one_div_pos.mpr (mul_pos (by norm_num) hl)) (hm.mean_nonneg _),
    ho.canonical⟩

theorem global_allocation_eq_canonical_on_trade (hl : 0 < lam)
    (h : OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m) :
    let hm : Feasible D m := h.1
    EqOn m.allocation (mixture D hm.cutoffLaw).allocation (Ioo 0 (lastCutoff hm.cutoffLaw).val) := by
  let hm : Feasible D m := h.1
  change EqOn m.allocation (mixture D hm.cutoffLaw).allocation (Ioo 0 (lastCutoff hm.cutoffLaw).val)
  intro x hx
  exact hm.allocation_eq_of_ae_at hm.cutoffLaw_represents.allocation ⟨hx.1,hx.2.trans_le (lastCutoff hm.cutoffLaw).property.2⟩
    (optimal_allocation_continuousAt (canonical_auxiliary_of_global hl h).2 hx)

/-- Infinite menus cannot be compressed to finitely many contracts after discarding a null set. -/
theorem auxiliary_not_ae_finite_menu (hs : 0 < s) (h : IsAuxiliaryOptimal D s (mixture D ν))
    (hab : firstCutoff ν < lastCutoff ν) {F : Set ℝ} (hF : F.Finite) :
    ¬ ∀ᵐ q ∂quantileMeasure, (mixture D ν).allocation q ∈ F := by
  intro ha
  obtain ⟨c,hc,himage⟩ := auxiliary_screens_continuum hs h hab
  apply (Icc_infinite hc.2) (hF.subset (himage.trans ?_))
  rintro _ ⟨x,hx,rfl⟩
  by_contra hn
  have hd := (volume : Measure ℝ).dense_of_ae (ae_imp_of_ae_restrict ha)
  have hn' := (optimal_allocation_continuousAt h hx).eventually (hF.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨l,r,hi,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (Ioo_mem_nhds hx.1 hx.2) hn')
  obtain ⟨y,heq,hy⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (hi.1.trans hi.2))
  have hy' := hsub hy
  exact hy'.2 (heq ⟨hy'.1.1.le,hy'.1.2.le.trans (lastCutoff ν).property.2⟩)

theorem global_screens_continuum_of_lt (hl : 0 < lam)
    (h : OptimalAt {n | Feasible D n} (fun n => n.moments .onAllocation) lam m)
    (hab : firstCutoff (show Feasible D m from h.1).cutoffLaw < lastCutoff (show Feasible D m from h.1).cutoffLaw) :
    ScreensContinuum m (Ioo 0 (lastCutoff (show Feasible D m from h.1).cutoffLaw).val) := by
  obtain ⟨hs,ha⟩ := canonical_auxiliary_of_global hl h
  obtain ⟨c,hc,hi⟩ := auxiliary_screens_continuum hs ha hab
  refine ⟨c,hc,?_⟩
  intro t ht
  obtain ⟨x,hx,he⟩ := hi ht
  exact ⟨x,hx,(global_allocation_eq_canonical_on_trade hl h hx).trans he⟩

/-- Corollary 7, for every optimal schedule at each weight strictly above nine. -/
theorem ValuationDistribution.sqrt_cdf_every_optimum_continuum (G : ValuationDistribution) (htop : G.top = 1)
    (hF : EqOn G.F Real.sqrt (Icc (0:ℝ) 1)) (hl : 9 < lam) {m : Schedule}
    (h : OptimalAt {n | Feasible G.demand n} (fun n => n.moments .onAllocation) lam m) :
    ScreensContinuum m (Ioo 0 (lastCutoff (show Feasible G.demand m from h.1).cutoffLaw).val) := by
  let D := G.demand
  let hm : Feasible D m := h.1
  let ν := hm.cutoffLaw
  apply global_screens_continuum_of_lt (by linarith : 0 < lam) h
  apply lt_of_le_of_ne (firstCutoff_le_lastCutoff ν)
  intro he
  obtain ⟨a,b,_,w,_,hf,hgain⟩ := G.sqrt_cdf_twoCutoff_gain htop hF hl
  have hbest := h.2 _ hf
  change ((twoCutoff D a b w).moments .onAllocation).payoff lam ≤ (m.moments .onAllocation).payoff lam at hbest
  rw [hm.cutoffLaw_represents.moments .onAllocation,mixture_eq_posted_of_singleton D ν he,posted_payoff,← postedObjective_eq] at hbest
  obtain ⟨q,hq,hqmax⟩ := postedValue_attained D lam
  exact hgain.not_ge (hbest.trans ((hqmax _).trans_eq hq.symm))

/-- The every-optimum conclusion for the explicit probability law with square-root CDF. -/
theorem powerValuation_every_optimum_continuum (hl : 9 < lam) {m : Schedule}
    (h : OptimalAt {n | Feasible powerValuationDistribution.demand n} (fun n => n.moments .onAllocation) lam m) :
    ScreensContinuum m (Ioo 0 (lastCutoff (show Feasible powerValuationDistribution.demand m from h.1).cutoffLaw).val) :=
  powerValuationDistribution.sqrt_cdf_every_optimum_continuum rfl (fun _ hx => power_valuationCdf hx) hl h

end MV
