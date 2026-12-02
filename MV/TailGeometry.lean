import MV.PostedOptimality
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Revenue-tail concavity and optimal posted cutoffs

For a continuous family of posted objectives, compare the maxima on either side of a
fixed cutoff. If the maximizing side switches, both sides attain the same maximum at
an intermediate parameter. A separate lemma recovers concavity from left tangent bounds.
-/

noncomputable section

open Set Function Topology

namespace MV

/-- A cutoff lying on opposite sides of all maximizers at two parameters is bracketed by
maximizers at the same intervening positive parameter. -/
theorem exists_maximizers_across_cutoff (score : ℝ → Quantile → ℝ) (hc : Continuous (uncurry score))
    (b : Quantile) (H : ℝ) (hH : 0 < H)
    (hstart : ∀ t : Quantile, (∀ u, score 0 u ≤ score 0 t) → t < b)
    (hend : ∀ t : Quantile, (∀ u, score H u ≤ score H t) → b < t) :
    ∃ k : ℝ, 0 < k ∧ ∃ a c : Quantile, a ≤ b ∧ b ≤ c ∧
      (∀ t, score k t ≤ score k a) ∧ (∀ t, score k t ≤ score k c) := by
  let L (k : ℝ) := sSup (score k '' Iic b)
  let R (k : ℝ) := sSup (score k '' Ici b)
  have hcL : Continuous L := isClosed_Iic.isCompact.continuous_sSup hc
  have hcR : Continuous R := isClosed_Ici.isCompact.continuous_sSup hc
  have left (k : ℝ) : ∃ a ∈ Iic b, L k = score k a ∧ ∀ t ∈ Iic b, score k t ≤ score k a :=
    isClosed_Iic.isCompact.exists_sSup_image_eq_and_ge ⟨b, le_rfl⟩ (hc.comp (.prodMk_right k)).continuousOn
  have right (k : ℝ) : ∃ c ∈ Ici b, R k = score k c ∧ ∀ t ∈ Ici b, score k t ≤ score k c :=
    isClosed_Ici.isCompact.exists_sSup_image_eq_and_ge ⟨b, le_rfl⟩ (hc.comp (.prodMk_right k)).continuousOn
  have upper (k : ℝ) (t : Quantile) : score k t ≤ max (L k) (R k) := by
    rcases le_total t b with h | h
    · obtain ⟨a, _, he, ha⟩ := left k
      exact (ha t h).trans (he ▸ le_max_left _ _)
    · obtain ⟨c, _, he, hc'⟩ := right k
      exact (hc' t h).trans (he ▸ le_max_right _ _)
  have h0 : R 0 < L 0 := by
    by_contra! hh
    obtain ⟨c, hbc, he, _⟩ := right 0
    exact (hstart c fun t => (upper 0 t).trans_eq ((max_eq_right hh).trans he)).not_ge hbc
  have h1 : L H < R H := by
    by_contra! hh
    obtain ⟨a, hab, he, _⟩ := left H
    exact (hend a fun t => (upper H t).trans_eq ((max_eq_left hh).trans he)).not_ge hab
  obtain ⟨k, hk, he⟩ := intermediate_value_Icc hH.le (hcR.sub hcL).continuousOn
    (show (0 : ℝ) ∈ Icc (R 0 - L 0) (R H - L H) from ⟨sub_nonpos.mpr h0.le, sub_nonneg.mpr h1.le⟩)
  change R k - L k = 0 at he
  have hkpos : 0 < k := lt_of_le_of_ne hk.1 (fun h => by subst k; linarith)
  obtain ⟨a, hab, ea, _⟩ := left k
  obtain ⟨c, hbc, ec, _⟩ := right k
  have hmax : max (L k) (R k) = L k := max_eq_left (sub_nonpos.mp he.le)
  refine ⟨k, hkpos, a, c, hab, hbc, fun t => (upper k t).trans_eq (hmax.trans ea), ?_⟩
  exact fun t => (upper k t).trans_eq (hmax.trans ((sub_eq_zero.mp he).symm.trans ec))

theorem Demand.value_pos_of_lt_one (D : Demand) {q : Quantile} (hq : q.1 < 1) : 0 < D.value q := by
  rw [← D.bottom]
  exact D.strictAntiOn q.property ⟨zero_le_one, le_rfl⟩ hq

theorem Demand.differentiableAt_value (D : Demand) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ D.value q :=
  (D.smoothOn.differentiableOn (by norm_num) q hq).differentiableAt (Ioo_mem_nhds hq.1 hq.2)

theorem Demand.hasDerivAt_revenue (D : Demand) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt D.revenue (D.value q + q * deriv D.value q) q := by
  simpa only [one_mul, id_eq] using (hasDerivAt_id q).mul (D.differentiableAt_value hq).hasDerivAt

/-- A left supporting tangent at every interior tail point implies concavity up to both endpoints. -/
theorem concaveOn_tail_of_left_tangents (D : Demand) (r : Quantile)
    (htan : ∀ b ∈ Ioo r.1 1, ∀ a ∈ Icc r.1 b,
      D.revenue a ≤ D.revenue b + deriv D.revenue b * (a - b)) :
    ConcaveOn ℝ (Icc r.1 1) D.revenue := by
  apply concaveOn_of_slope_anti_adjacent (convex_Icc _ _)
  intro x y z hx hz hxy hyz
  let slope (t : ℝ) := (D.revenue t - D.revenue x) / (t - x)
  have hsub : Icc y z ⊆ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨r.property.1.trans (hx.1.trans (hxy.le.trans ht.1)), ht.2.trans hz.2⟩
  have hcont : ContinuousOn slope (Icc y z) :=
    ((D.continuousOn_revenue.mono hsub).sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      (fun t ht => sub_ne_zero.mpr (hxy.trans_le ht.1).ne')
  have hanti : AntitoneOn slope (Icc y z) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
    · rw [interior_Icc]
      intro t ht
      have hv := D.hasDerivAt_revenue (show t ∈ Ioo (0 : ℝ) 1 from
        ⟨r.property.1.trans_lt (hx.1.trans_lt (hxy.trans ht.1)), ht.2.trans_le hz.2⟩)
      exact (((hv.sub_const _).div ((hasDerivAt_id t).sub_const _) (sub_ne_zero.mpr (hxy.trans ht.1).ne')).differentiableAt).differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hxt := hxy.trans ht.1
      have ht' : t ∈ Ioo r.1 1 := ⟨hx.1.trans_lt hxt, ht.2.trans_le hz.2⟩
      have hd := D.hasDerivAt_revenue (show t ∈ Ioo (0 : ℝ) 1 from ⟨r.property.1.trans_lt ht'.1, ht'.2⟩)
      have hder : HasDerivAt slope ((deriv D.revenue t * (t - x) - (D.revenue t - D.revenue x) * 1) /
          (t - x) ^ 2) t :=
        (hd.differentiableAt.hasDerivAt.sub_const _).div ((hasDerivAt_id t).sub_const _) (sub_ne_zero.mpr hxt.ne')
      rw [hder.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      linarith only [htan t ht' x ⟨hx.1, hxt.le⟩]
  have hh := hanti (left_mem_Icc.mpr hyz.le) (right_mem_Icc.mpr hyz.le) hyz.le
  have hmul := (div_le_div_iff₀ (sub_pos.mpr (hxy.trans hyz)) (sub_pos.mpr hxy)).mp hh
  apply (div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)).2
  linarith only [hmul]

end MV
