import MV.ReciprocalCurvature
import MV.ModelACutoffLimits

/-! # Contact with reciprocal value on the post-monopoly tail -/

noncomputable section
open Set Filter Topology MeasureTheory

namespace MV.Demand
variable (D : Demand)

/-- The open screening region contains no strict obstacle gap at any positive risk weight. -/
def NoScreeningIroning : Prop :=
  ∀ k : ℝ, 0 < k → ∀ q ∈ Ioo D.monopolyQuantile.val (D.modelAExclusion k),
    ¬ D.reciprocalEnvelope q < D.reciprocalObstacle q

def TailContact : Prop := EqOn D.reciprocalEnvelope D.reciprocalObstacle (Ico D.monopolyQuantile.val 1)

theorem monopoly_contact : D.reciprocalEnvelope D.monopolyQuantile = D.reciprocalObstacle D.monopolyQuantile := by
  rw [D.reciprocalEnvelope_monopoly]
  simp [reciprocalObstacle,initialSlope,revenue,mul_inv_rev,D.monopolyQuantile_mem_Ioo.1.ne']

theorem envelopeSlope_at_contact {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    (he : D.reciprocalEnvelope q = D.reciprocalObstacle q) :
    D.envelopeSlope q = D.reciprocalValueSlope q :=
  (D.reciprocalEnvelope_deriv_contact hq he).deriv.trans (D.hasDerivAt_reciprocalObstacle hq).deriv

theorem noIroning_iff_tailContact : D.NoScreeningIroning ↔ D.TailContact := by
  constructor
  · intro hn q hq
    rcases hq.1.eq_or_lt with he | hq'
    · exact he ▸ D.monopoly_contact
    obtain ⟨k,hk,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and (D.modelAExclusion_atTop.eventually (Ioi_mem_nhds hq.2))).exists
    exact (D.reciprocalEnvelope_isMinorant.2 _ ⟨(D.tail_subset_interior hq).1.le,hq.2⟩).eq_of_not_lt
      (hn k hk q ⟨hq',hb⟩)
  · intro ht k hk q hq
    exact (ht (show q ∈ Ico D.monopolyQuantile.val 1 from ⟨hq.1.le,hq.2.trans (D.modelAExclusion_mem hk).1.2⟩)).not_lt

/-- The tangent of the convex tail lies below its obstacle everywhere on the tail. -/
private theorem tail_tangent_le (hc : ConvexOn ℝ (Ico D.monopolyQuantile.val 1) D.reciprocalObstacle)
    {x y : ℝ} (hx : x ∈ Ico D.monopolyQuantile.val 1) (hy : y ∈ Ico D.monopolyQuantile.val 1) :
    D.reciprocalObstacle x + deriv D.reciprocalObstacle x * (y-x) ≤ D.reciprocalObstacle y := by
  have hdx := (D.hasDerivAt_reciprocalObstacle (D.tail_subset_interior hx)).differentiableAt.hasDerivAt
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hc.le_slope_of_hasDerivAt hx hy h hdx
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp
  · have hs := hc.slope_le_of_hasDerivAt hy hx h hdx
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

/-- Each tail tangent extends to a global affine minorant because its slope is at least the initial slope. -/
theorem tailContact_iff_convex : D.TailContact ↔ ConvexOn ℝ (Ico D.monopolyQuantile.val 1) D.reciprocalObstacle := by
  have ha := D.monopolyQuantile_mem_Ioo
  have haT : D.monopolyQuantile.val ∈ Ico D.monopolyQuantile.val 1 := ⟨le_rfl,ha.2⟩
  have hs : Ico D.monopolyQuantile.val 1 ⊆ Ico (0:ℝ) 1 := fun q h => ⟨(D.tail_subset_interior h).1.le,h.2⟩
  refine ⟨fun h => (D.reciprocalEnvelope_isMinorant.1.subset hs (convex_Ico _ _)).congr h,?_⟩
  intro hc x hx
  let m := deriv D.reciprocalObstacle x
  let f (y : ℝ) := m*y + (D.reciprocalObstacle x-m*x)
  have hmono := hc.monotoneOn_deriv (fun q hq => (D.hasDerivAt_reciprocalObstacle (D.tail_subset_interior hq)).differentiableAt)
  have hca : deriv D.reciprocalObstacle D.monopolyQuantile = D.initialSlope :=
    (D.reciprocalEnvelope_deriv_contact ha D.monopoly_contact).deriv.symm.trans (D.envelopeSlope_initial le_rfl)
  have hcm : D.initialSlope ≤ m := hca ▸ hmono haT hx hx.1
  have hat := D.tail_tangent_le hc hx haT
  rw [← D.monopoly_contact,D.reciprocalEnvelope_monopoly] at hat
  have minor : D.IsReciprocalMinorant f := by
    refine ⟨affine_convexOn _ (convex_Ico _ _) _ _,?_⟩
    intro y hy
    rcases le_or_gt y D.monopolyQuantile.val with h | h
    · apply le_trans _ (D.initialLine_minorant.2 y hy)
      change m*y+(D.reciprocalObstacle x-m*x) ≤ D.initialSlope*y
      change D.reciprocalObstacle x+m*(D.monopolyQuantile.val-x) ≤ _ at hat
      linarith only [hat,mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr h)]
    · have hit := D.tail_tangent_le hc hx (show y ∈ Ico D.monopolyQuantile.val 1 from ⟨h.le,hy.2⟩)
      dsimp [f,m]
      linarith only [hit]
  have atx : f x = D.reciprocalObstacle x := by dsimp [f]; ring
  exact le_antisymm (D.reciprocalEnvelope_isMinorant.2 x (hs hx))
    (atx ▸ D.minorant_le_envelope minor (hs hx))

theorem tailContact_iff_riskRegular : D.TailContact ↔ D.TailRiskRegular :=
  D.tailContact_iff_convex.trans D.tail_convex_iff_riskRegular

/-- Once regularity fails, a fixed interval is strictly ironed and served as a single contract at every sufficiently high weight. -/
theorem strictIroning_after_of_not_regular (hn : ¬ D.TailRiskRegular) :
    ∃ l a d : ℝ, 0 < l ∧ D.monopolyQuantile.val < a ∧ a < d ∧ d < 1 ∧
      (∀ q ∈ Icc a d, D.reciprocalEnvelope q < D.reciprocalObstacle q) ∧
      ∀ k : ℝ, l < k → d < D.modelAExclusion k ∧
        ∀ q ∈ Icc a d, (D.modelAContract k).allocation q = (D.modelAContract k).allocation a ∧
          (D.modelAContract k).payment q = (D.modelAContract k).payment a := by
  have hnc := mt D.tailContact_iff_riskRegular.mp hn
  change ¬ ∀ ⦃q : ℝ⦄, q ∈ Ico D.monopolyQuantile.val 1 → D.reciprocalEnvelope q = D.reciprocalObstacle q at hnc
  push Not at hnc
  obtain ⟨q,hq,he⟩ := hnc
  have hqi := D.tail_subset_interior hq
  have hqm : D.monopolyQuantile.val < q := hq.1.lt_of_ne fun e => he (e ▸ D.monopoly_contact)
  have hg := (D.reciprocalEnvelope_isMinorant.2 q ⟨hqi.1.le,hq.2⟩).lt_of_ne he
  obtain ⟨m,c,hlinear⟩ := D.reciprocalEnvelope_affine_near hqi hg
  have hgap := D.reciprocalGap_open.mem_nhds (show q ∈ D.reciprocalGap from ⟨hqi,hg⟩)
  obtain ⟨a,d,_,hnh,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem (Ioo_mem_nhds hqm hq.2) (inter_mem hgap hlinear))
  obtain ⟨haq,hqd⟩ := Icc_mem_nhds_iff.mp hnh
  have had := haq.trans hqd
  have ha := (hsub (left_mem_Icc.mpr had.le)).1
  have hd := (hsub (right_mem_Icc.mpr had.le)).1
  obtain ⟨l,hl,hr⟩ := D.exists_weight_of_tail hd
  refine ⟨l,a,d,hl,ha.1,had,hd.2,fun _ h => (hsub h).2.1.2,?_⟩
  intro k hk
  refine ⟨(D.scalarRoots_ordered hl hk hr (D.modelAExclusion_mem (hl.trans hk))).1,?_⟩
  intro x hx
  have hline : EqOn D.reciprocalEnvelope (fun y => m*y+c) (Icc a x) :=
    fun y hy => (hsub ⟨hy.1,hy.2.trans hx.2⟩).2.2
  have hpool := D.modelACandidate_pools (b := D.modelAExclusion k) hx.1 (hx.2.trans_lt hd.2) hline
  exact ⟨hpool.1.symm,hpool.2.symm⟩

theorem slopePrimitive_of_tailContact (hr : D.TailContact) {b : ℝ} (hb : b ∈ Ico D.monopolyQuantile.val 1) :
    D.slopePrimitive b = ∫ q in D.monopolyQuantile.val..b, deriv D.envelopeSlope q / D.value q := by
  have ha := D.monopolyQuantile_mem_Ioo
  have hsum := intervalIntegral.integral_add_adjacent_intervals (D.primitive_integrable zero_lt_one ha.2)
    (D.primitive_integrable ha.2 hb.2)
  change D.slopePrimitive D.monopolyQuantile + _ = D.slopePrimitive b at hsum
  rw [D.slopePrimitive_initial (right_mem_Icc.mpr ha.1.le),zero_add] at hsum
  apply hsum.symm.trans (intervalIntegral.integral_congr ?_)
  intro q hq
  rw [uIcc_of_le hb.1] at hq
  have hi : q ∈ Ico D.monopolyQuantile.val 1 := ⟨hq.1,hq.2.trans_lt hb.2⟩
  change D.reciprocalEnvelope q * deriv D.envelopeSlope q = deriv D.envelopeSlope q / D.value q
  rw [hr hi,reciprocalObstacle,if_neg (D.tail_subset_interior hi).1.ne',div_eq_mul_inv,mul_comm]

end MV.Demand
