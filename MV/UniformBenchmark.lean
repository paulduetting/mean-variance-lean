import MV.UniformModelAScreening
import MV.PostedComparativeStatics

/-! # The two global optima for a uniform valuation law -/

noncomputable section
open Set

namespace MV.UniformBenchmark

private abbrev D := uniformValuationDistribution.demand

/-- The valuation at the boundary between exclusion and screening in Model A. -/
def cutoff (k : ℝ) : ℝ := 1 - D.modelAExclusion k

/-- The globally optimal posted price in Model B at a positive risk weight. -/
def price (k : ℝ) : ℝ := D.value (D.bestPostedCutoff k)

private theorem value_eq (q : Quantile) : D.value q = 1-q.val := uniform_distribution_value q

private theorem revenue_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : deriv D.revenue q = 1-2*q := by
  have he : D.revenue =ᶠ[nhds q] (fun t : ℝ => t*(1-t)) := by
    filter_upwards [Icc_mem_nhds hq.1 hq.2] with t ht
    exact congrArg (t*·) (value_eq ⟨t,ht⟩)
  have hd := ((hasDerivAt_id q).mul ((hasDerivAt_id q).const_sub 1)).congr_of_eventuallyEq he
  rw [hd.deriv]
  simp
  ring

theorem revenue_concave : ConcaveOn ℝ (Icc D.monopolyQuantile.val 1) D.revenue := by
  have hreg : D.Regular := by
    intro a ha b hb hab
    rw [revenue_deriv ha,revenue_deriv hb]
    linarith
  exact (D.concaveOn_revenue_of_regular hreg).subset (Icc_subset_Icc_left D.monopolyQuantile.property.1) (convex_Icc _ _)

def optimalSchedule (rule : PayRule) (k : ℝ) : Schedule :=
  match rule with
  | .unconditional => D.modelAContract k
  | .onAllocation => posted D (D.bestPostedCutoff k)

def optimalMoments (rule : PayRule) (k : ℝ) : Moments := (optimalSchedule rule k).moments rule

theorem schedule_optimal (rule : PayRule) {k : ℝ} (hk : 0 < k) :
    OptimalAt {j | Feasible D j} (fun j => j.moments rule) k (optimalSchedule rule k) := by
  cases rule with
  | unconditional => exact (uniformValuationDistribution.modelA_characterization hk).optimal
  | onAllocation => exact D.bestPostedCutoff_optimal revenue_concave hk

theorem moments_of_optimal {rule : PayRule} {k : ℝ} (hk : 0 < k) {m : Schedule}
    (hm : OptimalAt {j | Feasible D j} (fun j => j.moments rule) k m) :
    m.moments rule = optimalMoments rule k := by
  cases rule with
  | unconditional => exact ((uniformValuationDistribution.modelA_characterization hk).unique_ae m hm).moments _
  | onAllocation => exact (unique_posted_optimizer_ae D revenue_concave hk hm).moments _

theorem value_eq_payoff (rule : PayRule) {k : ℝ} (hk : 0 < k) :
    optimalValue D rule k = (optimalMoments rule k).payoff k :=
  optimalValue_eq_of_optimal (schedule_optimal rule hk)

theorem cutoff_root {k : ℝ} (hk : 0 < k) :
    cutoff k ∈ Ioo (0:ℝ) (1/2) ∧ 8*(cutoff k)^3+6*k*(cutoff k)^2-1 = 0 := by
  obtain ⟨hr,_,_,_,hu⟩ := UniformModelA.cutoff_cubic hk
  exact ⟨hr,(hu _ hr).mpr rfl⟩

/-- Increasing residual of the first-order condition for the uniform posted price. -/
def pricePolynomial (k p : ℝ) : ℝ := 2*p+k*p^2*(3-4*p)-1

theorem pricePolynomial_strictMono {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (pricePolynomial k) (Icc (0:ℝ) (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold pricePolynomial; fun_prop)
  intro p hp
  rw [interior_Icc] at hp
  have hd := ((((hasDerivAt_id p).const_mul 2).add
    ((((hasDerivAt_id p).fun_pow 2).const_mul k).mul (((hasDerivAt_id p).const_mul 4).const_sub 3))).sub_const 1)
  have hd' : HasDerivAt (pricePolynomial k) (2+6*k*p*(1-2*p)) p := by
    apply hd.congr_deriv
    simp
    ring
  rw [hd'.deriv]
  have h : 0 < 1-2*p := by linarith only [hp.2]
  have hp' : 0 < p := hp.1
  positivity

/-- There is a unique price root in (0,1/2), and its post is optimal among all feasible mechanisms. -/
theorem price_root {k : ℝ} (hk : 0 < k) :
    price k ∈ Ioo (0:ℝ) (1/2) ∧ pricePolynomial k (price k) = 0 ∧
    ∀ p ∈ Ioo (0:ℝ) (1/2), pricePolynomial k p = 0 ↔ p = price k := by
  let b := D.bestPostedCutoff k
  obtain ⟨hb,h1⟩ := monopoly_lt_posted_maximizer D hk (D.bestPostedCutoff_spec k)
  change D.monopolyQuantile.val < b.val at hb
  rw [UniformModelA.monopoly] at hb
  have hin : b.val ∈ Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<1/2).trans hb,h1⟩
  have he : price k = 1-b.val := value_eq b
  have hp : price k ∈ Ioo (0:ℝ) (1/2) := ⟨he ▸ sub_pos.mpr h1,by rw [he]; linarith only [hb]⟩
  have hs := postedMV_stationary hin (D.bestPostedCutoff_spec k)
  rw [revenue_deriv hin,value_eq b] at hs
  have root : pricePolynomial k (price k) = 0 := by
    rw [he,pricePolynomial]
    linarith only [hs]
  refine ⟨hp,root,fun p h => ⟨fun hz => ?_,fun e => e ▸ root⟩⟩
  exact (pricePolynomial_strictMono hk).injOn (Ioo_subset_Icc_self h) (Ioo_subset_Icc_self hp) (hz.trans root.symm)

/-- Exact formulas for Model A. The value identity from Theorem 1 reduces to μ/2 + cutoff/4. -/
theorem modelA_moments {k : ℝ} (hk : 0 < k) :
    let r := cutoff k
    let z := optimalMoments .unconditional k
    z.mean = (8*r^2+6*k*r-2)/(4*k) ∧ z.variance = (z.mean/2-r/4)/k ∧
    z.payoff k = z.mean/2+r/4 := by
  let r := cutoff k
  let z := optimalMoments .unconditional k
  have root := (cutoff_root hk).2
  have hr : 0 < r := (cutoff_root hk).1.1
  obtain ⟨_,_,hs,hm,_⟩ := UniformModelA.cutoff_cubic hk
  have hmean : z.mean = (8*r^2+6*k*r-2)/(4*k) := by
    change ((D.modelAContract k).moments .unconditional).mean = _
    rw [hm,hs]
    change (1/(4*k*r))*(1-2*r) = _
    field_simp [hk.ne',hr.ne']
    change 8*r^3+6*k*r^2-1=0 at root
    linarith only [root]
  have hb := (D.modelAExclusion_mem hk).1
  rw [UniformModelA.monopoly] at hb
  have hn : D.slopePrimitive (D.modelAExclusion k) = 4*k/r := by
    rw [UniformModelA.normalizer (Ioo_subset_Ico_self hb)]
    change (2/3)*(1/r^3-8) = _
    field_simp [hr.ne']
    change 8*r^3+6*k*r^2-1=0 at root
    linarith only [root]
  have hv := (uniformValuationDistribution.modelA_characterization hk).value
  change optimalValue D .unconditional k = z.mean/2+k/D.slopePrimitive (D.modelAExclusion k) at hv
  rw [value_eq_payoff .unconditional hk,hn] at hv
  have hpay : z.payoff k = z.mean/2+r/4 := by
    change z.payoff k = _ at hv
    rw [hv]
    field_simp [hk.ne',hr.ne']
  refine ⟨hmean,?_,hpay⟩
  apply (eq_div_iff hk.ne').mpr
  unfold Moments.payoff at hpay
  linarith only [hpay]

theorem modelB_moments (k : ℝ) :
    let p := price k
    let z := optimalMoments .onAllocation k
    z.mean = p*(1-p) ∧ z.variance = p^3*(1-p) ∧ z.payoff k = p*(1-p)-k*p^3*(1-p) := by
  let b := D.bestPostedCutoff k
  have he : b.val = 1-price k := by change b.val = 1-D.value b; rw [value_eq b]; ring
  have hm : (optimalMoments .onAllocation k).mean = price k*(1-price k) := by
    change ((posted D b).moments .onAllocation).mean = _
    rw [posted_mean,Demand.revenue]
    change b.val*price k = _
    rw [he,mul_comm]
  have hv : (optimalMoments .onAllocation k).variance = (price k)^3*(1-price k) := by
    change ((posted D b).moments .onAllocation).variance = _
    rw [posted_variance]
    change b.val*(1-b.val)*(price k)^2 = _
    rw [he]; ring
  exact ⟨hm,hv,by change (optimalMoments .onAllocation k).mean-k*(optimalMoments .onAllocation k).variance = _
                  rw [hm,hv]; ring⟩

end MV.UniformBenchmark
