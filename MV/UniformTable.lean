import MV.UniformBenchmark

/-! # Rational rounding certificates for the six rows of v6 Table 1 -/

noncomputable section
open Set

namespace MV.UniformBenchmark

private abbrev D := uniformValuationDistribution.demand

/-- Strictly inside the rounding interval. This proves the rounded result with any nearest-tie rule. -/
def RoundsTo (digits : ℕ) (actual reported : ℝ) : Prop :=
  actual ∈ Ioo (reported - 1/(2*(10:ℝ)^digits)) (reported + 1/(2*(10:ℝ)^digits))

structure TableRow (rule : PayRule) (k reportedMean reportedVariance reportedValue : ℝ) : Prop where
  mean : RoundsTo 6 (optimalMoments rule k).mean reportedMean
  variance : RoundsTo 6 (optimalMoments rule k).variance reportedVariance
  value : RoundsTo 6 (optimalValue D rule k) reportedValue

/-- The same three entries apply to every optimum, including other representatives on ties. -/
theorem TableRow.for_optimizer {rule : PayRule} {k μ d v : ℝ} (row : TableRow rule k μ d v)
    (hk : 0 < k) {m : Schedule} (hm : OptimalAt {j | Feasible D j} (fun j => j.moments rule) k m) :
    RoundsTo 6 (m.moments rule).mean μ ∧ RoundsTo 6 (m.moments rule).variance d ∧
    RoundsTo 6 ((m.moments rule).payoff k) v := by
  rw [moments_of_optimal hk hm]
  exact ⟨row.mean,row.variance,value_eq_payoff rule hk ▸ row.value⟩

private theorem root_between {f : ℝ → ℝ} {S : Set ℝ} {a b x : ℝ}
    (hm : MonotoneOn f S) (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S)
    (hl : f a < 0) (hu : 0 < f b) (hz : f x = 0) : x ∈ Ioo a b := by
  constructor
  · by_contra! h
    exact hl.not_ge (hz ▸ hm hx ha h)
  · by_contra! h
    exact hu.not_ge (hz ▸ hm hb hx h)

private theorem cutoff_between {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hl : 8*a^3+6*k*a^2-1 < 0) (hu : 0 < 8*b^3+6*k*b^2-1) : cutoff k ∈ Ioo a b :=
  root_between (UniformModelA.cubic_strictMono hk).monotoneOn ha hb (cutoff_root hk).1.1 hl hu (cutoff_root hk).2

private theorem price_between {k a b : ℝ} (hk : 0 < k) (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2))
    (hl : pricePolynomial k a < 0) (hu : 0 < pricePolynomial k b) : price k ∈ Ioo a b :=
  root_between (pricePolynomial_strictMono hk).monotoneOn ha hb (Ioo_subset_Icc_self (price_root hk).1)
    hl hu (price_root hk).2.1

theorem roots_half :
    cutoff (1/2) ∈ Ioo 0.4012787467 0.4012787468 ∧ price (1/2) ∈ Ioo 0.4399851743 0.4399851744 := by
  constructor
  · apply cutoff_between <;> norm_num
  · apply price_between <;> norm_num [pricePolynomial,Set.mem_Icc]

theorem roots_two :
    cutoff 2 ∈ Ioo 0.2660444431 0.2660444432 ∧ price 2 ∈ Ioo 0.3222921366 0.3222921367 := by
  constructor
  · apply cutoff_between <;> norm_num
  · apply price_between <;> norm_num [pricePolynomial,Set.mem_Icc]

theorem roots_ten :
    cutoff 10 ∈ Ioo 0.1280116024 0.1280116025 ∧ price 10 ∈ Ioo 0.1687982209 0.1687982210 := by
  constructor
  · apply cutoff_between <;> norm_num
  · apply price_between <;> norm_num [pricePolynomial,Set.mem_Icc]

/-- An entire interval with rational endpoints fits inside a six-decimal rounding cell. -/
private def fits (shown lo hi : ℝ) : Prop := shown-1/2000000 < lo ∧ hi < shown+1/2000000

private theorem rounds_of_fits {x lo hi shown : ℝ} (hf : fits shown lo hi) (hx : x ∈ Icc lo hi) :
    RoundsTo 6 x shown := by
  unfold RoundsTo
  norm_num only [Nat.reducePow, OfNat.ofNat] at *
  exact ⟨hf.1.trans_le hx.1,hx.2.trans_lt hf.2⟩

private def meanA (k r : ℝ) := (8*r^2+6*k*r-2)/(4*k)

private theorem certify_A {k l u μ d v : ℝ} (hk : 0 < k) (hl : 0 ≤ l)
    (bracket : cutoff k ∈ Ioo l u) (hm : fits μ (meanA k l) (meanA k u))
    (hd : fits d ((meanA k l/2-u/4)/k) ((meanA k u/2-l/4)/k))
    (hv : fits v (meanA k l/2+l/4) (meanA k u/2+u/4)) :
    TableRow .unconditional k μ d v := by
  obtain ⟨em,ed,ev⟩ := modelA_moments hk
  have mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : meanA k a ≤ meanA k b := by
    unfold meanA
    gcongr
  have hr := Ioo_subset_Icc_self bracket
  have hmean : (optimalMoments .unconditional k).mean ∈ Icc (meanA k l) (meanA k u) := by
    rw [em]
    exact ⟨mono hl hr.1,mono (hl.trans hr.1) hr.2⟩
  refine ⟨rounds_of_fits hm hmean,rounds_of_fits hd ?_,rounds_of_fits hv ?_⟩
  · rw [ed]
    constructor <;> gcongr <;> first | exact hmean.1 | exact hmean.2 | exact hr.1 | exact hr.2
  · rw [value_eq_payoff .unconditional hk,ev]
    constructor <;> gcongr <;> first | exact hmean.1 | exact hmean.2 | exact hr.1 | exact hr.2

private def meanB (p q : ℝ) := p*(1-q)
private def varianceB (p q : ℝ) := p^3*(1-q)

private theorem certify_B {k l u μ d v : ℝ} (hk : 0 < k) (hl : 0 ≤ l) (hu : u ≤ 1)
    (bracket : price k ∈ Ioo l u) (hm : fits μ (meanB l u) (meanB u l))
    (hd : fits d (varianceB l u) (varianceB u l))
    (hv : fits v (meanB l u-k*varianceB u l) (meanB u l-k*varianceB l u)) :
    TableRow .onAllocation k μ d v := by
  obtain ⟨em,ed,_⟩ := modelB_moments k
  have h := Ioo_subset_Icc_self bracket
  have hp : 0 ≤ price k := hl.trans h.1
  have hq : 0 ≤ 1-price k := sub_nonneg.mpr (h.2.trans hu)
  have hmean : (optimalMoments .onAllocation k).mean ∈ Icc (meanB l u) (meanB u l) := by
    rw [em]
    exact ⟨mul_le_mul h.1 (sub_le_sub_left h.2 _) (sub_nonneg.mpr hu) hp,
      mul_le_mul h.2 (sub_le_sub_left h.1 _) hq (hp.trans h.2)⟩
  have hvar : (optimalMoments .onAllocation k).variance ∈ Icc (varianceB l u) (varianceB u l) := by
    rw [ed]
    exact ⟨mul_le_mul (pow_le_pow_left₀ hl h.1 3) (sub_le_sub_left h.2 _) (sub_nonneg.mpr hu) (pow_nonneg hp _),
      mul_le_mul (pow_le_pow_left₀ hp h.2 3) (sub_le_sub_left h.1 _) hq (pow_nonneg (hp.trans h.2) _)⟩
  refine ⟨rounds_of_fits hm hmean,rounds_of_fits hd hvar,rounds_of_fits hv ?_⟩
  rw [value_eq_payoff .onAllocation hk,Moments.payoff]
  exact ⟨sub_le_sub hmean.1 (mul_le_mul_of_nonneg_left hvar.2 hk.le),
    sub_le_sub hmean.2 (mul_le_mul_of_nonneg_left hvar.1 hk.le)⟩

/-- All eighteen entries compare the actual optima against the displayed six-decimal numbers. -/
theorem table_one :
    TableRow .unconditional (1/2) 0.246017 0.045377 0.223328 ∧
    TableRow .onAllocation (1/2) 0.246398 0.047699 0.222548 ∧
    TableRow .unconditional 2 0.219846 0.021706 0.176434 ∧
    TableRow .onAllocation 2 0.218420 0.022688 0.173044 ∧
    TableRow .unconditional 10 0.145295 0.004064 0.104650 ∧
    TableRow .onAllocation 10 0.140305 0.003998 0.100328 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply certify_A (bracket := roots_half.1) <;> norm_num [fits,meanA]
  · apply certify_B (bracket := roots_half.2) <;> norm_num [fits,meanB,varianceB]
  · apply certify_A (bracket := roots_two.1) <;> norm_num [fits,meanA]
  · apply certify_B (bracket := roots_two.2) <;> norm_num [fits,meanB,varianceB]
  · apply certify_A (bracket := roots_ten.1) <;> norm_num [fits,meanA]
  · apply certify_B (bracket := roots_ten.2) <;> norm_num [fits,meanB,varianceB]

end MV.UniformBenchmark
