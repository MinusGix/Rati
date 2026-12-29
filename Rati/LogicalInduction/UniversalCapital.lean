/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalReinvestment

/-!
# A single capital bound for a family of markets

A daily depth bound and a variation bound valid from the *same* start
give a wealth bound from that date, even if the variation is large. With
`D = K + 1` and variation `V`, any positive integer `N ≥ 2 D V` suffices to
bound final wealth including the initial unit by `D · 2ᴺ`. This lets one use
a common mistake budget without requiring a common date of the last mistake.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

private theorem product_discount (g : ℕ → R) (nn : ∀ i, 0 ≤ g i) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 + g i)) * (1 - ∑ i ∈ Finset.range n, g i) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have pos : 0 ≤ ∏ i ∈ Finset.range n, (1 + g i) :=
      Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (nn i)
    have sm : 0 ≤ ∑ i ∈ Finset.range n, g i := Finset.sum_nonneg fun _ _ => nn _
    have h := mul_nonneg (mul_nonneg pos (nn n)) (add_nonneg sm (nn n))
    linarith only [h, ih]

/-- An algebraic exponential bound using only finite products in the field. -/
theorem product_le_pow {f : ℕ → R} {n N : ℕ} (nn : ∀ i, 0 ≤ f i)
    (pos : 0 < N) (bound : 2 * (∑ i ∈ Finset.range n, f i) ≤ N) :
    (∏ i ∈ Finset.range n, (1 + f i)) ≤ (2 : R)^N := by
  have np : 0 < (N : R) := by exact_mod_cast pos
  let g (i : ℕ) := f i / (N : R)
  have gn (i) : 0 ≤ g i := div_nonneg (nn i) np.le
  have small : (∑ i ∈ Finset.range n, g i) ≤ 1/2 := by
    unfold g
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ np]
    linarith
  have prod_nn : 0 ≤ ∏ i ∈ Finset.range n, (1 + g i) :=
    Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (gn i)
  have le : (∏ i ∈ Finset.range n, (1 + g i)) ≤ 2 := by
    linarith [product_discount g gn n, mul_le_mul_of_nonneg_left small prod_nn]
  apply le_trans _ (pow_le_pow_left₀ prod_nn le N)
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (nn i))
  intro i _
  have h := one_add_mul_le_pow (show -2 ≤ g i by linarith [gn i]) N
  rwa [show ↑N * g i = f i from mul_div_cancel₀ _ np.ne'] at h

variable {m n : ℕ} {K V : R}

/-- Any normalized account can afford a total overnight return of at most
`(K+1)V` before reinvestment. -/
theorem return_sum (variation : VariationAt W eval P m V)
    (center : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K)
    (hk : 0 ≤ K) (hn : m ≤ n) (live : (W.atDay n).Nonempty)
    {Q : Trader Φ R} (late : ∀ i < m, Q i = 0)
    (risk : ∀ i ≤ n, UnitRisk W eval P i (Q i)) :
    ∑ i ∈ Finset.range n, |tick P i (Q i)| ≤ (K + 1) * V := by
  rw [← Finset.sum_range_add_sum_Ico _ hn,
    Finset.sum_eq_zero (fun i hi => by rw [late i (Finset.mem_range.mp hi)]; simp), zero_add]
  refine variation.scaled hn live Q (by positivity) ?_
  intro i hi w hw v hv
  obtain ⟨mi, lt⟩ := Finset.mem_Ico.mp hi
  have hi' : portfolioProfit P eval (Q i) w i ≤ K :=
    center i mi _ (risk i lt.le) w hw
  have lo := risk i lt.le v hv
  rw [profit_value] at hi' lo
  linarith

/-- No small-variation condition or wait for a quieter tail is necessary. -/
theorem uniform_wealth (variation : VariationAt W eval P m V)
    (center : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K)
    (hk : 0 ≤ K) {N : ℕ} (pos : 0 < N) (size : 2 * ((K + 1) * V) ≤ (N : R)) :
    WealthAt W eval P m ((1 + K) * 2 ^ N - 1) := by
  have one : 1 ≤ (2 : R)^N := one_le_pow₀ (by norm_num)
  apply GrowthAt.wealth _ (by nlinarith)
  intro n hn Q late risk up w hw
  have sum := return_sum variation center hk hn ⟨w, hw⟩ late risk
  have p := product_le_pow (f := fun i => |tick P i (Q i)|) (n := n)
    (fun i => abs_nonneg _) pos (by linarith)
  have c : capital P Q n ≤ 2^N := by
    have eq : capital P Q n = ∏ i ∈ Finset.range n, (1 + |tick P i (Q i)|) :=
      Finset.prod_congr rfl fun i hi => by rw [abs_of_nonneg (up i (Finset.mem_range.mp hi))]
    rwa [eq]
  have l : -1 ≤ portfolioProfit P eval (Q n) w n := risk _ le_rfl _ hw
  have h : portfolioProfit P eval (Q n) w n ≤ K := center n hn _ (risk n le_rfl) w hw
  exact (mul_le_mul c (add_le_add_right h 1) (by linarith) (by positivity)).trans_eq (by ring)

end Rati.LogicalInduction.Universal
