/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Irrationality.Pull
import Rati.Learning.Information

/-!
# A slightly wrong picture of what we value

We value several goods, and score a world by `∑ i, v i * log (x i)`. The agent uses weights `w`
in place of `v`, measures some goods badly, or has left some out. It then searches as hard as it
likes.

One inequality covers these cases. If the agent gives every good at least a fraction `κ` of the
weight that we give it, we keep at least `κ` of the best available to us, for any convex set of
options (`wrong_weights`). The danger is a good with too little weight, and above all with none.

See `docs/WRONG_VALUES.md`.
-/

namespace Rati.Irrationality.WrongValues

open Rati.Learning Rati.Irrationality.Geometric Finset

variable {I : Type*} [Fintype I]

/-- What the amounts `x` are worth to someone with weights `v`, as a logarithm. -/
noncomputable def value (v : ProbDist I ℝ) (x : I → ℝ) : ℝ := ∑ i, v i * Real.log (x i)

/-! ### Wrong weights -/

/-- **Wrong weights survive any search.** The agent picks the best option by its own weights
`w`. If `κ * v i ≤ w i` for every good, then we lose at most a factor `κ` compared with any
other option. -/
theorem wrong_weights {v w : ProbDist I ℝ} {S : Set (I → ℝ)} {x y : I → ℝ} {κ : ℝ}
    (hx : Chooses w (fun _ => Real.log) S x) (hS : Convex ℝ S) (hx0 : ∀ i, 0 < x i)
    (hy : y ∈ S) (hy0 : ∀ i, 0 < y i) (hκ : 0 < κ) (h : ∀ i, κ * v i ≤ w i) :
    value v y + Real.log κ ≤ value v x := by
  have h1 := hx.first_order hS (fun i => Real.differentiableAt_log (hx0 i).ne') hy
  have h2 : ∑ i, w i * (y i / x i) ≤ 1 := by
    have : ∑ i, w i * (deriv Real.log (x i) * (y i - x i)) =
        ∑ i, w i * (y i / x i) - ∑ i, w i := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Real.deriv_log]
      field_simp [(hx0 i).ne']
    rw [this, w.sum_eq_one] at h1
    linarith
  have h3 : ∀ i, v i * Real.log (y i) - v i * Real.log (x i) ≤
      w i * (y i / x i) - v i - v i * Real.log κ := by
    intro i
    have ht : 0 < y i / x i := div_pos (hy0 i) (hx0 i)
    have h4 := Real.log_le_sub_one_of_pos (mul_pos hκ ht)
    rw [Real.log_mul hκ.ne' ht.ne', Real.log_div (hy0 i).ne' (hx0 i).ne'] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (v.nonneg i)
    have h6 := mul_le_mul_of_nonneg_right (h i) ht.le
    nlinarith
  have h7 := sum_le_sum fun i (_ : i ∈ univ) => h3 i
  simp only [sum_sub_distrib, ← sum_mul, v.sum_eq_one] at h7
  unfold value
  linarith

/-- The most a budget of one can be worth is reached by dividing it by the weights. -/
theorem budget_best (v : ProbDist I ℝ) {y : I → ℝ} (hy : ∀ i, 0 < y i) (hs : ∑ i, y i ≤ 1) :
    value v y ≤ value v v := by
  have h : ∀ i, v i * Real.log (y i) - v i * Real.log (v i) ≤ y i - v i := by
    intro i
    rcases (v.nonneg i).eq_or_lt with h0 | h0
    · rw [← h0]; simp [(hy i).le]
    · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hy i) h0)) h0.le
      rw [Real.log_div (hy i).ne' h0.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h0.ne'] at h1
      linarith
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => h i
  simp only [sum_sub_distrib, v.sum_eq_one] at h2
  unfold value
  linarith

/-- **On a budget the loss is a relative entropy.** An agent with weights `w` divides by `w`.
What we lose is exactly how surprised it would be by our values. -/
theorem budget_loss {v w : ProbDist I ℝ} (hw : ∀ i, 0 < w i) :
    value v v - value v w = klDiv v w := by
  unfold value klDiv
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (v.nonneg i).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [Real.log_div h0.ne' (hw i).ne']; ring

/-- **A forgotten good gets nothing.** If a good has weight zero and what is spent on it could
go to a good that counts, no best choice spends anything on it. -/
theorem forgotten_good_vanishes [DecidableEq I] {w : ProbDist I ℝ} {S : Set (I → ℝ)} {x : I → ℝ}
    {i j : I} (hij : i ≠ j) (hx : Chooses w (fun _ => Real.log) S x) (hj : w j = 0)
    (hi : 0 < w i) (hxi : 0 < x i)
    (hmove : Function.update (Function.update x j 0) i (x i + x j) ∈ S) : x j ≤ 0 := by
  by_contra! hpos
  refine absurd (hx.2 _ hmove) (not_le.mpr (sum_lt_sum (fun k _ => ?_) ⟨i, mem_univ _, ?_⟩))
  · by_cases hki : k = i
    · subst hki
      simpa using mul_le_mul_of_nonneg_left (Real.log_le_log hxi (by linarith)) hi.le
    · by_cases hkj : k = j
      · subst hkj; simp [hj]
      · simp [hki, hkj]
  · simpa using mul_lt_mul_of_pos_left (Real.log_lt_log hxi (by linarith)) hi

/-- **A plain sum drops goods over the smallest error.** An agent that adds up two goods and
rates one higher by any amount at all spends everything on it. -/
theorem sum_drops_goods {ε : ℝ} (hε : 0 < ε) {x y : ℝ} (hy : 0 ≤ y) (hs : x + y ≤ 1)
    (hbest : ∀ x' y', 0 ≤ x' → 0 ≤ y' → x' + y' ≤ 1 →
      (1 + ε) * x' + y' ≤ (1 + ε) * x + y) : x = 1 ∧ y = 0 := by
  have h := hbest 1 0 (by norm_num) le_rfl (by norm_num)
  have h0 : y = 0 := by nlinarith
  subst h0
  exact ⟨by nlinarith, rfl⟩

/-! ### Uncertainty and room for us -/

/-- An agent unsure which weights are ours, and scoring by expectation, acts on their average. -/
theorem expected_value {K : Type*} [Fintype K] (p : ProbDist K ℝ) (W : K → ProbDist I ℝ)
    (x : I → ℝ) : ∑ k, p k * value (W k) x = value (p.bind W) x := by
  unfold value
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  change _ = (∑ k, p k * W k i) * Real.log (x i)
  rw [sum_mul]
  exact sum_congr rfl fun k _ => by ring

/-- **Taking us seriously is enough.** If the agent gives credence `p k` to the right picture
of our values, we keep at least a fraction `p k`, however wrong its other pictures are. -/
theorem kept_by_credence {K : Type*} [Fintype K] (p : ProbDist K ℝ) (W : K → ProbDist I ℝ)
    {S : Set (I → ℝ)} {x y : I → ℝ} (hx : Chooses (p.bind W) (fun _ => Real.log) S x)
    (hS : Convex ℝ S) (hx0 : ∀ i, 0 < x i) (hy : y ∈ S) (hy0 : ∀ i, 0 < y i) {k : K}
    (hk : 0 < p k) : value (W k) y + Real.log (p k) ≤ value (W k) x :=
  wrong_weights hx hS hx0 hy hy0 hk fun i =>
    single_le_sum (f := fun k => p k * W k i)
      (fun k _ => mul_nonneg (p.nonneg k) ((W k).nonneg i)) (mem_univ k)

/-- **Leave us a part to spend.** We spend a fraction `r` of the budget by our own values, and
the agent spends `z` as it likes. We keep at least a fraction `r` of the best possible, with no
assumption at all about the agent's picture of our values. -/
theorem reserve_protects (v : ProbDist I ℝ) {r : ℝ} (hr : 0 < r) {z y : I → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ i, 0 < y i) (hs : ∑ i, y i ≤ 1) :
    value v y + Real.log r ≤ value v fun i => z i + r * v i := by
  have h : ∀ i, v i * Real.log (v i) + v i * Real.log r ≤ v i * Real.log (z i + r * v i) := by
    intro i
    rcases (v.nonneg i).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [← mul_add, ← Real.log_mul h0.ne' hr.ne']
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (mul_pos h0 hr) (by linarith [hz i, mul_comm (v i) r])) h0.le
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => h i
  rw [sum_add_distrib, ← sum_mul, v.sum_eq_one, one_mul] at h2
  have h3 := budget_best v hy hs
  unfold value at h3 ⊢
  linarith

/-! ### Wrong measurements -/

/-- **A broken measure cannot take over.** Each unit spent on measure `j` shows up as `c j`
units. However large `c j` is, dividing by the weights stays best. A measure that can be
inflated without limit still attracts only its own weight. -/
theorem hack_contained (w : ProbDist I ℝ) {c y : I → ℝ} (hc : ∀ i, 0 < c i)
    (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i) (hs : ∑ i, y i ≤ 1) :
    value w (fun i => c i * y i) ≤ value w fun i => c i * w i := by
  have h := budget_best w hy hs
  unfold value at h ⊢
  have e (z : I → ℝ) (hz : ∀ i, 0 < z i) : ∑ i, w i * Real.log (c i * z i) =
      ∑ i, w i * Real.log (c i) + ∑ i, w i * Real.log (z i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Real.log_mul (hc i).ne' (hz i).ne']; ring
  rw [e y hy, e _ hw]
  linarith

/-- With a plain sum, a measure that inflates more than the others takes the whole budget. -/
theorem hack_takes_all {c x y : ℝ} (hc : 1 < c) (hy : 0 ≤ y) (hs : x + y ≤ 1)
    (hbest : ∀ x' y', 0 ≤ x' → 0 ≤ y' → x' + y' ≤ 1 → c * x' + y' ≤ c * x + y) :
    x = 1 ∧ y = 0 :=
  sum_drops_goods (ε := c - 1) (by linarith) hy hs (by simpa using hbest)

/-- **Several measures for each good.** Measure `j` is meant for the good `good j` and has
weight `ω j`. Only spending on `honest` measures reaches its good. If honest measures of each
good carry at least a fraction `κ` of the weight we give it, we keep at least `κ`. -/
theorem honest_measures {J : Type*} [Fintype J] [DecidableEq I] (v : ProbDist I ℝ)
    (ω : ProbDist J ℝ) (good : J → I) (honest : J → Prop) [DecidablePred honest] {κ : ℝ}
    (hκ : 0 < κ) (h : ∀ i, κ * v i ≤ ∑ j with honest j ∧ good j = i, ω j) {y : I → ℝ}
    (hy : ∀ i, 0 < y i) (hs : ∑ i, y i ≤ 1) :
    value v y + Real.log κ ≤ value v fun i => ∑ j with honest j ∧ good j = i, ω j := by
  have h1 := reserve_protects v hκ
    (z := fun i => ∑ j with honest j ∧ good j = i, ω j - κ * v i)
    (fun i => sub_nonneg.mpr (h i)) hy hs
  simpa using h1

/-! ### The wrong kind of value -/

/-- **If our values are not a product at all.** Suppose the agent gives every good at least `κ`
of the budget. Then anything we could value that does not object to more of a good is served at
least as well as by the best plan scaled down by `κ`. -/
theorem safe_for_any_value {U : (I → ℝ) → ℝ} (hU : Monotone U) {x y : I → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hx : ∀ i, κ ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : ∑ i, y i ≤ 1) :
    U (fun i => κ * y i) ≤ U x := by
  refine hU fun i => ?_
  have h1 : y i ≤ 1 := (single_le_sum (fun j _ => hy j) (mem_univ i)).trans hs
  exact (mul_le_of_le_one_right hκ h1).trans (hx i)

end Rati.Irrationality.WrongValues
