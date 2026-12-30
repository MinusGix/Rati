/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Irrationality.GeometricChoice
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# When values bargain inside one agent

With logarithmic tastes over several goods, the weighted geometric choice is a market in
which each value holds its weight as money. Two properties that bargaining lacks in general
hold when a single resource is divided. Remaining distaste can be settled by paid trade.
See `docs/DISTASTE_AND_TRADE.md`.
-/

namespace Rati.Irrationality.Geometric

open Rati.Learning Set Filter Topology

/-! ### Net weights and prices -/

variable {J : Type*} [Fintype J]

/-- Spending a budget `B` at prices `p` on goods with positive weights `n`, it is best to spend
in proportion to the weights. With `p = 1` this divides a resource by net weight. -/
theorem spend_by_weight {n p x : J → ℝ} {B : ℝ} (hn : ∀ j, 0 < n j) (hp : ∀ j, 0 < p j)
    (hB : 0 < B) (hx : ∀ j, 0 < x j) (hbudget : ∑ j, p j * x j ≤ B) :
    ∑ j, n j * Real.log (x j) ≤ ∑ j, n j * Real.log (n j * B / ((∑ k, n k) * p j)) := by
  rcases isEmpty_or_nonempty J with h | h
  · simp
  have hN : 0 < ∑ k, n k := Finset.sum_pos (fun k _ => hn k) Finset.univ_nonempty
  have key : ∀ j, n j * Real.log (x j) ≤ n j * Real.log (n j * B / ((∑ k, n k) * p j)) +
      ((∑ k, n k) / B * (p j * x j) - n j) := by
    intro j
    have hz : 0 < n j * B / ((∑ k, n k) * p j) :=
      div_pos (mul_pos (hn j) hB) (mul_pos hN (hp j))
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hx j) hz)
    rw [Real.log_div (hx j).ne' hz.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hn j).le
    have e : n j * (x j / (n j * B / ((∑ k, n k) * p j)) - 1) =
        (∑ k, n k) / B * (p j * x j) - n j := by
      have := (hn j).ne'
      have := (hp j).ne'
      field_simp
    linarith
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left hbudget (div_pos hN hB).le
  rw [div_mul_cancel₀ _ hB.ne'] at h2
  linarith

/-- **A small taste can vanish.** If distaste outweighs the weight behind a good, so that its
net weight is negative, shrinking it always raises the score, with nobody gaining from it. -/
theorem disliked_good_vanishes [DecidableEq J] {n x : J → ℝ} {j : J} (hn : n j < 0)
    {t : ℝ} (ht : 0 < t) (htx : t < x j) :
    ∑ k, n k * Real.log (x k) < ∑ k, n k * Real.log (Function.update x j t k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  have e : ∑ k ∈ Finset.univ.erase j, n k * Real.log (Function.update x j t k) =
      ∑ k ∈ Finset.univ.erase j, n k * Real.log (x k) :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [e]
  have := mul_lt_mul_of_neg_left (Real.log_lt_log ht htx) hn
  linarith

section Market

variable {I : Type*} [Fintype I]

/-- The price of good `j`: total weight placed on it, per unit available. -/
noncomputable def price (w : ProbDist I ℝ) (β : I → J → ℝ) (T : J → ℝ) (j : J) : ℝ :=
  (∑ i, w i * β i j) / T j

/-- Value `i` receives its share of the weight placed on good `j`. -/
noncomputable def allot (w : ProbDist I ℝ) (β : I → J → ℝ) (T : J → ℝ) (i : I) (j : J) : ℝ :=
  w i * β i j / price w β T j

variable {w : ProbDist I ℝ} {β : I → J → ℝ} {T : J → ℝ}

omit [Fintype J] in
/-- Everything available is handed out. -/
theorem allot_sum (hpos : ∀ j, 0 < ∑ i, w i * β i j) (j : J) :
    ∑ i, allot w β T i j = T j := by
  unfold allot price
  rw [← Finset.sum_div, div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self (hpos j).ne',
    mul_one]

/-- The allotment is the agent's best choice among all divisions of every good. -/
theorem allot_best (hw : ∀ i, 0 < w i) (hβ : ∀ i j, 0 < β i j) (hT : ∀ j, 0 < T j)
    {x : I → J → ℝ} (hx : ∀ i j, 0 < x i j) (hfeas : ∀ j, ∑ i, x i j ≤ T j) :
    ∑ i, w i * ∑ j, β i j * Real.log (x i j) ≤
      ∑ i, w i * ∑ j, β i j * Real.log (allot w β T i j) := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := spend_by_weight (n := fun i => w i * β i j) (p := fun _ => 1) (x := fun i => x i j)
    (fun i => mul_pos (hw i) (hβ i j)) (fun _ => one_pos) (hT j) (fun i => hx i j)
    (by simpa using hfeas j)
  convert h using 4 with i
  unfold allot price
  rw [div_div_eq_mul_div, mul_one]

/-- **The bargain is a market.** At these prices the allotment of value `i` costs exactly its
weight, and `i` could not do better, by its own tastes, with that budget. -/
theorem allot_is_market (hw : ∀ i, 0 < w i) (hβ : ∀ i j, 0 < β i j) (hβ1 : ∀ i, ∑ j, β i j = 1)
    (hT : ∀ j, 0 < T j) (i : I) :
    ∑ j, price w β T j * allot w β T i j = w i ∧
      ∀ x : J → ℝ, (∀ j, 0 < x j) → ∑ j, price w β T j * x j ≤ w i →
        ∑ j, β i j * Real.log (x j) ≤ ∑ j, β i j * Real.log (allot w β T i j) := by
  have hp j : 0 < price w β T j :=
    div_pos (Finset.sum_pos (fun k _ => mul_pos (hw k) (hβ k j)) ⟨i, Finset.mem_univ i⟩) (hT j)
  constructor
  · have e j : price w β T j * allot w β T i j = w i * β i j :=
      mul_div_cancel₀ _ (hp j).ne'
    simp only [e, ← Finset.mul_sum, hβ1, mul_one]
  · intro x hx hb
    have h := spend_by_weight (hβ i) hp (hw i) hx hb
    rw [hβ1] at h
    convert h using 4 with j
    unfold allot
    rw [one_mul, mul_comm (w i)]

end Market

/-! ### More resources -/

/-- **More never hurts when one resource is divided.** Our amount `h` is best for the total
`T` and `h'` for a larger `T'`. If the other value is strictly concave then `h ≤ h'`. -/
theorem more_never_hurts {u v : ℝ → ℝ} {T T' h h' : ℝ} (hv : StrictConcaveOn ℝ (Ici 0) v)
    (hT : T < T') (hh : h ∈ Icc 0 T) (hh' : h' ∈ Icc 0 T')
    (hbest : ∀ s ∈ Icc 0 T, u s + v (T - s) ≤ u h + v (T - h))
    (hbest' : ∀ s ∈ Icc 0 T', u s + v (T' - s) ≤ u h' + v (T' - h')) : h ≤ h' := by
  by_contra! hlt
  have h1 := hbest h' ⟨hh'.1, by linarith [hh.2]⟩
  have h2 := hbest' h ⟨hh.1, by linarith [hh.2]⟩
  set lo := T - h
  set hi := T' - h'
  have hlohi : 0 < hi - lo := by simp only [lo, hi]; linarith
  let l := (h - h') / (hi - lo)
  have hl0 : 0 < l := div_pos (by linarith) hlohi
  have hl1 : 0 < 1 - l := by
    have : l < 1 := (div_lt_one hlohi).mpr (by simp only [lo, hi]; linarith)
    linarith
  have hlm : l * (hi - lo) = h - h' := div_mul_cancel₀ _ hlohi.ne'
  have mlo : lo ∈ Ici (0 : ℝ) := by simp only [lo, mem_Ici]; linarith [hh.2]
  have mhi : hi ∈ Ici (0 : ℝ) := by simp only [hi, mem_Ici]; linarith [hh'.2]
  have hne : lo ≠ hi := by linarith [hlohi] |> fun h : lo < hi => h.ne
  have s1 := hv.2 mlo mhi hne hl1 hl0 (by ring)
  have s2 := hv.2 mlo mhi hne hl0 hl1 (by ring)
  simp only [smul_eq_mul] at s1 s2
  have e1 : (1 - l) * lo + l * hi = T - h' := by
    have : (1 - l) * lo + l * hi = lo + l * (hi - lo) := by ring
    rw [this, hlm]
    simp only [lo]
    ring
  have e2 : l * lo + (1 - l) * hi = T' - h := by
    have : l * lo + (1 - l) * hi = hi - l * (hi - lo) := by ring
    rw [this, hlm]
    simp only [hi]
    ring
  rw [e1] at s1
  rw [e2] at s2
  linarith

/-- **In general it can.** With equal weights and no conflict we have everything we want. A new
opportunity for the other value, which only adds options, then costs us almost half. -/
theorem more_can_hurt {f : Fin 2 → ℝ} (hf : ∀ i, 0 < f i) (hf1 : ∀ i, f i ≤ 1 / 2) :
    let S : Set (Fin 2 → ℝ) := {y | y 0 ≤ 1 ∧ y 1 ≤ 1}
    let S' : Set (Fin 2 → ℝ) := {y | y 0 ≤ 1 ∧ y 0 + y 1 / 10 ≤ 11 / 10}
    let w := pair (1 / 2) (by norm_num) (by norm_num)
    S ⊆ S' ∧ Best w f S ![1, 1] ∧ Best w f S' ![11 / 20, 11 / 2] := by
  intro S S' w
  have m0 : max (1 : ℝ) (f 0) = 1 := max_eq_left (by linarith [hf1 0])
  have m1 : max (1 : ℝ) (f 1) = 1 := max_eq_left (by linarith [hf1 1])
  have m2 : max (11 / 20 : ℝ) (f 0) = 11 / 20 := max_eq_left (by linarith [hf1 0])
  have m3 : max (11 / 2 : ℝ) (f 1) = 11 / 2 := max_eq_left (by linarith [hf1 1])
  refine ⟨fun y hy => ⟨hy.1, by linarith [hy.1, hy.2]⟩, best_of_prices hf ?_ ?_,
    best_of_prices hf ?_ ?_⟩
  · simp [S]
  · rintro y ⟨h0, h1⟩
    simp only [w, Fin.sum_univ_two, pair, Matrix.cons_val_zero, Matrix.cons_val_one, m0, m1]
    linarith
  · simp only [S', mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rintro y ⟨-, h1⟩
    simp only [w, Fin.sum_univ_two, pair, Matrix.cons_val_zero, Matrix.cons_val_one, m2, m3]
    linarith

/-! ### Trading over what remains -/

/-- **Some trade always helps both.** We are at our own best level `s` of an activity that the
other value dislikes. It can pay `t` out of its holdings. Then some small reduction with a
small payment leaves both strictly better off. -/
theorem small_trade_exists {u gain cost distaste : ℝ → ℝ} {s m k d : ℝ}
    (hu : HasDerivAt u 0 s) (hgain : HasDerivAt gain m 0) (hcost : HasDerivAt cost k 0)
    (hdis : HasDerivAt distaste d s) (hm : 0 < m) (hk : 0 < k) (hd : 0 < d) :
    ∃ ε > 0, ∃ t > 0, u s + gain 0 < u (s - ε) + gain t ∧
      -distaste s - cost 0 < -distaste (s - ε) - cost t := by
  let r := d / (2 * k)
  have hr : 0 < r := div_pos hd (by linarith)
  have p1 : HasDerivAt (fun ε : ℝ => s - ε) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_sub s
  have p2 : HasDerivAt (fun ε : ℝ => r * ε) r 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul r
  have at1 {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' s) :
      HasDerivAt (fun ε => f (s - ε)) (f' * -1) 0 :=
    HasDerivAt.comp (h₂ := f) (h := fun ε : ℝ => s - ε) 0 (by simpa using hf) p1
  have at2 {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
      HasDerivAt (fun ε => f (r * ε)) (f' * r) 0 :=
    HasDerivAt.comp (h₂ := f) (h := fun ε : ℝ => r * ε) 0 (by simpa using hf) p2
  have up {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hpos : 0 < f') :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), f 0 < f ε := by
    filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos),
      self_mem_nhdsWithin] with ε h1 h2
    have h2 : 0 < ε := h2
    simp only [zero_add, smul_eq_mul] at h1
    linarith [(mul_pos_iff_of_pos_left (inv_pos.mpr h2)).mp h1]
  have a1 := up ((at1 hu).fun_add (at2 hgain)) (by nlinarith [mul_pos hm hr])
  have a2 := up ((at1 hdis).fun_neg.fun_sub (at2 hcost)) (by
    have : k * r = d / 2 := by
      dsimp only [r]
      field_simp
    linarith)
  obtain ⟨ε, h1, h2, h3⟩ := (a1.and (a2.and self_mem_nhdsWithin)).exists
  have h3 : 0 < ε := h3
  exact ⟨ε, h3, r * ε, mul_pos hr h3, by simpa using h1, by simpa using h2⟩

/-- **What trade pays.** Giving up an activity costs us `L` and is worth `D` to the other
value. Splitting the surplus equally by the product rule, the payment is `(L + D) / 2`.
We gain `(D - L) / 2`. So overstating distaste costs its owner, while provoking it pays. -/
theorem trade_payment (L D t : ℝ) :
    (t - L) * (D - t) ≤ ((L + D) / 2 - L) * (D - (L + D) / 2) ∧
      (L + D) / 2 - L = (D - L) / 2 := by
  constructor
  · nlinarith [sq_nonneg (t - (L + D) / 2)]
  · ring

end Rati.Irrationality.Geometric
