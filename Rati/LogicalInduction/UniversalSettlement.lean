/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPool

/-!
# An exact score at each possible settlement

At a fixed horizon the gross bound is tested against *every* trader
that has maintained its loss floor through that horizon. A different
expert may win at every horizon. The pooled learner dominates a weighted
sum of reciprocal guarantees, even on such individual dates.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}

/-- One unit of initial cash plus gains realized by revaluation before day `n`. -/
def marked (P : Market Φ R) (H : Trader Φ R) (n : ℕ) :=
  1 + ∑ i ∈ Finset.range n, tick P i (H i)

section
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem marked_value (P : Market Φ R) (eval : World → Φ → R)
    (H : Trader Φ R) (w : World) (n : ℕ) :
    1 + worldProfit P eval (rebalance H) w n =
      value (eval w) (H n) - (value (P n) (H n) - marked P H n) := by
  rw [accounting, profit_value, marked]
  ring

theorem marked_succ (P : Market Φ R) (H : Trader Φ R) (n : ℕ) :
    marked P H (n + 1) = value (P (n + 1)) (H n) - (value (P n) (H n) - marked P H n) := by
  rw [marked, Finset.sum_range_succ, tick, marked]
  ring

end

/-- Every actual portfolio has a nonnegative payout above its
funding requirement, even before converting it to unit positions. -/
theorem funded_floor {H : Trader Φ R}
    (risk : ∀ w ∈ W.atDay i, -1 ≤ worldProfit P eval (rebalance H) w i) :
    ∀ w ∈ W.atDay i, value (P i) (H i) - marked P H i ≤ value (eval w) (H i) := by
  intro w hw
  have h := neg_le_iff_add_nonneg'.mp (risk w hw)
  rwa [marked_value, sub_nonneg] at h

theorem Funded.marked (cert : Funded W eval P u a) {H : Trader Φ R}
    (risk : ∀ i < n, ∀ w ∈ W.atDay i, -1 ≤ worldProfit P eval (rebalance H) w i) :
    u n * marked P H n ≤ u 0 := by
  induction n with
  | zero => simp [Universal.marked]
  | succ i ih =>
    have next := cert.carry _ _ _ (funded_floor (risk i (Nat.lt_succ_self _)))
    rw [marked_succ]
    rw [sub_sub_cancel] at next
    exact next.trans (ih fun _ h => risk _ (Nat.lt_succ_of_lt h))

/-- A settlement guarantee at a *single* date. No lower bound on
other dates' reciprocal guarantees is required. -/
def PaysAt (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (n : ℕ) (weight credit : R) : Prop :=
  ∀ q b, (∀ v ∈ W.atDay n, b ≤ value (eval v) q) →
    ∀ w ∈ W.atDay n, credit * (value (eval w) q - b) ≤ weight * (value (P n) q - b)

theorem Funded.gross (cert : Funded W eval P u a) (pos : 0 < c)
    (paid : PaysAt W eval P n (u n) c) : GrossAt W eval P n (u 0 / c) := by
  intro T risk w hw
  let H := holdings T
  have eq : rebalance H = T := rebalance_holdings T
  rw [← eq] at risk ⊢
  have lim := paid _ _ (funded_floor (risk n le_rfl)) w hw
  rw [sub_sub_cancel] at lim
  rw [le_div_iff₀' pos, marked_value]
  exact lim.trans (cert.marked (fun i hi => risk i hi.le))

theorem Rates.gross_iff (best : Rates W eval P r) (ok : Admissible W eval P)
    (one : 1 ≤ G) :
    GrossAt W eval P n G ↔ PaysAt W eval P n (balance r n) (1/G) := by
  have pos := zero_lt_one.trans_le one
  constructor
  · intro cap q b low w hw
    have paid := centered_floor_iff.mp (best.center_at ok one cap) q b low w hw
    rw [sub_add_cancel, mul_assoc] at paid
    rwa [one_div, inv_mul_eq_div, div_le_iff₀' pos]
  intro paid
  simpa only [balance_zero, one_div, inv_inv] using
    (best.funded_zero ok).gross (one_div_pos.mpr pos) paid

/-- Credit at this horizon only. An expert that has already failed
or will fail later can still contribute. -/
def CreditAt (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (n : ℕ) (a : R) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ (0 < a → GrossAt W eval P n (1/a))

theorem CreditAt.pays (earned : CreditAt W eval P n a)
    (ok : Admissible W eval P) (best : Rates W eval P r) :
    PaysAt W eval P n (balance r n) a := by
  rcases earned.1.eq_or_lt with eq | pos
  · subst a; exact (best.funded_zero ok).settle n
  have one : 1 ≤ 1/a := by rw [le_div_iff₀ pos, one_mul]; exact earned.2.1
  simpa only [one_div, inv_inv] using (best.gross_iff ok one).mp (earned.2.2 pos)

section Mixture
variable {ι : Type*} [Fintype ι] {M : ι → Market Φ R} {rate : ι → ℕ → R} {π S : ι → R}

/-- Pool any normalized reserves with a settlement guarantee at this
date. The reserves need not come from optimal overnight discounts. -/
theorem pool_gross {U : ι → ℕ → R} {s : ι → R}
    (funded : ∀ j, Funded W eval (M j) (U j) (s j)) (first : ∀ j, U j 0 = 1)
    (prior : ∀ j, 0 ≤ π j) (settle : ∀ j, PaysAt W eval (M j) n (U j n) (S j))
    (pos : 0 < ∑ j, π j * S j) :
    GrossAt W eval (pool M (fun j i => π j * U j i)) n ((∑ j, π j) / (∑ j, π j * S j)) := by
  have cert := Funded.pool fun j => (funded j).scale (prior j)
  let w (j) (i) := π j * U j i
  have nn (j) : 0 ≤ w j n := mul_nonneg (prior j) ((funded j).nonneg n)
  have paid : PaysAt W eval (pool M w) n (∑ j, w j n) (∑ j, π j * S j) := by
    intro q b low v hv
    rw [pool_value _ _ _ nn, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold w
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (settle j _ _ low v hv) (prior j)
  simpa only [first, mul_one, w] using cert.gross pos paid

/-- The same mixture dominates the reciprocal credit for *each*
settlement date. The credits need never be given to the learner. -/
theorem aggregate_gross (ok : ∀ j, Admissible W eval (M j))
    (best : ∀ j, Rates W eval (M j) (rate j)) (prior : ∀ j, 0 ≤ π j)
    (earned : ∀ j, CreditAt W eval (M j) n (S j)) (pos : 0 < ∑ j, π j * S j) :
    GrossAt W eval (aggregate M π rate) n ((∑ j, π j) / (∑ j, π j * S j)) :=
  pool_gross (fun j => (best j).funded_zero (ok j)) (fun _ => balance_zero _) prior
    (fun j => (earned j).pays (ok j) (best j)) pos

end Mixture

end Rati.LogicalInduction.Universal
