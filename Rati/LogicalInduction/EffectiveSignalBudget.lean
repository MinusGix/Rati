/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMoving

/-!
# Choosing a positive minimum discount from the past

First decide how far the input prices can move toward a current
witness to the opposite outcome. The shift is inversely proportional
to the past volume of all registered traders. In particular it is
fixed before observing current order sizes, which can depend on the
selected signal value without any continuity in that value.
-/

namespace Rati.LogicalInduction.Universal.Effective.Signal

open Adaptive Reader

variable {σ Φ World : Type*} {signal : ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

open Finset

/-- The expression lists actually chosen by the first registered rules.
The signal values themselves can differ when these lists agree. -/
def books (r : ℕ → σ → Policy Φ) (n : ℕ) (h : Fin n → Φ → ℚ)
    (b : σ) (i : Fin (n + 1)) : DayStrategy Φ ℚ := (r i.val b).day n h

/-- At every history some tuple of order lists can be realized densely
throughout each interior interval. -/
def Rich (signal : ℚ → σ) (r : ℕ → σ → Policy Φ) (c : ℚ) : Prop :=
  ∀ (n : ℕ) (h : Fin n → Φ → ℚ) (a : ℚ), 0 < a → a < c →
    ∃ b : σ, DenseAnswer (books r n h ∘ signal) a c (books r n h b)

structure Inputs (σ Φ : Type*) where
  signal : ℕ → ℚ → σ
  claim : ℕ → Φ
  rules : ℕ → σ → Policy Φ
  ref : Φ → ℚ
  bound : ∀ j, 0 ≤ ref j ∧ ref j ≤ 1
  top : ∀ n, ref (claim n) = 1
  opposite : ℕ → Φ → ℚ
  unit : UnitPrices opposite
  c : ℚ
  pos : 0 < c
  le : c ≤ 1

namespace Inputs

variable (z : Inputs σ Φ) {n i : ℕ}

private def extend (h : Fin n → Φ → ℚ) : Market Φ ℚ :=
  fun t => if ht : t < n then h ⟨t, ht⟩ else 0

noncomputable def pastVolume (n : ℕ) (h : Fin n → Φ → ℚ) (i : ℕ) : ℚ :=
  ∑ j ∈ range n, ((z.rules i (z.signal j (1 - extend h j (z.claim j)))).day j
    (fun k => extend h k.val)).l1Bound

theorem volume_nn (h : Fin n → Φ → ℚ) (i : ℕ) : 0 ≤ z.pastVolume n h i :=
  sum_nonneg fun _ _ => DayStrategy.l1Bound_nonneg _

theorem volume_bound (unit : UnitPrices Q) (i n : ℕ)
    {w : World} (hw : ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1) :
    ∑ j ∈ range n, dayProfit Q eval (Moving.execute z.signal z.claim (z.rules i) Q) w j ≤
      z.pastVolume n (fun k => Q k.val) i := by
  refine sum_le_sum fun j hj => ?_
  have good (k : ℕ) (lt : k < n) : extend (n := n) (fun l => Q l.val) k = Q k :=
    dite_eq_left lt
  have eq : (fun k : Fin j => extend (n := n) (fun l => Q l.val) k.val) =
      fun k => Q k.val := funext fun k => good k.val (k.isLt.trans (mem_range.mp hj))
  rw [good j (mem_range.mp hj), eq]
  apply le_trans (le_abs_self _)
  exact DayStrategy.abs_portfolioProfit_le_l1Bound _ Q eval w j unit hw

noncomputable def funds (n : ℕ) (h : Fin n → Φ → ℚ) : ℚ :=
  1 + ∑ i ∈ range (n+1), z.pastVolume n h i

theorem funds_le (h : Fin n → Φ → ℚ) (le : i ≤ n) :
    1 + z.pastVolume n h i ≤ z.funds n h :=
  add_le_add_right (single_le_sum (fun j _ => z.volume_nn h j)
    (mem_range.mpr (Nat.lt_succ_of_le le))) _

theorem one_le_funds (h : Fin n → Φ → ℚ) : 1 ≤ z.funds n h :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => z.volume_nn h j)

/-- The weight placed on the opposite outcome, computed from the
published history and the list of registered readers. -/
noncomputable def weight (n : ℕ) (h : Fin n → Φ → ℚ) : ℚ :=
  z.c / 2 * (1/2 : ℚ)^n / z.funds n h

theorem weight_pos (h : Fin n → Φ → ℚ) : 0 < z.weight n h :=
  div_pos (mul_pos (half_pos z.pos) (by positivity))
    (zero_lt_one.trans_le (z.one_le_funds h))

theorem weight_small (h : Fin n → Φ → ℚ) : z.weight n h ≤ z.c / 2 :=
  (div_le_self (mul_nonneg (half_pos z.pos).le (by positivity)) (z.one_le_funds h)).trans
    (mul_le_of_le_one_right (half_pos z.pos).le (pow_le_one₀ (by norm_num) (by norm_num)))

theorem weight_cost (h : Fin n → Φ → ℚ) :
    z.weight n h * z.funds n h ≤ (1/2 : ℚ)^n := by
  rw [weight, div_mul_cancel₀ _ (zero_lt_one.trans_le (z.one_le_funds h)).ne']
  exact mul_le_of_le_one_left (by positivity) (by linarith [z.le])

theorem weight_le (h : Fin n → Φ → ℚ) : z.weight n h ≤ (1/2 : ℚ)^n :=
  (le_mul_of_one_le_right (z.weight_pos h).le (z.one_le_funds h)).trans (z.weight_cost h)

theorem affordable (unit : UnitPrices Q) (le : i ≤ n)
    {w : World} (hw : ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1) :
    z.weight n (fun k => Q k.val) *
      (1 + ∑ j ∈ range n, dayProfit Q eval (Moving.execute z.signal z.claim (z.rules i) Q) w j)
      ≤ (1/2 : ℚ)^n :=
  (mul_le_mul_of_nonneg_left
    ((add_le_add_right (z.volume_bound unit i n hw) _).trans (z.funds_le _ le))
    (z.weight_pos _).le).trans (z.weight_cost _)

theorem room (h : Fin n → Φ → ℚ) : z.weight n h < z.c :=
  (z.weight_small h).trans_lt (half_lt_self z.pos)

end Inputs

/-- A discount floor can either be computed from past volume or fixed
in advance when the signal depends on the day. -/
structure Plan (σ Φ : Type*) extends Inputs σ Φ where
  weight : (n : ℕ) → (Fin n → Φ → ℚ) → ℚ
  weight_nn : ∀ {n} h, 0 ≤ weight n h
  weight_small : ∀ {n} h, weight n h ≤ c / 2
  dense : ∀ n h, ∃ b, DenseAnswer (books rules n h ∘ signal n)
    (weight n h * (1 - opposite n (claim n))) c (books rules n h b)

namespace Plan

variable (z : Plan σ Φ) {n i : ℕ}

theorem weight_half (h : Fin n → Φ → ℚ) : z.weight n h ≤ 1 / 2 :=
  (z.weight_small h).trans (by linarith [z.le])

def floor (n : ℕ) (h : Fin n → Φ → ℚ) :=
  z.weight n h * (1 - z.opposite n (z.claim n))

theorem floor_nn (h : Fin n → Φ → ℚ) : 0 ≤ z.floor n h :=
  mul_nonneg (z.weight_nn h) (sub_nonneg.mpr (z.unit n _).2)

theorem floor_le (h : Fin n → Φ → ℚ) : z.floor n h ≤ z.weight n h :=
  mul_le_of_le_one_right (z.weight_nn h) (sub_le_self _ (z.unit n _).1)

theorem room (h : Fin n → Φ → ℚ) : z.floor n h < z.c :=
  (z.floor_le h).trans_lt ((z.weight_small h).trans_lt (half_lt_self z.pos))

noncomputable def answer (n : ℕ) (h : Fin n → Φ → ℚ) : σ :=
  (z.dense n h).choose

theorem available (h : Fin n → Φ → ℚ) :
    DenseAnswer (books z.rules n h ∘ z.signal n) (z.floor n h) z.c
      (books z.rules n h (z.answer n h)) :=
  (z.dense n h).choose_spec

noncomputable def book (n : ℕ) (h : Fin n → Φ → ℚ) (i : ℕ) : DayStrategy Φ ℚ :=
  (z.rules i (z.answer n h)).day n h

theorem book_rank (n : ℕ) (h : Fin n → Φ → ℚ) (i : ℕ) : (z.book n h i).rank ≤ n :=
  (z.rules i _).causal n h

end Plan

end Rati.LogicalInduction.Universal.Effective.Signal
