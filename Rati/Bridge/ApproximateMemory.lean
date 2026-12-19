/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Bridge.TemporalCompression
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-!
# Uniform regret after arbitrary continuations

An ordered pair of plans can serve as a query. Its signed payoff gap
is positive when the first plan wins. A single choice is charged at an
arbitrary stopping time. See `docs/APPROXIMATE_MEMORY.md`.
-/

@[expose] public section

namespace Rati.Bridge.ApproximateMemory

open Rati.Physics Rati.Bridge.TemporalCompression

variable {X Q M R : Type}

section Regret

variable [LinearOrder R] [Neg R]

/-- Choosing true takes the first option. A loss of exactly ε is allowed. -/
def Accept (ε d : R) (take : Bool) : Prop := if take then -ε ≤ d else d ≤ ε

private theorem shared {ε a b : R} {choice : Bool} (ha : Accept ε a choice)
    (hb : Accept ε b choice) (high : ε < a) : -ε ≤ b := by
  cases choice
  · exact (high.not_ge ha).elim
  · exact hb

/-- A one-shot decision task. The decoder receives the whole delay z.
The online problem below has to process that delay one event at a time. -/
def delayed (d : List X → Q → R) (ε : R) :
    DecisionTask (List X × Q) (List X) Unit Bool where
  see := ⟨fun _ _ => ()⟩
  accepts q h := Accept ε (d (h ++ q.1) q.2)

/-- Every possible common delay must leave a shared acceptable action.
Both orders of the two histories are tested. -/
def Safe (d : List X → Q → R) (ε : R) (store : List X → M) : Prop :=
  ∀ h k, store h = store k → ∀ z q, ε < d (h ++ z) q → -ε ≤ d (k ++ z) q

theorem delayed_iff (d : List X → Q → R) (ε : R) (store : List X → M) :
    (delayed d ε).Works store ↔ Safe d ε store := by
  classical
  constructor
  · rintro ⟨read, ok⟩ h k eq z q high
    have a : Accept ε (d (h ++ z) q) (read (store h) (z, q) ()) := ok (z, q) h
    have b : Accept ε (d (k ++ z) q) (read (store k) (z, q) ()) := ok (z, q) k
    rw [eq] at a
    exact shared a b high
  · intro safe
    apply ((delayed d ε).works_iff_cells store).mpr
    rintro m ⟨z, q⟩ _
    by_cases forced : ∃ h, store h = m ∧ ε < d (h ++ z) q
    · obtain ⟨h, he, high⟩ := forced
      exact ⟨true, fun k hk _ => safe h k (he.trans hk.symm) z q high⟩
    · exact ⟨false, fun h he _ => le_of_not_gt fun high => forced ⟨h, he, high⟩⟩

/-- One decoder, valid at every finite history with no free clock. -/
def Within (d : List X → Q → R) (ε : R) (store : List X → M) : Prop :=
  ∃ read : M → Q → Bool, ∀ h q, Accept ε (d h q) (read (store h) q)

theorem within_iff {store : List X → M} (u : Updatable store) (d : List X → Q → R) (ε : R) :
    Within d ε store ↔ Safe d ε store := by
  constructor
  · rintro ⟨read, ok⟩ h k eq z q high
    have a := ok (h ++ z) q
    have b := ok (k ++ z) q
    rw [u.append eq z] at a
    exact shared a b high
  · intro h
    obtain ⟨read, ok⟩ := (delayed_iff d ε store).mpr h
    refine ⟨fun m q => read m ([], q) (), fun i q => ?_⟩
    simpa [delayed] using ok ([], q) i

/-- The safe partition must be preserved by each common next input. -/
theorem fits_iff (d : List X → Q → R) (ε : R) (n : ℕ) :
    (∃ store : List X → Fin n, Updatable store ∧ Within d ε store) ↔
      ∃ store : List X → Fin n, Safe d ε store ∧
        ∀ h k, store h = store k → ∀ x, store (h ++ [x]) = store (k ++ [x]) := by
  constructor
  · rintro ⟨store, u, ok⟩
    exact ⟨store, (within_iff u d ε).mp ok, (updatable_iff store).mp u⟩
  · rintro ⟨store, safe, step⟩
    have u := (updatable_iff store).mpr step
    exact ⟨store, u, (within_iff u d ε).mpr safe⟩

/-- Price queries test the value at every possible threshold. -/
def offer [Sub R] (v : List X → R) (h : List X) (price : R) := v h - price

end Regret

section Prices

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For arbitrary prices, a shared code needs diameter at most 2ε on
every delayed value. The midpoint of two values witnesses a violation. -/
theorem safe_offer_iff (v : List X → R) (ε : R) (store : List X → M) :
    Safe (offer v) ε store ↔
      ∀ h k, store h = store k → ∀ z, v (h ++ z) ≤ v (k ++ z) + 2 * ε := by
  constructor
  · intro safe h k eq z
    by_contra! high
    have low := safe h k eq z ((v (h ++ z) + v (k ++ z)) / 2)
      (by unfold offer; linarith)
    unfold offer at low
    linarith
  · intro close h k eq z q high
    unfold offer at *
    linarith only [close h k eq z, high]

/-- Rounding at each step is safe if the error budget is invariant.
The recurrence can be a bound on any nonnegative state error. -/
theorem uniform_error (err : List X → R) {ρ δ ε : R} (initial : err [] ≤ ε)
    (step : ∀ h x, err (h ++ [x]) ≤ ρ * err h + δ)
    (mono : 0 ≤ ρ) (budget : ρ * ε + δ ≤ ε) (h : List X) : err h ≤ ε := by
  induction h using List.reverseRecOn with
  | nil => exact initial
  | append_singleton h x ih =>
    exact (step h x).trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih mono) δ).trans budget)

/-- An estimate with bounded initial error and a local update guarantee
can answer all future price queries with the same regret budget. -/
theorem within_of_rounding (v : List X → R) (store : List X → M) (estimate : M → R)
    {ρ δ ε : R} (initial : |v [] - estimate (store [])| ≤ ε)
    (step : ∀ h x, |v (h ++ [x]) - estimate (store (h ++ [x]))| ≤
      ρ * |v h - estimate (store h)| + δ)
    (mono : 0 ≤ ρ) (budget : ρ * ε + δ ≤ ε) : Within (offer v) ε store := by
  classical
  refine ⟨fun m p => decide (p ≤ estimate m), fun h p => ?_⟩
  have bound := abs_le.mp (uniform_error (fun k => |v k - estimate (store k)|)
    initial step mono budget h)
  simp only [Accept, offer, decide_eq_true_eq]
  split <;> linarith

end Prices

section Repeated

/-- Regret relative to choosing the better action at this history. -/
def loss (gap : ℚ) (take : Bool) : ℚ := if take then max 0 (-gap) else max 0 gap

/-- Repeat a query with one observation between successive decisions.
The choices do not affect the exogenous stream. -/
def repeatedLoss (d : List X → Q → ℚ) (store : List X → M) (read : M → Q → Bool)
    (x : X) (q : Q) (h : List X) : ℕ → ℚ
  | 0 => 0
  | t + 1 => repeatedLoss d store read x q h t +
      loss (d (h ++ List.replicate t x) q) (read (store (h ++ List.replicate t x)) q)

/-- If some input preserves all stakes, any unavoidable strict mistake
can be repeated. One of two fixed histories incurs linear regret at
each horizon, even when the reader alternates its answers. -/
theorem linear_loss {store : List X → M} (u : Updatable store)
    (d : List X → Q → ℚ) (x : X) (idle : ∀ h q, d (h ++ [x]) q = d h q)
    (bad : ¬ Within d 0 store) :
    ∃ h k q, ∃ c : ℚ, 0 < c ∧ ∀ (read : M → Q → Bool) (t : ℕ),
      c * t ≤ repeatedLoss d store read x q h t ∨
      c * t ≤ repeatedLoss d store read x q k t := by
  have conflict := mt (within_iff u d 0).mpr bad
  unfold Safe at conflict
  push Not at conflict
  obtain ⟨a, b, eq, z, q, high, low⟩ := conflict
  rw [neg_zero] at low
  let h := a ++ z
  let k := b ++ z
  let margin := min (d h q) (-d k q)
  have same : store h = store k := u.append eq z
  have constant (w : List X) (t : ℕ) : d (w ++ List.replicate t x) q = d w q := by
    induction t with
    | zero => simp
    | succ t ih => rw [List.replicate_succ', ← List.append_assoc, idle, ih]
  refine ⟨h, k, q, margin / 2, half_pos (lt_min high (neg_pos.mpr low)), ?_⟩
  intro read t
  have total : margin * t ≤ repeatedLoss d store read x q h t +
      repeatedLoss d store read x q k t := by
    induction t with
    | zero => simp [repeatedLoss]
    | succ t ih =>
      rw [repeatedLoss, repeatedLoss, constant, constant, u.append same, Nat.cast_succ]
      have bound (b : Bool) : margin ≤ loss (d h q) b + loss (d k q) b := by
        cases b
        · exact (min_le_left _ _).trans ((le_max_right _ _).trans
            (le_add_of_nonneg_right (le_max_left _ _)))
        · exact (min_le_right _ _).trans ((le_max_right _ _).trans
            (le_add_of_nonneg_left (le_max_left _ _)))
      linarith only [ih, bound (read (store (k ++ List.replicate t x)) q)]
  by_contra! both
  linarith only [both.1, both.2, total]

end Repeated

end Rati.Bridge.ApproximateMemory
