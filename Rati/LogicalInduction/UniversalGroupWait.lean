/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupTrial
import Mathlib.Computability.PartrecCode

/-!
# Finite tests that force another revision

On a finite list, wait until every subset is correctly priced on that
list. Obtain a bound on the input coordinates needed to fix all these
runs through the waiting date. For any new index beyond that bound,
choose its membership against its current quote. The next successful
test must pay for a revision of at least a quarter of the signal.

Only the act of finding the finite bound needs to be programmable.
The choice of membership is made in the impossibility proof.
-/

namespace Rati.LogicalInduction.Universal.Groups.Trial

open Finset
open Nat.Partrec (Code)
open Encodable (encode)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {D : (ℕ → R) → Market ℕ R} {a : Trial}
  {i j n k t : ℕ} {F G : Finset ℕ} {xs : List ℕ}

/-- At date i all finite tests on xs pass. The first n inputs fix the
previous forecasts for all these tests, including the forecast at i. -/
structure Ready (a : Trial) (D : (ℕ → R) → Market ℕ R) (xs : List ℕ) (i n : ℕ) : Prop where
  started : a.start ≤ i
  beyond : ∀ j ∈ xs, j < i
  next : i < n
  large : a.steps ≤ n
  accurate : ∀ F ⊆ xs.toFinset, ∀ j ∈ xs, a.steps ≤ j →
    |a.run D F i j - (if j ∈ F then Coding.mass R a.steps else 0)| ≤
      Coding.mass R a.steps / 4
  fixed : ∀ F ⊆ xs.toFinset, ∀ G : Finset ℕ, (∀ j < n, j ∈ F ↔ j ∈ G) → ∀ t ≤ i,
    a.run D F t = a.run D G t

/-- The waiting program may diverge on lists outside the promise. -/
def Waits (a : Trial) (D : (ℕ → R) → Market ℕ R) (S : Set (Finset ℕ)) (c : Code) : Prop :=
  ∀ xs : List ℕ, Allowed S xs.toFinset → ∃ n ∈ c.eval (encode xs), ∃ i, a.Ready D xs i n

/-- A subset of the current list forces at least a quarter-signal
of movement per entry by any date satisfying the test. -/
def Charged (a : Trial) (D : (ℕ → R) → Market ℕ R) (xs : List ℕ) : Prop :=
  ∃ F ⊆ xs.toFinset, ∀ i n, a.Ready D xs i n → ∃ f : ℕ → ℕ,
    (xs.length : R) * (Coding.mass R a.steps / 4) ≤
      ∑ t ∈ Ico a.start i, |a.run D F (t + 1) (f t) - a.run D F t (f t)|

theorem charged_nil (a : Trial) (D : (ℕ → R) → Market ℕ R) : a.Charged D [] := by
  refine ⟨∅, empty_subset _, fun _ _ _ => ⟨fun _ => 0, ?_⟩⟩
  simp only [List.length_nil, Nat.cast_zero, zero_mul]
  exact sum_nonneg fun _ _ => abs_nonneg _

private theorem extend_sum {P Q : Market ℕ R} {s : ℕ} {c e : R}
    (f : ℕ → ℕ) (before : s ≤ i) (after : i ≤ k)
    (same : ∀ t ≤ i, P t = Q t)
    (paid : c ≤ ∑ t ∈ Ico s i, |P (t + 1) (f t) - P t (f t)|)
    (move : e ≤ |Q k j - Q i j|) :
    ∃ h : ℕ → ℕ, c + e ≤ ∑ t ∈ Ico s k, |Q (t + 1) (h t) - Q t (h t)| := by
  let h (t : ℕ) := if t < i then f t else j
  refine ⟨h, ?_⟩
  rw [← sum_Ico_consecutive _ before after]
  apply add_le_add
  · refine paid.trans_eq (sum_congr rfl fun t ht => ?_)
    have lt := (mem_Ico.mp ht).2
    simp only [same (t + 1) lt, same t lt.le, h, ite_eq_left lt]
  refine move.trans ?_
  rw [← sum_Ico_sub (fun t => Q t j) after]
  refine (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun t ht => ?_)
  simp only [h, ite_eq_right (mem_Ico.mp ht).1.not_gt]

theorem Charged.extend (paid : a.Charged D xs) (now : a.Ready D xs i n) (later : n ≤ j) :
    a.Charged D (j :: xs) := by
  obtain ⟨F, sub, budget⟩ := paid
  obtain ⟨f, total⟩ := budget i n now
  let δ := Coding.mass R a.steps
  let G := if a.run D F i j ≤ δ / 2 then insert j F else F
  have incl : G ⊆ (j :: xs).toFinset := by
    rw [List.toFinset_cons]
    unfold G
    split
    · exact insert_subset_insert _ sub
    exact sub.trans (subset_insert ..)
  have eq : ∀ t ≤ i, a.run D F t = a.run D G t := by
    apply now.fixed F sub
    intro x hx
    have ne := (hx.trans_le later).ne
    unfold G
    split <;> simp [ne]
  have fresh : j ∉ F := fun mem =>
    (now.beyond _ (List.mem_toFinset.mp (sub mem))).not_ge (now.next.le.trans later)
  refine ⟨G, incl, fun k m next => ?_⟩
  have lt := next.beyond j (List.mem_cons_self ..)
  have move : δ / 4 ≤ |a.run D G k j - a.run D G i j| := by
    have ok := next.accurate G incl j (List.mem_cons_self ..) (now.large.trans later)
    rw [← eq i le_rfl]
    by_cases low : a.run D F i j ≤ δ / 2
    · have mem : j ∈ G := by simp [G, low]
      rw [ite_eq_left mem] at ok
      exact le_trans (by unfold δ at *; linarith [(abs_le.mp ok).1]) (le_abs_self _)
    have off : j ∉ G := by simpa [G, low] using fresh
    rw [ite_eq_right off] at ok
    exact le_trans (by unfold δ at *; linarith [(abs_le.mp ok).2]) (neg_le_abs _)
  rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
  exact extend_sum f now.started ((now.next.le.trans later).trans lt.le) eq total move

end Rati.LogicalInduction.Universal.Groups.Trial
