/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCarry

/-!
# Causal choice from the announced responses

For each price row compute the book that would be carried into
tomorrow. Choose a price passing both the upper bound and the
game test if one exists. Only this function of the row is needed.
At any fixed history finitely many announced rules determine it.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

open Barrier (balance deposit weight share book Active account pool)
open Game.Replay (Request request)
open Function (update)

variable {f g : Family Φ}

open Game (carry)
open Game.Replay (Described)

variable {e : (C → V) → Family Φ}

noncomputable section

def outcomes (W : WorldStream World) (eval : World → Φ → ℚ) (f : Family Φ) (n : ℕ)
    (H : Market Φ ℚ) (p : Φ → ℚ) := pool W eval f (update H n p) n

theorem outcomes_eq (W : WorldStream World) (eval : World → Φ → ℚ)
    (ok : ∀ k, Legal (f k)) (same : ∀ i < n, P i = Q i) :
    outcomes W eval f n P = outcomes W eval f n Q := by
  funext p
  have through (i) (le : i ≤ n) : update P n p i = update Q n p i := by
    rcases le.eq_or_lt with rfl | lt
    · rw [Function.update_self, Function.update_self]
    rw [Function.update_of_ne lt.ne, Function.update_of_ne lt.ne, same _ lt]
  exact Barrier.pool_congr through fun _ _ _ le =>
    (ok _).causal _ _ _ fun _ hi => through _ (hi.trans le)

theorem outcomes_reads (W : WorldStream World) (eval : World → Φ → ℚ)
    (ok : ∀ u k, Legal (e u k)) (see : Described e) (n : ℕ) (H : Market Φ ℚ) :
    Reads fun u => outcomes W eval (e u) n H := by
  intro u
  obtain ⟨F, hit⟩ := Reads.finite (u := fun j : ℕ × ℕ => fun v =>
    request (e v j.1.unpair.1) j.2 H) (fun _ => see _ _ _)
    ((range (n+1)) ×ˢ (range (n+1))) u
  refine ⟨F, fun v eq => funext fun p => Barrier.pool_congr (fun _ _ => rfl) ?_⟩
  intro i hi t ht
  have same := hit v eq (i, t) (mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hi), mem_range.mpr (Nat.lt_succ_of_le ht)⟩)
  rcases ht.eq_or_lt with rfl | early
  · exact congrFun same p
  have before (d) (le : d ≤ t) : update H n p d = H d :=
    Function.update_of_ne (le.trans_lt early).ne ..
  have agree : e u i.unpair.1 H t = e v i.unpair.1 H t := by
    simpa only [request, Function.update_eq_self] using congrFun same (H t)
  exact ((ok _ _).causal _ _ _ before).trans
    (agree.trans ((ok _ _).causal _ _ _ before).symm)

def allowed (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (c : ℚ) (m n : ℕ) (out : (Φ → ℚ) → Gamble Φ ℚ) :=
  {p | p ∈ D n ∧ (m ≤ n → Safe W eval D n (carry c n (out p)))}

def post (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (f : Family Φ) (c : ℚ) (m n : ℕ) (H : Market Φ ℚ) : Φ → ℚ :=
  Classical.epsilon (fun p => p ∈ allowed W eval D c m n (outcomes W eval f n H))

def history (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (f : Family Φ) (c : ℚ) (m : ℕ) : ℕ → Market Φ ℚ
  | 0 => 0
  | n + 1 =>
    let H := history W eval D f c m n
    update H n (post W eval D f c m n H)

def path (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (f : Family Φ) (c : ℚ) (m n : ℕ) :=
  post W eval D f c m n (history W eval D f c m n)

theorem earlier (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (f : Family Φ) (c : ℚ) (m n) :
    ∀ i < n, history W eval D f c m n i = path W eval D f c m i := by
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro j lt
    rw [history]
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | hi
    · exact Function.update_self ..
    rw [Function.update_of_ne hi.ne]
    exact ih j hi

theorem posted (ok : ∀ j, Legal (f j)) (n) :
    path W eval D f c m n = post W eval D f c m n (path W eval D f c m) := by
  let H := history W eval D f c m n
  change post W eval D f c m n H = _
  rw [post, post, outcomes_eq W eval ok (earlier W eval D f c m n)]

theorem path_reads (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (c : ℚ) (m n : ℕ)
    (ok : ∀ u k, Legal (e u k)) (see : Described e) :
    Reads fun u => path W eval D (e u) c m n := by
  have choose (i H) : Reads fun u => post W eval D (e u) c m i H :=
    (outcomes_reads W eval ok see i H).map fun o =>
      Classical.epsilon (fun p => p ∈ allowed W eval D c m i o)
  have through (i) : Reads fun u => history W eval D (e u) c m i := by
    induction i with
    | zero => exact Reads.const 0
    | succ i ih =>
      simp only [history]
      exact ih.bind (u := fun H u => update H i (post W eval D (e u) c m i H))
        fun H => (choose i H).map fun p => update H i p
  exact (through n).bind (u := fun H u => post W eval D (e u) c m n H) (choose n)

end

end Announcement

end Rati.LogicalInduction.Compact
