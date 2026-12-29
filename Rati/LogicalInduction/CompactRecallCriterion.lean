/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRecallFunding

/-!
# Exact memory threshold for recurring round trips

Infinitely many distinguished openings suffice, however far apart.
One bit used only at the following close earns one quarter per
selected round in both worlds. If only finitely many openings can be
distinguished, every trader with that information admits an answer.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Recall

open Announcement Announcement.Branch
open Game (Strategy)

variable {P Q R S : Market Unit ℚ} {U : Set ℕ} {z : Strategy Unit}
  {J : Library Unit} {k n t : ℕ} {p : Unit → ℚ} {x : (Unit → ℚ) → ℚ}

def Often (U : Set ℕ) := ∀ m, ∃ k ≥ m, k ∈ U

open scoped Classical in
noncomputable def earnings (U : Set ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => earnings U k + if k ∈ U then 1/4 else 0

theorem result (U : Set ℕ) (fit : Panel.Fits menus P) (w k) :
    total U P w k = earnings U k := by
  classical
  induction k with
  | zero => simp [total, earnings]
  | succ k ih =>
    rw [advance, ih, earnings, add_right_inj, even, odd, usual fit, usual fit, closed.mp (fit _)]
    by_cases hk : k ∈ U
    · simp only [size, ite_eq_left hk, side, middle]
      rcases opened.mp (fit (2 * k)) with l | r
      · rw [l]; unfold low; ring
      rw [r]; unfold high; ring
    simp [size, hk]

theorem increasing (U : Set ℕ) : Monotone (earnings U) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [earnings]
  exact le_add_of_nonneg_right (by split <;> norm_num)

theorem growth (h : Often U) (m : ℕ) : ∃ k, (m : ℚ) / 4 ≤ earnings U k := by
  induction m with
  | zero => exact ⟨0, by simp [earnings]⟩
  | succ m ih =>
    obtain ⟨k, cap⟩ := ih
    obtain ⟨i, le, hi⟩ := h k
    refine ⟨i+1, ?_⟩
    rw [earnings, ite_eq_left hi]
    push_cast
    linarith only [cap, increasing U le]

theorem wins (h : Often U) (K : ℚ) :
    ∃ t, ∀ P, Panel.Fits menus P → ∀ w, K < worldProfit P pay (trade U P) w t := by
  obtain ⟨m, big⟩ := exists_nat_gt (4*K)
  obtain ⟨i, ge⟩ := growth h m
  refine ⟨2 * i + 1, fun P hp w => ?_⟩
  rw [through_close, result U hp]
  linarith only [big, ge, increasing U (Nat.le_succ i)]

theorem bit_attack (h : Often (visible J)) : Attack worlds pay menus J := by
  obtain ⟨q, eq⟩ := (compiled (visible J)).compile
  refine ⟨q, ?_⟩
  unfold Risk.Backed
  rw [eq]
  refine ⟨Recall.stored_iff.mpr (remembers _), funded _, fun K => ?_⟩
  obtain ⟨t, high⟩ := wins h K
  exact ⟨t+1, {true}, fun P hp =>
    ⟨t, Nat.lt_succ_self _, true, mem_singleton_self _, trivial, high P hp true⟩⟩

theorem threshold (J : Library Unit) :
    (Separate worlds pay menus J ↔ ¬ Often (visible J)) ∧
    (Attack worlds pay menus J ↔ Often (visible J)) := by
  have safe (stop : ¬ Often (visible J)) : Separate worlds pay menus J := by
    unfold Often at stop
    push Not at stop
    obtain ⟨n, limit⟩ := stop
    intro q h _
    exact answer ((Recall.stored_iff.mp h).bounded (n := n)
      fun k hk => lt_of_not_ge fun le => limit k le hk)
  exact ⟨⟨fun ok big => (bit_attack big).reject ok, safe⟩,
    ⟨fun bad => of_not_not fun stop => bad.reject (safe stop), bit_attack⟩⟩

theorem one_bit : Attack worlds pay menus oneBit :=
  bit_attack (by rw [all_visible]; exact fun i => ⟨i, le_rfl, trivial⟩)

theorem no_memory : Separate worlds pay menus (fun _ => ∅) := by
  rw [(threshold _).1]
  rintro h
  obtain ⟨_, _, x, bit, _⟩ := h 0
  exact bit.1

theorem separation : Separate worlds pay menus (fun _ => ∅) ∧
    ¬ Panel.Individual worlds pay menus ∧ ¬ Panel.Joint worlds pay menus := by
  have bad : ¬ Panel.Individual worlds pay menus :=
    fun ok => one_bit.reject fun q _ => ok q
  exact ⟨no_memory, bad, fun yes => bad yes.individual⟩

end Recall

end Rati.LogicalInduction.Compact
