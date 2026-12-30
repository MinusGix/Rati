/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementBranchMemory

/-!
# Compiling a split without discontinuous operations

On the menu, clipping a valid bit leaves it unchanged and the
expression executes exactly one continuation. Everywhere else
it forms a solvent mixture of two independently funded plans.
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

namespace Branch

open Game (capital)
open Game.Replay (Request)
open Chain (Screen Screenable Move)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {A B : Set (Φ → ℚ)} {x y : (Φ → ℚ) → ℚ}
  {H₀ : ℕ → Set ((Φ → ℚ) → ℚ)} {L M : Request Φ} {z u : Strategy Φ} {f : Family Φ}

def clamp (x : (Φ → ℚ) → ℚ) (p : Φ → ℚ) := max 0 (1 - max 0 (1 - x p))

theorem clip (h : Scalar Φ x) : Scalar Φ (clamp x) :=
  (Scalar.const 0).max ((Scalar.const 1).sub
    ((Scalar.const 0).max ((Scalar.const 1).sub h)))

noncomputable def blend (n : ℕ) (x : (Φ → ℚ) → ℚ) (z u : Strategy Φ) : Strategy Φ :=
  fun P t => (1 - clamp x (P n)) • z P t + clamp x (P n) • u P t

theorem left (h : x (P n) = 0) : blend n x z u P = z P :=
  funext fun _ => by simp [blend, clamp, h]

theorem right (h : x (P n) = 1) : blend n x z u P = u P :=
  funext fun _ => by simp [blend, clamp, h]

theorem Code.blend (l : Code z) (r : Code u) (lz : Delayed n z) (ru : Delayed n u)
    (bit : Bit D H₀ n x) : Code (blend n x z u) :=
  (l.weight lz ((Scalar.const 1).sub (clip bit.2.1))).add (r.weight ru (clip bit.2.1))

theorem idle (lz : Delayed n z) (ru : Delayed n u) : Delayed n (blend n x z u) :=
  fun P t early => by simp only [blend, lz P t early, ru P t early, smul_zero, add_zero]

def With (n : ℕ) (A : Set (Φ → ℚ)) (P : Market Φ ℚ) := P n ∈ A

theorem Reads.blend (l : Reads D H₀ n (With n (cell A x 0)) z)
    (r : Reads D H₀ n (With n (cell A x 1)) u)
    (lz : Delayed n z) (ru : Delayed n u) (bit : Bit D H₀ n x) :
    Reads D H₀ n (With n A) (blend n x z u) := by
  classical
  obtain ⟨F, good, hl⟩ := l
  obtain ⟨G, fine, hr⟩ := r
  let E i := (F i ∪ G i) ∪ if i = n then {x} else ∅
  refine ⟨E, ?_, fun P Q hp hq pa qa t same see => ?_⟩
  · intro i y hy
    rcases mem_union.mp hy with prev | here
    · exact (mem_union.mp prev).elim (good _ _) (fine _ _)
    split at here
    · subst i
      rwa [mem_singleton.mp here]
    simp at here
  rcases lt_or_ge t n with early | late
  · rw [idle lz ru _ _ early, idle lz ru _ _ early]
  have hx : x (P n) = x (Q n) := by
    rcases late.eq_or_lt with rfl | lt
    · exact congrArg x same
    exact see n le_rfl lt x (mem_union_right _ (by simp))
  rcases bit.2.2 _ (hp n) with zero | one
  · have zq := hx.symm.trans zero
    rw [Branch.left zero, Branch.left zq]
    exact hl P Q hp hq ⟨pa, zero⟩ ⟨qa, zq⟩ t same fun i le lt y hy =>
      see i le lt y (mem_union_left _ (mem_union_left _ hy))
  have oq := hx.symm.trans one
  rw [Branch.right one, Branch.right oq]
  exact hr P Q hp hq ⟨pa, one⟩ ⟨qa, oq⟩ t same fun i le lt y hy =>
    see i le lt y (mem_union_left _ (mem_union_right _ hy))

theorem funded (l : Chain.Fund W eval n a ε z) (r : Chain.Fund W eval n a ε u) :
    Chain.Fund W eval n a ε (blend n x z u) := by
  intro P t le w hw
  have nn : 0 ≤ clamp x (P n) := le_max_left ..
  have bound : clamp x (P n) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (le_max_left ..))
  have a₀ := mul_le_mul_of_nonneg_left (l P t le w hw) (sub_nonneg.mpr bound)
  have a₁ := mul_le_mul_of_nonneg_left (r P t le w hw) nn
  unfold capital at a₀ a₁ ⊢
  unfold blend
  rw [worldProfit_add, worldProfit_smul, worldProfit_smul]
  linarith only [a₀, a₁]

def Target (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (n : ℕ) (A : Set (Φ → ℚ)) (a : Gamble Φ ℚ) (z : Strategy Φ) :=
  ∃ (N : ℕ) (U : Finset World), ∀ P, Panel.Fits D P → P n ∈ A →
    ∃ t ≥ n, t < N ∧ ∃ w ∈ U, w ∈ W.atDay t ∧ 1 < capital eval a z P t w

def Plan (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (H₀ : Library Φ) (n : ℕ) (A : Set (Φ → ℚ)) (a : Gamble Φ ℚ) (ε : ℚ) :=
  ∃ z, Code z ∧ Reads D H₀ n (With n A) z ∧ Delayed n z ∧
    Chain.Fund W eval n a ε z ∧ Target W eval D n A a z

theorem Plan.fork (test : Bit D H₀ n x)
    (l : Plan W eval D H₀ n (cell A x 0) a ε)
    (r : Plan W eval D H₀ n (cell A x 1) a ε) : Plan W eval D H₀ n A a ε := by
  classical
  obtain ⟨z, zl, sl, lz, fl, N, S, hl⟩ := l
  obtain ⟨u, ur, sr, ru, fr, M, T, hr⟩ := r
  refine ⟨_, zl.blend ur lz ru test, sl.blend sr lz ru test, idle lz ru, funded fl fr,
    max N M, S ∪ T, fun P fit pa => ?_⟩
  rcases test.2.2 _ (fit n) with zero | one
  · obtain ⟨t, le, lt, w, mem, hw, hi⟩ := hl P fit ⟨pa, zero⟩
    exact ⟨_, le, lt.trans_le (le_max_left ..), _, mem_union_left _ mem, hw,
      by rwa [capital, Branch.left zero]⟩
  obtain ⟨t, le, lt, w, mem, hw, hi⟩ := hr P fit ⟨pa, one⟩
  exact ⟨_, le, lt.trans_le (le_max_right ..), _, mem_union_right _ mem, hw,
    by rwa [capital, Branch.right one]⟩

end Branch

end Announcement

end Rati.LogicalInduction.Compact
