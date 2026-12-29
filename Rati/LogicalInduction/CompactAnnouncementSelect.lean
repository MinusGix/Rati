/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementPath

/-!
# Defending countably many adaptive policies

A single positive stake protected on a tail gives causal market
choice using finite reads of the description of the current and
previous response functions. There is no restriction on joint
menus, cardinalities or the rate of resolution.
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

theorem chosen (ok : ∀ j, Legal (f j)) (n)
    (can : (allowed W eval D c m n (outcomes W eval f n (path W eval D f c m))).Nonempty) :
    path W eval D f c m n ∈ D n ∧
    (m ≤ n → Pass W eval D f c n (path W eval D f c m)) := by
  let P := path W eval D f c m
  have hit : P n ∈ allowed W eval D c m n (outcomes W eval f n P) := by
    rw [show P n = post W eval D f c m n P from posted ok n]
    exact Classical.epsilon_spec can
  refine ⟨hit.1, fun le => ⟨hit.1, ?_⟩⟩
  have safe := hit.2 le
  unfold outcomes at safe
  rw [Function.update_eq_self] at safe
  exact safe

theorem choose_pass (ok : ∀ j, Legal (f j)) (late : m ≤ n)
    (can : ∃ p, Pass W eval D f c n (update (path W eval D f c m) n p)) :
    Pass W eval D f c n (path W eval D f c m) := by
  refine (chosen ok n ?_).2 late
  obtain ⟨p, fit, safe⟩ := can
  rw [Function.update_self] at fit
  exact ⟨p, fit, fun _ => safe⟩

theorem protects (live : ∀ n, (W.atDay n).Nonempty) (filled : ∀ n, (D n).Nonempty)
    (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (cp : 0 < c) (safe : ¬ Wins W eval D m (c, 0)) (ok : ∀ j, Legal (f j)) :
    Panel.Fits D (path W eval D (Game.delay m f) c m) ∧
      Protects W eval f (path W eval D (Game.delay m f) c m) := by
  let P := path W eval D (Game.delay m f) c m
  have good (n) (late : m ≤ n) : Pass W eval D (Game.delay m f) c n P := by
    induction n, late using Nat.le_induction with
    | base =>
      exact choose_pass (delay ok m) le_rfl (initial (live m) (cap m) cp safe ok P)
    | succ n late ih =>
      exact choose_pass (delay ok m) (Nat.le_succ_of_le late)
        (step (live _) (cap _) cp ih (delay ok m))
  refine ⟨fun n => ?_, Game.pool_protect cap cp (m := m) fun n late => (good n late).2.1⟩
  rcases lt_or_ge n m with early | late
  · obtain ⟨p, fit⟩ := filled n
    exact (chosen (delay ok m) n ⟨p, fit, fun le => (early.not_ge le).elim⟩).1
  exact (good n late).1

theorem Viable.choose (h : Viable W eval D) {e : (C → V) → Family Φ}
    (ok : ∀ u k, Legal (e u k)) (read : Described e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Panel.Fits D (P u)) ∧ ∀ u, Protects W eval (e u) (P u) := by
  obtain ⟨filled, cap, m, c, cp, safe⟩ := h
  by_cases live : ∀ n, (W.atDay n).Nonempty
  case neg =>
    obtain ⟨P, fit, guard⟩ := (Panel.stopped (D := D) (eval := eval) live).mpr ⟨filled, cap⟩
    exact ⟨fun _ => P, fun _ => Reads.const _, fun _ => fit,
      fun _ => protects_iff.mpr fun _ => guard _ trivial⟩
  have works (u) := protects live filled cap cp safe (ok u)
  have see : Described (fun u => Game.delay m (e u)) := by
    intro k t H
    by_cases early : k < m
    · simp only [Game.delay, ite_eq_left early]
      exact Reads.const _
    simp only [Game.delay, ite_eq_right early]
    exact read _ _ _
  exact ⟨fun u => path W eval D (Game.delay m (e u)) c m,
    fun n => path_reads W eval D c m n (fun u => delay (ok u) m) see,
    fun u => (works u).1, fun u => (works u).2⟩

theorem Viable.select (h : Viable W eval D) : Panel.Selects C V W eval D :=
  fun e read => h.choose (e := fun u k => (e u k).toTrader) (fun _ _ => policy _)
    (Game.described read)

theorem Viable.joint (h : Viable W eval D) : Panel.Joint W eval D :=
  (h.select (C := ℕ) (V := Bool)).joint

end Announcement

end Rati.LogicalInduction.Compact
