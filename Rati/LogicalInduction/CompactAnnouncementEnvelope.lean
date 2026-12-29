/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementConstraint
import Rati.LogicalInduction.CompactAnnouncementWait
import Rati.LogicalInduction.CompactAnnouncementCriterion

/-!
# Enlarging every permitted row to one numerical constraint

Every finite certificate survives replacing the row sets it uses
by sets given by one scalar comparison each. Failure of joint
protection also survives one such enlargement. A diagonal choice
starts the next test later, keeping the conjunction at each date
finite.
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

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

variable {T : Finset World} {B : Finset (Gamble Φ ℚ)} {k l : ℕ}
  {X Y : ℕ → Gamble Φ ℚ → Prop}

variable {A H₀ : Set (Φ → ℚ)} {E G : ℕ → Set (Φ → ℚ)}

theorem Certificate.restrict (h : Certificate W eval D k n a)
    (sub : ∀ i, n ≤ i → i < n + k → E i ⊆ D i) :
    Certificate W eval E k n a := by
  induction k generalizing n a with
  | zero => exact (show False from h).elim
  | succ k ih =>
    rw [Certificate] at h ⊢
    obtain ⟨L, T, d, B, bid, low, live, pos, ready, fund, hit⟩ := h
    exact ⟨L, T, d, B, bid, low, live, pos, fun b hb =>
      ih (ready b hb) (fun i le lt => sub i (by omega) (by omega)),
      fund, fun p hp => hit p (sub n le_rfl (by omega) hp)⟩

def Envelope (D E : ℕ → Set (Φ → ℚ)) :=
  (∀ i, D i ⊆ E i) ∧ ∀ i, Constraint (E i)

theorem Certificate.enlarge (h : Certificate W eval D k n a) :
    ∃ E, Envelope D E ∧ Certificate W eval E k n a := by
  classical
  induction k generalizing n a with
  | zero => exact (show False from h).elim
  | succ k ih =>
    rw [Certificate] at h
    obtain ⟨L, T, d, B, bid, low, live, pos, ready, fund, hit⟩ := h
    choose! G wide valid using fun b hb => ih (ready b hb)
    let A := {p | Passes eval T d B (next a p (L p))}
    let E i := if i = n then A else {p | ∀ b ∈ B, p ∈ G b i}
    refine ⟨E, ⟨?_, ?_⟩, ?_⟩
    · intro i
      unfold E
      split
      next eq => subst i; exact fun p hp => hit p hp
      exact fun _ hp b hb => (wide b hb).1 i hp
    · intro i
      unfold E
      split
      · exact passing bid eval T a d B
      exact Constraint.forall_mem (f := fun b => G b i) B fun b hb => (wide b hb).2 i
    rw [Certificate]
    refine ⟨L, T, d, B, bid, low, live, pos, fun b hb => ?_, fund, ?_⟩
    · apply (valid b hb).restrict
      intro i le _ p hp
      rw [show E i = {p | ∀ b ∈ B, p ∈ G b i} from ite_eq_right (by omega)] at hp
      exact hp b hb
    intro p hp
    rw [show E n = A from ite_eq_left rfl] at hp
    exact hp

theorem failure_envelope (bad : ¬ Viable W eval D) :
    ∃ E, Envelope D E ∧ ¬ Viable W eval E := by
  classical
  by_cases full : ∀ n, (D n).Nonempty
  case neg =>
    obtain ⟨n, hn⟩ := not_forall.mp full
    let E (i : ℕ) : Set (Φ → ℚ) := if i = n then ∅ else Set.univ
    refine ⟨E, ⟨?_, fun i => ?_⟩, fun h => ?_⟩
    · intro i p hp
      unfold E
      split
      next eq => subst i; exact (hn ⟨p, hp⟩).elim
      trivial
    · unfold E
      split
      · exact .empty
      exact .all
    simpa [E] using h.1 n
  by_cases cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ
  case neg =>
    exact ⟨fun _ => Set.univ, ⟨fun _ => Set.subset_univ _, fun _ => .all⟩, fun h => cap h.2.1⟩
  let cash (n : ℕ) : ℚ := 1 / (n + (1 : ℚ))
  have each (n : ℕ) : ∃ G, Envelope D G ∧ ∃ k, Certificate W eval G k n (cash n, 0) := by
    by_contra none
    refine bad (viable_iff_certificate.mpr ⟨full, cap, n, cash n, by unfold cash; positivity,
      fun k win => ?_⟩)
    obtain ⟨G, ok, hit⟩ := win.enlarge
    exact none ⟨G, ok, k, hit⟩
  choose G ok hit using each
  let E i := {p | ∀ j ∈ range (i+1), p ∈ G j i}
  refine ⟨E, ⟨fun i p hp j _ => (ok j).1 i hp, fun i =>
    Constraint.forall_mem (f := fun j => G j i) _ fun j _ => (ok j).2 i⟩, ?_⟩
  rintro ⟨_, _, m, c, cp, safe⟩
  obtain ⟨r, gt⟩ := exists_nat_gt (1 / c)
  let n := max m r
  have small : cash n ≤ c := by
    have le : (r:ℚ) ≤ n := by exact_mod_cast le_max_right m r
    unfold cash
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ cp).mp gt, mul_le_mul_of_nonneg_right le cp.le, cp]
  obtain ⟨k, win⟩ := hit n
  have valid : Certificate W eval E k n (cash n, 0) :=
    win.restrict fun i le _ _ hp => hp n (mem_range.mpr (Nat.lt_succ_of_le le))
  apply start_later safe cp (le_max_left m r)
  exact valid.within.wins.more (by intro _ _; simpa using small)

theorem joint_mono (h : Panel.Joint W eval D) (sub : ∀ i, D i ⊆ E i) :
    Panel.Joint W eval E := by
  intro f
  obtain ⟨P, fit, safe⟩ := h f
  exact ⟨P, fun i => sub i (fit i), safe⟩

theorem envelopes_iff :
    Panel.Joint W eval D ↔ ∀ E, Envelope D E → Panel.Joint W eval E := by
  refine ⟨fun ok _ e => joint_mono ok e.1, fun test => ?_⟩
  rw [joint_iff]
  by_contra bad
  obtain ⟨E, ok, fail⟩ := failure_envelope bad
  exact fail (joint_iff.mp (test E ok))

end Announcement

end Rati.LogicalInduction.Compact
