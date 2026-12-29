/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncement
import Rati.LogicalInduction.CompactAnnouncementPolicies

/-!
# Strategies implemented by transcripts of finite reads

The order for a fixed date is a tree of requests for exact prices
on earlier dates. Its leaves are ordinary continuous expression
orders. Branching is allowed over all rational answers.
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

open Adaptive (Transcript)
open Function (update)

abbrev Tree (Φ : Type*) := (t : ℕ) → Transcript Φ t

noncomputable def output (t : Transcript Φ n) (P : Market Φ ℚ) : Portfolio Φ ℚ :=
  (Transcript.run (fun i => P i.val) t).val.toPortfolio P

def Script (z : Strategy Φ) :=
  ∀ n, ∃ t : Transcript Φ n, ∀ P, output t P = z P n

theorem script_iff : Script z ↔ ∃ t : Tree Φ, (Policy.ofTranscript t).toTrader = z := by
  constructor
  · intro ok
    choose tree run using ok
    exact ⟨tree, funext fun P => funext fun n => run n P⟩
  rintro ⟨t, rfl⟩
  exact fun n => ⟨t n, fun _ => rfl⟩

theorem Script.legal (h : Script z) : Legal z := by
  obtain ⟨t, rfl⟩ := script_iff.mp h
  exact policy _

theorem Script.zero : Script (fun _ _ => (0 : Portfolio Φ ℚ)) :=
  fun _ => ⟨.emit .zero (Nat.zero_le _), fun _ => rfl⟩

theorem Script.expr (s : ExprStrategy Φ ℚ) : Script s.toTrader :=
  fun n => ⟨.emit (s.day n) (s.causal n), fun _ => rfl⟩

theorem plus (t u : Transcript Φ n) :
    ∃ v : Transcript Φ n, ∀ P, output v P = output t P + output u P := by
  induction t with
  | emit a ha =>
    induction u with
    | emit b hb =>
      exact ⟨.emit (a.add b) (by rw [DayStrategy.rank_add]; exact max_le ha hb),
        DayStrategy.toPortfolio_add a b⟩
    | read d j branch ih =>
      choose v eq using ih
      exact ⟨.read d j v, fun P => eq (P d.val j) P⟩
  | read d j branch ih =>
    choose v eq using ih
    exact ⟨.read d j v, fun P => eq (P d.val j) P⟩

theorem times (t : Transcript Φ n) (r : ℚ) :
    ∃ v : Transcript Φ n, ∀ P, output v P = r • output t P := by
  induction t with
  | emit a ha =>
    exact ⟨.emit (a.scale (.const r)) (DayStrategy.rank_scale_le _ _ (Nat.zero_le _) ha),
      DayStrategy.toPortfolio_scale (.const r) a⟩
  | read d j branch ih =>
    choose v eq using ih
    exact ⟨.read d j v, fun P => eq (P d.val j) P⟩

theorem Script.scale (h : Script z) (r : ℚ) : Script fun P n => r • z P n := by
  intro n
  obtain ⟨t, eq⟩ := h n
  obtain ⟨v, hv⟩ := times t r
  exact ⟨v, fun P => by rw [hv, eq]⟩

theorem Script.launch {f : Family Φ} (h : ∀ i, Script (f i)) : Script (Game.launch f) := by
  intro n
  simp only [Game.launch]
  generalize range (n + 1) = S
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Script.zero (Φ := Φ) n)
  | @insert i S miss ih =>
    obtain ⟨t, et⟩ := h i n
    obtain ⟨u, eu⟩ := ih
    obtain ⟨v, ev⟩ := plus t u
    exact ⟨v, fun P => by rw [ev, et, eu, sum_insert miss]⟩

/-- Collect the entries that determine the next portfolio before
choosing a continuation. The unused entries may be filled by zero. -/
theorem read_set (d : Fin n) (F : Finset Φ) (k : (Φ → ℚ) → Transcript Φ n) :
    ∃ t : Transcript Φ n, ∀ P, ∃ p, (∀ j ∈ F, p j = P d.val j) ∧ output t P = output (k p) P := by
  classical
  induction F using Finset.induction_on generalizing k with
  | empty => exact ⟨k 0, fun _ => ⟨0, by simp, rfl⟩⟩
  | @insert j F miss ih =>
    choose branch eq using fun x => ih (fun p => k (update p j x))
    refine ⟨.read d j branch, fun P => ?_⟩
    obtain ⟨p, agree, out⟩ := eq (P d.val j) P
    refine ⟨_, ?_, out⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | mem
    · exact Function.update_self ..
    rw [Function.update_of_ne (show i ≠ j by rintro rfl; exact miss mem)]
    exact agree i mem

def FiniteInput (f : (Φ → ℚ) → I) :=
  ∃ F : Finset Φ, ∀ p q, (∀ j ∈ F, p j = q j) → f p = f q

theorem FiniteInput.const (i : I) : FiniteInput (fun _ : Φ → ℚ => i) :=
  ⟨∅, fun _ _ _ => rfl⟩

theorem FiniteInput.map {f : (Φ → ℚ) → I} (h : FiniteInput f) {J : Type*} (v : I → J) :
    FiniteInput (fun p => v (f p)) := by
  obtain ⟨S, hit⟩ := h
  exact ⟨S, fun p q same => congrArg v (hit p q same)⟩

theorem FiniteInput.pair {J : Type*} {f : (Φ → ℚ) → I} {g : (Φ → ℚ) → J}
    (h : FiniteInput f) (k : FiniteInput g) : FiniteInput (fun p => (f p, g p)) := by
  classical
  obtain ⟨S, l⟩ := h
  obtain ⟨T, r⟩ := k
  exact ⟨S ∪ T, fun p q same => Prod.ext (l p q fun _ hi => same _ (mem_union_left _ hi))
    (r p q fun _ hi => same _ (mem_union_right _ hi))⟩

theorem Scalar.input (h : Scalar Φ x) : FiniteInput x := by
  induction h with
  | const => exact .const _
  | price i => exact ⟨{i}, fun _ _ hit => hit i (mem_singleton_self _)⟩
  | add _ _ l r => exact (l.pair r).map fun u => u.1 + u.2
  | mul _ _ l r => exact (l.pair r).map fun u => u.1 * u.2
  | max _ _ l r => exact (l.pair r).map fun u => Max.max u.1 u.2
  | safeInv _ ih => exact ih.map fun u => 1 / Max.max 1 u

theorem Bid.input (h : Bid Φ L) : FiniteInput L := by
  induction h with
  | fixed => exact .const _
  | add _ _ l r => exact (l.pair r).map fun u => u.1 + u.2
  | scale x _ ih => exact (x.input.pair ih).map fun u => u.1 • u.2

theorem Bid.record (h : Bid Φ L) (a : Gamble Φ ℚ) :
    FiniteInput (fun p => next a p (L p)) :=
  (h.cost.input.pair h.input).map fun u => a + (-u.1, u.2)

theorem branch {key : (Φ → ℚ) → I} {plan : I → Strategy Φ}
    (read : FiniteInput key) (run : ∀ i, Script (plan i)) (lt : i < n) :
    ∃ t : Transcript Φ n, ∀ P, output t P = plan (key (P i)) P n := by
  obtain ⟨F, same⟩ := read
  choose k eq using fun j => run j n
  obtain ⟨t, hit⟩ := read_set ⟨i, lt⟩ F (fun p => k (key p))
  refine ⟨t, fun P => ?_⟩
  obtain ⟨p, agree, out⟩ := hit P
  exact out.trans ((eq _ _).trans (by rw [same p (P i) agree]))

end Announcement

end Rati.LogicalInduction.Compact
