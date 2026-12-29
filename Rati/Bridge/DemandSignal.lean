/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ValueExtension

/-!
# When does seeing the first operation change what to buy?

An action commits to a purchase plan for the whole workload. The menu can
include passing and buying several helpers together. The signed utility
table includes setup, use costs and any credit for successful proofs.
Use negative total cost to minimize work alone.

Compare decisions under one fixed demand law. Both policies have the same
actions and utilities. A fee for seeing the signal is charged separately.
-/

namespace Rati.Bridge.DemandSignal

open Rati.Math Rati.Learning

variable {X S T A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (μ : ProbDist X ℚ) (u : X → A → ℚ) (signal : X → S)

def blind := finMax fun a => μ.expect fun x => u x a

def payoff (d : S → A) := μ.expect fun x => u x (d (signal x))

variable [DecidableEq S]

/-- Jointly weighted score of one action on a signal cell. If the cell
has zero probability, all actions tie at zero. -/
def score (s : S) (a : A) := ∑ x with signal x = s, μ x * u x a

variable [Fintype S]

def value := finMax (payoff μ u signal)

omit [Fintype A] [Nonempty A] in
theorem payoff_eq (d : S → A) :
    payoff μ u signal d = ∑ s, score μ u signal s (d s) := by
  unfold payoff ProbDist.expect score
  rw [← Finset.sum_fiberwise Finset.univ signal (fun x => μ x * u x (d (signal x)))]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

/-- Optimizing the policy takes one finite maximization per observation. -/
theorem value_eq : value μ u signal = ∑ s, finMax (score μ u signal s) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun d => ?_
    rw [payoff_eq]
    exact Finset.sum_le_sum fun s _ => le_finMax _ (d s)
  · choose d hd using fun s => finMax_exists (score μ u signal s)
    refine le_trans ?_ (le_finMax (payoff μ u signal) d)
    rw [payoff_eq]
    exact Finset.sum_le_sum fun s _ => (hd s).le

theorem attains_iff (d : S → A) :
    payoff μ u signal d = value μ u signal ↔
      ∀ s a, score μ u signal s a ≤ score μ u signal s (d s) := by
  rw [payoff_eq, value_eq, Finset.sum_eq_sum_iff_of_le (fun s _ => le_finMax _ (d s))]
  simp only [Finset.mem_univ, forall_const]
  exact ⟨fun h s a => (le_finMax _ a).trans_eq (h s).symm,
    fun h s => le_antisymm (le_finMax _ _) (finMax_le_iff.mpr (h s))⟩

section Coarsening

variable [Fintype T] [DecidableEq T] (merge : S → T)

theorem coarsen_le : value μ u (merge ∘ signal) ≤ value μ u signal :=
  finMax_le_iff.mpr fun d => le_finMax (payoff μ u signal) (d ∘ merge)

/-- Forgetting distinctions is free exactly when every merged cell has
a single action optimal for *all* of its constituent signal values. -/
theorem coarsen_eq_iff :
    value μ u (merge ∘ signal) = value μ u signal ↔
      ∀ t, ∃ a, ∀ s, merge s = t → ∀ b, score μ u signal s b ≤ score μ u signal s a := by
  constructor
  · intro eq
    obtain ⟨d, hd⟩ := finMax_exists (payoff μ u (merge ∘ signal))
    have ok := (attains_iff μ u signal (d ∘ merge)).mp (hd.symm.trans eq)
    exact fun t => ⟨d t, fun s h => h ▸ ok s⟩
  · intro common
    choose d hd using common
    have ok := (attains_iff μ u signal (d ∘ merge)).mpr fun s => hd _ s rfl
    exact le_antisymm (coarsen_le μ u signal merge)
      (ok.ge.trans (le_finMax (payoff μ u (merge ∘ signal)) d))

end Coarsening

theorem blind_eq : blind μ u = value μ u (fun _ => ()) :=
  (finMax_comp_surj (fun a => μ.expect fun x => u x a)
    (g := fun d : Unit → A => d ()) (fun a => ⟨fun _ => a, rfl⟩)).symm

/-- To justify observing demand, each fixed plan must lose on at least
one signal cell. Different plans can lose on different cells. -/
theorem helps_iff :
    blind μ u < value μ u signal ↔
      ∀ a, ∃ s b, score μ u signal s a < score μ u signal s b := by
  rw [blind_eq]
  change value μ u ((fun _ => ()) ∘ signal) < _ ↔ _
  rw [lt_iff_le_and_ne, and_iff_right (coarsen_le μ u signal _), ne_eq, coarsen_eq_iff]
  simp

/-- The gain over prior commitment is the exact break-even price for a
single observation before making the purchase. -/
theorem worth_iff (price : ℚ) :
    (∃ d : S → A, ∀ a, (μ.expect fun x => u x a) < payoff μ u signal d - price) ↔
      price < value μ u signal - blind μ u := by
  rw [lt_sub_comm]
  constructor
  · rintro ⟨d, better⟩
    obtain ⟨a, ha⟩ := finMax_exists fun a => μ.expect fun x => u x a
    rw [blind, ha]
    exact (better a).trans_le (sub_le_sub_right (le_finMax _ d) _)
  · intro gain
    obtain ⟨d, hd⟩ := finMax_exists (payoff μ u signal)
    rw [value, hd] at gain
    exact ⟨d, fun a => (le_finMax _ a).trans_lt gain⟩

/-- Full information chooses one maximizer per workload. -/
theorem perfect_eq [DecidableEq X] :
    value μ u id = μ.expect fun x => finMax (u x) := by
  refine le_antisymm (finMax_le_iff.mpr fun d => μ.expect_mono fun x => le_finMax _ (d x)) ?_
  choose d hd using fun x => finMax_exists (u x)
  exact (μ.expect_congr hd).le.trans (le_finMax (payoff μ u id) d)

/-- The value left on the table is exactly the minimum expected regret
with the specified record, using the existing response margin. -/
theorem perfect_gap [DecidableEq X] :
    value μ u id - value μ u signal =
      ValueExtension.margin μ signal (fun x a => finMax (u x) - u x a) := by
  rw [perfect_eq]
  apply le_antisymm
  · refine le_finMin_iff.mpr fun d => ?_
    rw [μ.expect_sub]
    exact sub_le_sub_left (le_finMax (payoff μ u signal) d) _
  · obtain ⟨d, hd⟩ := finMax_exists (payoff μ u signal)
    rw [value, hd]
    refine le_trans (finMin_le _ d) ?_
    rw [μ.expect_sub]
    exact le_rfl

/-- A signal leaves a strict gap to full information exactly when one of
its cells lacks a common optimizer on the support of the law. -/
theorem perfect_helps_iff [DecidableEq X] :
    value μ u signal < value μ u id ↔
      ∃ s, ∀ a, ∃ x, signal x = s ∧ 0 < μ x ∧ u x a < finMax (u x) := by
  rw [← sub_pos, perfect_gap, ValueExtension.margin_pos_iff _ _ _
    (fun x a => sub_nonneg.mpr (le_finMax _ a))]
  simp only [sub_pos]

/-- With two possible workloads of positive probability, different
tie-breaking choices need not suffice. The maximizing sets must be disjoint. -/
theorem two_worlds_iff (law : ProbDist Bool ℚ) (gain : Bool → A → ℚ)
    (p : 0 < law false) (q : 0 < law true) :
    blind law gain < value law gain id ↔
      ∀ a, gain false a < finMax (gain false) ∨ gain true a < finMax (gain true) := by
  rw [blind_eq, perfect_helps_iff]
  simp [Bool.exists_bool, p, q]

end Rati.Bridge.DemandSignal
