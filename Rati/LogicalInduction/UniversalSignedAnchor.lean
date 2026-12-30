/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalSignedMarket

/-!
# Keeping one permanent world

The zero profile is the midpoint of every reflected pair. Retaining it
at all dates gives a singleton set of surviving worlds. Any lower bound
on wealth over the original stream still holds in this extra world.
-/

namespace Rati.LogicalInduction.Universal.Signed

open Rati.LogicalInduction.Universal.Dyadic Finset

def anchored : WorldStream Scenario where
  atDay n := insert (∅, true) (stream.atDay n)
  anti _ _ le := Set.insert_subset_insert (stream.anti le)

theorem anchored_limit : anchored.limit = {(∅, true)} := by
  ext w
  rw [WorldStream.limit, Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro all
    rcases all (w.1.card + 1) with hit | more
    · exact hit
    have sub : range (w.1.card + 1) ⊆ w.1 := more
    simpa using card_le_card sub
  rintro rfl n
  exact Set.mem_insert _ _

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem anchored_not_resolves : ¬ Resolves anchored (payoff R) :=
  unresolved_of_prefixes R fun _ _ => Or.inr (range_mono (Nat.le_succ _))

theorem anchored_zero_safe : IsLogicalInductorStream anchored (payoff R) Set.univ 0 := by
  apply li_of_eventually_centered (N := 0) (K := 1) (p := 0) (fun x => ⟨1, fun w _ => unit R w x⟩)
  intro n _
  apply BooleanFrontier.centered_of_reflections
  rintro w (hit | mem) _
  · subst w
    exact ⟨_, Set.mem_insert _ _, fun _ _ => by simp [payoff, Dyadic.eval]⟩
  obtain ⟨F, b⟩ := w
  refine ⟨(F, !b), Or.inr mem, fun x _ => ?_⟩
  cases b <;> simp [payoff]

variable {R} {P : Market Claim R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem midpoint (F : Dyadic.World) (T : Trader Claim R) (n : ℕ) :
    worldProfit P (payoff R) T (F, true) n + worldProfit P (payoff R) T (F, false) n =
      worldProfit P (payoff R) T (∅, true) n + worldProfit P (payoff R) T (∅, true) n := by
  unfold worldProfit dayProfit
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have nil : Dyadic.eval R ∅ = 0 := by funext x; simp [Dyadic.eval]
  simp only [profit_value, payoff, value_smul_left, nil]
  have zero : value (0 : Claim → R) (T i) = 0 := by simp [value]
  simp [zero]
  ring

theorem safe_of_anchored (safe : IsLogicalInductorStream anchored (payoff R) Set.univ P) :
    IsLogicalInductorStream stream (payoff R) Set.univ P := by
  rintro T mem ⟨⟨b, risk⟩, up⟩
  apply safe T mem
  refine ⟨⟨b, ?_⟩, fun B => ?_⟩
  · rintro n w (hit | hw)
    · subst w
      linarith only [midpoint (P := P) (range n) T n, risk n (range n, true) Subset.rfl,
        risk n (range n, false) Subset.rfl]
    exact risk n w hw
  obtain ⟨n, w, hw, gain⟩ := up B
  exact ⟨n, w, Or.inr hw, gain⟩

end Rati.LogicalInduction.Universal.Signed
