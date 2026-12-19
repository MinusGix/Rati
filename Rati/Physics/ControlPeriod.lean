/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlOffsets
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Lattice.Nat

/-!
# The intrinsic period of a restorable domain

Two durations admit a common extension by adding identity words if
and only if they agree modulo the greatest common divisor of all
identity durations. This period is an invariant of a word's effect.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A : Type} (E : EditAction X A) (D : Set X)

/-- The two durations can be made equal by inserting neutral delays. -/
def SamePhase (m n : ℕ) : Prop :=
  ∃ u v, E.Neutral D u ∧ E.Neutral D v ∧ m + u = n + v

/-- The least positive difference of two loop lengths. Equivalently,
the gcd of all the neutral durations. -/
noncomputable def period : ℕ := sInf {k | 0 < k ∧ E.SamePhase D k 0}

variable {E D} {k m n l : ℕ}

namespace SamePhase

theorem refl (m) : E.SamePhase D m m := ⟨0, 0, .zero, .zero, rfl⟩

theorem symm (h : E.SamePhase D m n) : E.SamePhase D n m := by
  obtain ⟨u, v, a, b, eq⟩ := h
  exact ⟨v, u, b, a, eq.symm⟩

theorem trans (h : E.SamePhase D m n) (g : E.SamePhase D n k) :
    E.SamePhase D m k := by
  obtain ⟨u, v, a, b, eq⟩ := h
  obtain ⟨r, s, c, d, more⟩ := g
  exact ⟨_, _, a.add c, b.add d, by omega⟩

theorem add (h : E.SamePhase D m n) (g : E.SamePhase D k l) :
    E.SamePhase D (m + k) (n + l) := by
  obtain ⟨u, v, a, b, eq⟩ := h
  obtain ⟨r, s, c, d, more⟩ := g
  exact ⟨_, _, a.add c, b.add d, by omega⟩

theorem mul (h : E.SamePhase D m n) (k : ℕ) : E.SamePhase D (k * m) (k * n) := by
  obtain ⟨u, v, a, b, eq⟩ := h
  exact ⟨_, _, a.multiple k, b.multiple k, by rw [← Nat.mul_add, eq, Nat.mul_add]⟩

private theorem small (h : E.SamePhase D m n) (low : m < E.period D) : m ≤ n := by
  by_contra! lt
  have diff : E.SamePhase D (m - n) 0 := by
    obtain ⟨u, v, a, b, eq⟩ := h
    exact ⟨_, _, a, b, by omega⟩
  have le : E.period D ≤ m - n := Nat.sInf_le ⟨Nat.sub_pos_of_lt lt, diff⟩
  omega

end SamePhase

theorem Neutral.phase (h : E.Neutral D n) : E.SamePhase D n 0 :=
  ⟨0, _, .zero, h, by omega⟩

variable [Nonempty A]

theorem Restorable.period_spec (h : E.Restorable D) :
    0 < E.period D ∧ E.SamePhase D (E.period D) 0 := by
  obtain ⟨n, pos, good⟩ := h.positive
  exact Nat.sInf_mem (s := {k | 0 < k ∧ E.SamePhase D k 0}) ⟨n, pos, good.phase⟩

theorem Restorable.samePhase_iff (h : E.Restorable D) (m n : ℕ) :
    E.SamePhase D m n ↔ m ≡ n [MOD E.period D] := by
  obtain ⟨pos, free⟩ := h.period_spec
  have reduce (k) : E.SamePhase D k (k % E.period D) := by
    have eq := (free.mul (k / E.period D)).add (SamePhase.refl (k % E.period D))
    simpa only [Nat.mul_comm (k / E.period D), Nat.div_add_mod, Nat.zero_add, Nat.zero_mul] using eq
  constructor
  · intro g
    have r := (reduce m).symm.trans (g.trans (reduce n))
    exact le_antisymm (r.small (Nat.mod_lt _ pos)) (r.symm.small (Nat.mod_lt _ pos))
  · intro e
    apply (reduce m).trans
    rw [show m % E.period D = n % E.period D from e]
    exact (reduce n).symm

/-- Divisibility characterizes the period without a choice of loop. -/
theorem Restorable.dvd_period_iff (h : E.Restorable D) (k : ℕ) :
    k ∣ E.period D ↔ ∀ n, E.Neutral D n → k ∣ n := by
  constructor
  · intro le n ok
    exact le.trans (Nat.modEq_zero_iff_dvd.mp ((h.samePhase_iff ..).mp ok.phase))
  · intro all
    obtain ⟨u, v, a, b, eq⟩ := h.period_spec.2
    rw [show E.period D = v - u by omega]
    exact Nat.dvd_sub (all _ b) (all _ a)

/-- On a restorable domain the output function of a word determines
its duration modulo the period, no matter how it was implemented. -/
theorem Restorable.congruent (h : E.Restorable D) {u v : List A}
    (agree : ∀ x ∈ D, E.execute u x = E.execute v x) :
    u.length ≡ v.length [MOD E.period D] := by
  obtain ⟨r, undo⟩ := h u
  have one : E.Neutral D (u.length + r.length) :=
    ⟨u ++ r, List.length_append, fun x hx => by rw [execute_append, undo x hx]⟩
  have two : E.Neutral D (v.length + r.length) :=
    ⟨v ++ r, List.length_append, fun x hx => by rw [execute_append, ← agree x hx, undo x hx]⟩
  exact (h.samePhase_iff ..).mp ⟨_, _, two, one, by omega⟩

end Rati.Physics.EditAction
