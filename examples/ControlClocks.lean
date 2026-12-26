/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rati.Physics.ControlClockCut
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Sigma

/-!
# Forced clocks can couple fully informed decisions

At every tick a clock advances and a control bit may be flipped. The
complete state is visible. All choices of intervention have to finish
on the same tick. We classify every independent cut for any finite
collection of clocks.
-/

@[expose] public section
namespace Rati.Physics.ClockExamples

open EditAction ControlFactors Fin.NatCast

variable {I : Type} (p : I → ℕ) [∀ i, NeZero (p i)]

abbrev State := (Σ i, Fin (p i)) × Bool

def machine : EditAction (State p) Bool where
  move z a := (⟨z.1.1, z.1.2 + 1⟩, z.2 ^^ a)

private def undo (z : State p) (a : Bool) : State p :=
  (⟨z.1.1, z.1.2 - 1⟩, z.2 ^^ a)

theorem reversible [Finite I] : (machine p).Restorable Set.univ := by
  let _ := Fintype.ofFinite I
  rw [restorable_univ_iff]
  intro a
  apply Function.LeftInverse.injective (g := fun z => undo p z a)
  rintro ⟨⟨i, t⟩, b⟩
  have eq : t + 1 - 1 = t := add_sub_cancel_right t 1
  simp only [undo, machine, Bool.bne_self_right, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq,
    true_and, and_true]
  exact eq

theorem after (i : I) (t : Fin (p i)) (b : Bool) (w : List Bool) :
    (machine p).execute w (⟨i, t⟩, b) =
      (⟨i, t + (w.length : Fin (p i))⟩, w.foldl (· ^^ ·) b) := by
  induction w generalizing b t with
  | nil => simp [execute]
  | cons a w ih =>
    change (machine p).execute w (⟨i, t + 1⟩, b ^^ a) = _
    rw [ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.foldl_cons, add_assoc,
      add_comm (1 : Fin (p i))]

theorem returns (z : State p) (n : ℕ) :
    (machine p).Neutral {z} n ↔ p z.1.1 ∣ n := by
  rcases z with ⟨⟨i, t⟩, b⟩
  constructor
  · rintro ⟨w, rfl, ok⟩
    have eq := congrArg Prod.fst (ok _ (Set.mem_singleton _))
    rw [after] at eq
    have add : t + (w.length : Fin (p i)) = t := eq_of_heq (Sigma.mk.inj eq).2
    exact Fin.natCast_eq_zero.mp (add_eq_left.mp add)
  · intro dvd
    have fold (k : ℕ) : (List.replicate k false).foldl (· ^^ ·) b = b := by
      induction k <;> simp_all [List.replicate_succ]
    refine ⟨List.replicate n false, List.length_replicate, ?_⟩
    rintro _ rfl
    rw [after, fold, List.length_replicate, Fin.natCast_eq_zero.mpr dvd, add_zero]

variable [Finite I]

theorem period_eq (z : (Set.univ : Set (State p))) :
    (machine p).pace id Set.univ z = p z.val.1.1 := by
  have eq : (machine p).cell id Set.univ z.val = {z.val} := by
    ext y
    exact ⟨fun h => Eq.symm (h.2 []), fun e =>
      ⟨trivial, by rw [show y = z.val from e]⟩⟩
  have h := (reversible p).restrict (Set.subset_univ {z.val})
  rw [pace, cellPeriod, eq]
  apply Nat.dvd_antisymm
  · exact (h.dvd_period_iff _).mp (dvd_refl _) _ ((returns p _ _).mpr (dvd_refl _))
  · exact (h.dvd_period_iff _).mpr fun n => (returns p _ n).mp

/-- Every subset of individual starts, allowing cuts by any combination
of clock label, phase and bit value. -/
theorem cut_iff (B : Set (Set.univ : Set (State p))) :
    Cut ((machine p).results id Set.univ) B ↔
      ∀ x ∈ B, ∀ y ∉ B, (p x.val.1.1).Coprime (p y.val.1.1) := by
  have obs : (machine p).ObservableCut id Set.univ B := by
    intro x y same
    rw [show x = y from Subtype.ext (same [])]
  let _ := Fintype.ofFinite I
  rw [(reversible p).cut_iff_coprime obs]
  simp only [period_eq]

/-- Keep the interventions on the clocks in J from one program, and
those on other clocks from another. -/
theorem groups (J : Set I) :
    Cut ((machine p).results id Set.univ) {x | x.val.1.1 ∈ J} ↔
      ∀ i ∈ J, ∀ j ∉ J, (p i).Coprime (p j) := by
  rw [cut_iff]
  exact ⟨fun h i hi j hj => h ⟨(⟨i, 0⟩, false), trivial⟩ hi ⟨(⟨j, 0⟩, false), trivial⟩ hj,
    fun h x hx y hy => h _ hx _ hy⟩

def cycle (n : ℕ) (i : Bool) := if i then n else 2

instance (n : ℕ) [NeZero n] (i : Bool) : NeZero (cycle n i) := by
  cases i <;> simp only [cycle, Bool.false_eq_true, ite_false, ite_true] <;> infer_instance

example : Cut ((machine (cycle 3)).results id Set.univ) {x | x.val.1.1 = false} := by
  apply (groups (cycle 3) {false}).mpr
  decide

example : ¬ Cut ((machine (cycle 4)).results id Set.univ) {x | x.val.1.1 = false} := by
  apply mt (groups (cycle 4) {false}).mp
  decide

end Rati.Physics.ClockExamples
