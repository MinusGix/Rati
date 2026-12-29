/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactInterpolation
import Rati.LogicalInduction.CompactExistenceFaithful

/-!
# Interpolation with an external parameter

On finite cell menus, each admissible causal order on the new
claim can be given by a daily expression of the right rank. The
entire formula is itself locally determined by the external bits.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

namespace Language

open Profile.Syntax
open Diagonal (orders)
variable {C : Programs I}
variable {H : Bits → I → ℕ → Feature}

def FormulaList (H : Bits → I → ℕ → Feature) :=
  ∀ i n, Reads fun u => H u i n

def Compiles (H : Bits → I → ℕ → Feature) (T : Family I) (D : Prices) :=
  ∀ u i P, Admits D P → orders (fun n => (H u i n).eval P) = T u i P

theorem table (h : Local T) (finite : FiniteMenus D) (i : I) (n : ℕ) :
    Reads (fun u => fun P : Paths D => T u i P.val n) := by
  classical
  let menu (k : ℕ) := (univ : Finset Bool) ×ˢ (finite k.unpair.1 k.unpair.2).toFinset
  obtain ⟨F, see⟩ := (h i n).uniform menu
  refine fun u => ⟨F, fun v same => funext fun P => ?_⟩
  have ok (k) : merge u P.val k ∈ menu k := mem_product.mpr
    ⟨mem_univ _, (finite _ _).mem_toFinset.mpr (P.property _ _)⟩
  have eq := see (merge u P.val) ok (merge v P.val)
    (fun k hk => Prod.ext (same k hk) rfl)
  simp only [parameter_merge, market_merge] at eq
  exact eq

def Emits (T : Family I) (D : Prices) (i : I) (n : ℕ) (u : Bits) (x : Feature) :=
  x.rank ≤ n ∧ ∀ P, Admits D P → x.eval P = T u i P n n

theorem available (h : Local T) (time : Timely T) (finite : FiniteMenus D)
    (i : I) (n : ℕ) (u : Bits) : ∃ x, Emits T D i n u x := by
  classical
  let menu (c : ℕ × ℕ) := D c.1 c.2
  let f (x : Interpolation.Board ℕ) := T u i (Function.curry x) n n
  have read : Reads f := (h.fixed u i n).map fun p => p n
  have timely (x y) (eq : ∀ c : ℕ × ℕ, c.1 ≤ n → x c = y c) : f x = f y :=
    congrArg (fun z : ℕ →₀ ℚ => z n) (time u i (Function.curry x) (Function.curry y) n
      fun j le => funext fun k => eq (j, k) le)
  obtain ⟨x, rank, ok⟩ := Interpolation.finite_rule (D := menu) read timely
    (fun c => finite c.1 c.2)
  exact ⟨x, rank, fun P legal => ok (Function.uncurry P) fun _ => legal _ _⟩

theorem emits_read (h : Local T) (finite : FiniteMenus D) (i : I) (n : ℕ) :
    Reads fun u => Emits T D i n u := by
  intro u
  obtain ⟨F, see⟩ := table h finite i n u
  refine ⟨F, fun v eq => funext fun x => ?_⟩
  have same (P : Path) (ok : Admits D P) : T u i P n = T v i P n :=
    congrFun (see v eq) ⟨P, ok⟩
  exact propext (and_congr_right fun _ => forall_congr' fun P =>
    forall_congr' fun ok => by rw [same P ok])

private theorem choose_read {A : Type*} {B : Bits → A → Prop}
    (yes : ∀ u, ∃ x, B u x) (read : Reads B) :
    Reads fun u => Classical.choose (yes u) := by
  intro u
  obtain ⟨F, same⟩ := read u
  refine ⟨F, fun v eq => ?_⟩
  have law {f g : A → Prop} (x : ∃ a, f a) (y : ∃ a, g a) (hit : f = g) :
      Classical.choose x = Classical.choose y := by subst g; rfl
  exact law _ _ (same v eq)

theorem compile (h : Local T) (time : Timely T) (current : Current T)
    (finite : FiniteMenus D) :
    ∃ H, FormulaList H ∧ (∀ u i, Legal (H u i)) ∧ Compiles H T D := by
  let H (u i n) := Classical.choose (available h time finite i n u)
  have ok (u i n) : Emits T D i n u (H u i n) :=
    Classical.choose_spec (available h time finite i n u)
  refine ⟨H, fun i n => choose_read (available h time finite i n) (emits_read h finite i n),
    fun u i n => (ok u i n).1, fun u i P legal => funext fun n => ?_⟩
  simp only [orders, (ok u i n).2 P legal]
  exact (current u i P n).symm

theorem raw_preserves (h : Local T) (time : Timely T) (current : Current T)
    (finite : FiniteMenus D) :
    ∃ C, Described C ∧ ∀ u i P, Admits D P → traders C u i P = T u i P := by
  obtain ⟨H, read, legal, copy⟩ := compile h time current finite
  let C (u i) := code (legal u i)
  refine ⟨C, fun i n => (read i n).map fun f => DayStrategy.mk [(n, f)], fun u i P ok => ?_⟩
  exact (code_eq (legal u i) P).trans (copy u i P ok)

end Language

end Existence

end Rati.LogicalInduction.Compact
