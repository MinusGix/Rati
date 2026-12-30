/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactDecisionFinite
import Rati.LogicalInduction.Propositional

/-!
# A local test for eventual decisions in arbitrary propositional systems

An observation of a formula is a traded claim. The semantics of
worlds and the representation used to compute answers can have
different carriers. The relation need only be preserved by each
connective and suffice to read each observation. It need not decide
the full values of atoms, nor be decidable or functional.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Decision

open Risk (Classifies Priceable Full Model Viable RepeatedTest)
open Language.Endpoint (adjust)

variable {Φ World C V : Type*} {W : WorldStream World}
  {truth : World → Φ → Bool} {answer : Φ → Bool} {D : ℕ → Φ → Set ℚ}
  {A : Set ℚ} {b : Bool} {n : ℕ} {j : Φ}

namespace Formula

open Risk (Classifies)
variable {Atom Op S U Obs : Type*}
  {value : World → Atom → S} {limit : Atom → U}
  {neg : S → S} {op : Op → S → S → S} {out : S → Obs → Bool}
  {neg' : U → U} {op' : Op → U → U → U} {out' : U → Obs → Bool}
  {R : S → U → Prop}

def observe (neg : S → S) (op : Op → S → S → S) (out : S → Obs → Bool)
    (v : Atom → S) (j : PropExpr Atom Op × Obs) :=
  out (PropExpr.fold v neg op j.1) j.2

structure Respects (R : S → U → Prop) (neg : S → S) (op : Op → S → S → S)
    (out : S → Obs → Bool) (neg' : U → U) (op' : Op → U → U → U)
    (out' : U → Obs → Bool) : Prop where
  unary : ∀ x a, R x a → R (neg x) (neg' a)
  binary : ∀ c x y a b, R x a → R y b → R (op c x y) (op' c a b)
  visible : ∀ x a, R x a → ∀ o, out x o = out' a o

def Learns (W : WorldStream World) (R : S → U → Prop)
    (value : World → Atom → S) (limit : Atom → U) :=
  ∀ i, ∃ n, ∀ w ∈ W.atDay n, R (value w i) (limit i)

theorem related (ok : Respects R neg op out neg' op' out') (learn : Learns W R value limit)
    (x : PropExpr Atom Op) :
    ∃ n, ∀ w ∈ W.atDay n,
      R (PropExpr.fold (value w) neg op x) (PropExpr.fold limit neg' op' x) := by
  induction x with
  | atom i => exact learn i
  | neg _ ih =>
    obtain ⟨n, all⟩ := ih
    exact ⟨n, fun w hw => ok.unary _ _ (all w hw)⟩
  | binary c _ _ ix iy =>
    obtain ⟨n, left⟩ := ix
    obtain ⟨m, right⟩ := iy
    exact ⟨max n m, fun w hw => ok.binary c _ _ _ _
      (left w (W.anti (le_max_left ..) hw)) (right w (W.anti (le_max_right ..) hw))⟩

theorem decides (ok : Respects R neg op out neg' op' out') (learn : Learns W R value limit) :
    Decides W (fun w => observe neg op out (value w)) (observe neg' op' out' limit) := by
  rintro ⟨x, o⟩
  obtain ⟨n, all⟩ := related ok learn x
  exact ⟨n, fun w hw => ok.visible _ _ (all w hw) o⟩

theorem identity (neg : S → S) (op : Op → S → S → S) (out : S → Obs → Bool) :
    Respects Eq neg op out neg op out := by
  constructor
  · rintro _ _ rfl
    rfl
  · rintro _ _ _ _ _ rfl rfl
    rfl
  rintro _ _ rfl _
  rfl

theorem criterion [Nonempty (C → V)]
    (ok : Respects R neg op out neg' op' out') (learn : Learns W R value limit)
    (menus : ℕ → PropExpr Atom Op × Obs → Set ℚ) :
    let T := fun w => observe neg op out (value w)
    let a := observe neg' op' out' limit
    Classifies C V W (pay T) menus (Priceable W (agree T a) (aligned menus a)) :=
  priceable (decides ok learn)

/-- Flipping an observation by negation is sufficient for both
frontiers. This is the only place an operation needs to have a
particular truth table. -/
theorem frontiers (flip : ∀ x o, out (neg x) o = !(out x o))
    (flip' : ∀ x o, out' (neg' x) o = !(out' x o))
    (fresh : ∀ n, ∃ i o, ∃ w ∈ W.atDay n, out (value w i) o ≠ out' (limit i) o)
    (b : Bool) :
    Frontier W (fun w => observe neg op out (value w)) (observe neg' op' out' limit) b := by
  intro n
  obtain ⟨i, o, w, live, gap⟩ := fresh n
  by_cases eq : out' (limit i) o = b
  · exact ⟨(.atom i, o), eq, w, live, gap⟩
  have other : (!(out' (limit i) o)) = b := by
    cases b <;> cases h : out' (limit i) o <;> simp_all
  refine ⟨(.neg (.atom i), o), ?_, w, live, ?_⟩
  · exact (flip' _ _).trans other
  simp only [observe, PropExpr.fold, flip, flip']
  exact fun same => gap (by simpa using same)

theorem both [Nonempty (C → V)] (live : ∀ n, (W.atDay n).Nonempty)
    (ok : Respects R neg op out neg' op' out') (learn : Learns W R value limit)
    (flip : ∀ x o, out (neg x) o = !(out x o))
    (flip' : ∀ x o, out' (neg' x) o = !(out' x o))
    (fresh : ∀ n, ∃ i o, ∃ w ∈ W.atDay n, out (value w i) o ≠ out' (limit i) o) :
    Classifies C V W (pay (fun w => observe neg op out (value w))) (fun _ _ => A) (Both A) :=
  Decision.both (decides ok learn) live (frontiers flip flip' fresh)

end Formula

end Decision

end Rati.LogicalInduction.Compact
