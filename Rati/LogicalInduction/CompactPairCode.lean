/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactReads

/-!
# Encoding keys by two natural numbers

Each request specifies values in just one coordinate of the code.
It gives many possible finite sets of keys where these values could
be assigned. If a set avoiding all previously used keys is available,
use the other coordinate to preserve injectivity.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace PairCode

variable {K J : Type*}

abbrev Label := Bool → ℕ

structure Request (K : Type*) where
  side : Bool
  want : K → ℕ
  options : Set (Finset K)

def Request.Fresh (t : Request K) :=
  ∀ S : Finset K, ∃ F ∈ t.options, ∀ x ∈ F, x ∉ S

def Request.Met (t : Request K) (label : K → Label) :=
  ∃ F ∈ t.options, ∀ x ∈ F, label x t.side = t.want x

structure Part (K : Type*) where
  used : Finset K
  label : K → Label
  inj : Set.InjOn label used

namespace Part

variable {s t r : Part K} {req : Request K}

def empty (K : Type*) : Part K := ⟨∅, fun _ _ => 0, by simp⟩

def Extends (s t : Part K) := s.used ⊆ t.used ∧ ∀ x ∈ s.used, t.label x = s.label x

theorem Extends.refl (s : Part K) : Extends s s := ⟨Subset.rfl, fun _ _ => rfl⟩

theorem Extends.trans (left : Extends s t) (right : Extends t r) : Extends s r :=
  ⟨left.1.trans right.1, fun x hx => (right.2 x (left.1 hx)).trans (left.2 x hx)⟩

variable [Countable K]

theorem assign (s : Part K) (b : Bool) (want : K → ℕ) (F : Finset K)
    (fresh : ∀ x ∈ F, x ∉ s.used) :
    ∃ t, Extends s t ∧ ∀ x ∈ F, x ∈ t.used ∧ t.label x b = want x := by
  classical
  obtain ⟨idx, hinj⟩ := Countable.exists_injective_nat K
  let M := s.used.sup (fun x => s.label x (!b))
  let mark (x : K) (i : Bool) := if i = b then want x else M + 1 + idx x
  let code (x) := if x ∈ s.used then s.label x else mark x
  have ne : (!b) ≠ b := by cases b <;> decide
  have fixed (x) (hx : x ∈ s.used) : code x = s.label x := ite_eq_left hx
  have low (x) (hx : x ∈ s.used) : code x (!b) ≤ M := by
    rw [fixed x hx]
    exact le_sup (f := fun y => s.label y (!b)) hx
  have high (x) (hx : x ∉ s.used) : code x (!b) = M + 1 + idx x := by
    simp only [code, mark, ite_eq_right hx, ite_eq_right ne]
  have sep : Function.Injective code := by
    intro x y eq
    have h := congrFun eq (!b)
    by_cases lx : x ∈ s.used <;> by_cases ly : y ∈ s.used
    · exact s.inj lx ly ((fixed x lx).symm.trans (eq.trans (fixed y ly)))
    · rw [high y ly] at h
      have := low x lx
      omega
    · rw [high x lx] at h
      have := low y ly
      omega
    rw [high x lx, high y ly] at h
    exact hinj (Nat.add_left_cancel h)
  exact ⟨⟨s.used ∪ F, code, sep.injOn⟩, ⟨subset_union_left, fixed⟩, fun x hx =>
    ⟨mem_union_right _ hx, by simp [code, mark, fresh x hx]⟩⟩

theorem meet (s : Part K) (req : Request K) : ∃ t, Extends s t ∧
    (req.Fresh → ∃ F ∈ req.options, ∀ x ∈ F, x ∈ t.used ∧ t.label x req.side = req.want x) := by
  by_cases possible : req.Fresh
  case neg => exact ⟨s, .refl _, fun h => (possible h).elim⟩
  obtain ⟨F, valid, fresh⟩ := possible s.used
  obtain ⟨t, ext, hit⟩ := s.assign req.side req.want F fresh
  exact ⟨t, ext, fun _ => ⟨F, valid, hit⟩⟩

end Part

end PairCode

end Rati.LogicalInduction.Compact
