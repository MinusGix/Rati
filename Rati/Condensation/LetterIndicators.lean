/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitMonomials

/-!
# Encoding a finite alphabet by indicators of nondefault letters

Small moments use sets of indicators. A feasible set asks for at
most one nondefault letter per site. Any subset is feasible too.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open BitMoments

structure Frame (D : Type) (n k : ℕ) where
  base : D
  index : Fin n × D ≃ Fin k

namespace Frame
variable {D : Type} {n k : ℕ} (F : Frame D n k)

def decode (w : Fin k → Bool) (i : Fin n) : D := by
  classical
  exact if p : ∃ d, w (F.index (i,d)) = true then p.choose else F.base

def sites (s : Finset (Fin k)) : Finset (Fin n) :=
  s.image fun a => (F.index.symm a).1

theorem card_sites (s) : (F.sites s).card ≤ s.card := card_image_le

variable [DecidableEq D]

def encode (w : Fin n → D) (a : Fin k) :=
  decide ((F.index.symm a).2 ≠ F.base ∧ w (F.index.symm a).1 = (F.index.symm a).2)

@[simp] theorem light (w : Fin n → D) (i : Fin n) (d : D) :
    F.encode w (F.index (i,d)) = true ↔ d ≠ F.base ∧ w i = d := by
  simp [encode]

theorem decode_encode (w : Fin n → D) : F.decode (F.encode w) = w := by
  funext i
  unfold decode
  split
  · next p => exact ((F.light _ _ _).mp p.choose_spec).2.symm
  next h => exact (of_not_not fun b => h ⟨w i,(F.light _ _ _).mpr ⟨b,rfl⟩⟩).symm

def Legal (s : Finset (Fin k)) : Prop := ∃ w, ∀ a ∈ s, F.encode w a = true

variable {F} {s u : Finset (Fin k)}

theorem Legal.subset (g : F.Legal s) (l : u ⊆ s) : F.Legal u := by
  obtain ⟨w,b⟩ := g
  exact ⟨w,fun a h => b _ (l h)⟩

theorem Legal.decode (g : F.Legal s) : F.encode (F.decode (bits s)) = bits s := by
  obtain ⟨w,b⟩ := g
  have h (i) (d) (l : bits s (F.index (i,d)) = true) : d ≠ F.base ∧ w i = d :=
    (F.light _ _ _).mp (b _ (of_decide_eq_true l))
  funext a
  obtain ⟨⟨i,d⟩,rfl⟩ := F.index.surjective a
  apply Bool.eq_iff_iff.mpr
  rw [light]
  unfold Frame.decode
  split
  · next p =>
    have t := h i _ p.choose_spec
    exact ⟨fun a => a.2 ▸ p.choose_spec,fun l => ⟨(h i d l).1,t.2.symm.trans (h i d l).2⟩⟩
  next p =>
    exact ⟨fun a => (a.1 a.2.symm).elim,fun l => (p ⟨d,l⟩).elim⟩

variable (F)

def test (s : Finset (Fin k)) (x : Fin n → D) := allOn s (F.encode x)

theorem cases (s : Finset (Fin k)) (x) : F.test s x = 0 ∨ F.test s x = 1 :=
  allOn_cases _ _

theorem impossible (b : ¬ F.Legal s) (x) : F.test s x = 0 := by
  rw [test,allOn,prod_boole,ite_eq_right (fun t => b ⟨x,t⟩)]

@[simp] theorem empty (x : Fin n → D) : F.test ∅ x = 1 := by simp [test,allOn]

theorem uses (s) : Uses (F.sites s) (F.test s) := by
  intro x y b
  exact allOn_uses s (fun a m => by
    rw [encode,encode,b _ (mem_image_of_mem (fun a => (F.index.symm a).1) m)])

end Frame

end Rati.Condensation.Law.Marginal.Table
