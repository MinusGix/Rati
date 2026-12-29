/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.SparseDecision
import Rati.Condensation.ShuffleTests
import Rati.Condensation.WordCover

/-!
# Removing randomization from a finite forecast

A family of m losses has a common best answer at each input.
Replace the random choice on the exceptional inputs by these
answers. At most m such inputs need a separate announcement.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Rati.Learning Function Finset

variable {E X B J : Type} [Fintype E] [Fintype X] [Finite B] [Fintype J]
    {μ : Law X} {ν : Law E} {x : E → X}

/-- Up to one extra announcement per surplus row, the file can be
made deterministic. On exceptional inputs it gives the input itself.
On every other input it keeps the original label. -/
theorem Push.announce_exceptions (p : ν.Push μ x) {A : Type} (s : E → A)
    {m : ℕ} (c : Fintype.card E ≤ Fintype.card X + m) :
    ∃ f : X → A ⊕ X, μ.H f ≤ ν.H s + log (m + 1 : ℝ) ∧
      ∀ i, f (x i) = .inl (s i) ∨ f (x i) = .inr (x i) := by
  classical
  choose g hg using p.surjective
  have inj : Injective g := LeftInverse.injective hg
  let extra := (univ.image g)ᶜ
  let M := extra.image x
  have small : M.card ≤ m := by
    apply (card_image_le (s:=extra) (f:=x)).trans
    unfold extra
    rw [card_compl,card_image_of_injective _ inj,card_univ]
    omega
  let tag (a : X) : Option M := if h : a ∈ M then some ⟨a,h⟩ else none
  let read (a : A × Option M) : A ⊕ X :=
    a.2.elim (.inl a.1) fun u => .inr u.val
  let f (a : X) : A ⊕ X := if a ∈ M then .inr a else .inl (s (g a))
  have keep (i : E) (h : x i ∉ M) : g (x i) = i := by
    have hy : i ∉ extra := fun H => h (mem_image_of_mem x H)
    have inside : i ∈ univ.image g := by simpa [extra] using hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp inside
    rw [hg]
  have eq (i) : f (x i) = read (s i,tag (x i)) := by
    by_cases h : x i ∈ M
    · simp [f,tag,read,h]
    simp [f,tag,read,h,keep i h]
  refine ⟨f,?_,fun i => ?_⟩
  · have via : FactorsThrough (f ∘ x) (fun i => (s i,tag (x i))) :=
      fun i j e => (eq i).trans ((congrArg read e).trans (eq j).symm)
    rw [← p.H f]
    refine (ν.H_mono via).trans ((ν.H_pair_le s (tag ∘ x)).trans
      (add_le_add le_rfl ((ν.H_card _).trans ?_)))
    rw [Fintype.card_option,Fintype.card_coe]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right small 1)
  rw [eq]
  by_cases h : x i ∈ M
  · exact Or.inr (by simp [tag,read,h])
  exact Or.inl (by simp [tag,read,h])

theorem Push.deterministic_decision (p : ν.Push μ x) (s : E → B)
    (d : J → X → B → ℝ) (best : X → B) (h : ∀ i a b, d i a (best a) ≤ d i a b) :
    ∃ f : X → B, μ.H f ≤ ν.H s + log (Fintype.card J + 1 : ℝ) ∧
      ∀ i, μ.p.expect (fun a => d i a (f a)) ≤ ν.p.expect (fun w => d i (x w) (s w)) := by
  obtain ⟨L,_,ρ,y,u,c,r,e,eq⟩ := p.sparse_decision s d
  obtain ⟨f,b,a⟩ := r.announce_exceptions u c
  let g := Sum.elim id best
  refine ⟨g ∘ f,(μ.H_mono fun _ _ h => congrArg g h).trans
    (b.trans (add_le_add e le_rfl)),fun j => ?_⟩
  rw [← eq j,ProbDist.expect,← r.expect (fun a => d j a ((g ∘ f) a))]
  apply ρ.p.expect_mono
  intro i
  rcases a i with z|z
  · rw [comp_apply,z]
    exact le_rfl
  rw [comp_apply,z]
  exact h _ _ _

end Rati.Condensation.Law
