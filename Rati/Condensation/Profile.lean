/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Independence
import Rati.Condensation.Approximate

/-! # Joint entropy as a submodular function of variable names -/

noncomputable section
namespace Rati.Condensation

variable {I E : Type} {X : I → Type} (obs : (i : I) → E → X i)

/-- Only selected labels enter a reading. Their types may differ. -/
def block (A : Finset I) (w : E) : (i : ↥A) → X i.val := fun i => obs i.val w

theorem block_eq {A : Finset I} {x y : E} :
    block obs A x = block obs A y ↔ ∀ i ∈ A, obs i x = obs i y :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.property⟩

theorem block_mono {A B : Finset I} (h : A ⊆ B) :
    Function.FactorsThrough (block obs A) (block obs B) :=
  fun _ _ he => (block_eq obs).mpr fun i hi => (block_eq obs).mp he i (h hi)

namespace Law

variable [Fintype E] (μ : Law E)

/-- Entropy of the joint reading. -/
def joint (A : Finset I) := μ.H (block obs A)

theorem joint_mono {A B : Finset I} (h : A ⊆ B) :
    μ.joint obs A ≤ μ.joint obs B := μ.H_mono (block_mono obs h)

@[simp] theorem joint_empty : μ.joint obs ∅ = 0 := by
  rw [joint, ← μ.H_const ()]
  apply μ.H_congr
  simp [block_eq]

@[simp] theorem joint_singleton (i : I) : μ.joint obs {i} = μ.H (obs i) := by
  apply μ.H_congr
  simp [block_eq]

variable [DecidableEq I]

theorem joint_union (A B : Finset I) :
    μ.joint obs (A ∪ B) = μ.H (fun w => (block obs A w, block obs B w)) := by
  apply μ.H_congr
  intro x y
  simp only [Prod.mk.injEq, block_eq, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
    fun ⟨a, b⟩ i hi => hi.elim (a i) (b i)⟩

theorem joint_submod (A B : Finset I) :
    μ.joint obs (A ∪ B) + μ.joint obs (A ∩ B) ≤ μ.joint obs A + μ.joint obs B ∧
    (μ.joint obs (A ∪ B) + μ.joint obs (A ∩ B) = μ.joint obs A + μ.joint obs B ↔
      μ.Independent (block obs A) (block obs B) (block obs (A ∩ B))) := by
  rw [μ.joint_union]
  exact μ.submodular_iff (block_mono obs Finset.inter_subset_left)
    (block_mono obs Finset.inter_subset_right)

/-- Instantiate the abstract tree inequalities with real Shannon entropy. -/
def profile : Rank (Finset I) where
  H := μ.joint obs
  mono := fun _ _ h => μ.joint_mono obs h
  submod A B := (μ.joint_submod obs A B).1

end Law
end Rati.Condensation
