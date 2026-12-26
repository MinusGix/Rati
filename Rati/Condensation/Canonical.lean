/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Perfect

/-!
# Canonical existence for finite perfect condensation

Any finite perfect model, even one on an arbitrary probability-preserving
extension, has the same conditioned charges as the components of the
observation table. Thus existence is equivalent to a test on the base alone.
-/

noncomputable section
namespace Rati.Condensation

variable {I E D : Type} [Fintype I] [DecidableEq I] {X : I → Type} {Y : Finset I → Type}
  (obs : (i : I) → E → X i)

/-- The singleton coordinate returns the observation. -/
theorem canonical_decodes : Decodes obs (part obs) := by
  intro i x y he
  have hf : Function.FactorsThrough (obs i) (part obs {i}) := by
    apply (universal obs {i} _).mpr
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact fun _ _ e => e
  exact hf ((block_eq _).mp he {i} (mem_cone.mpr (Finset.Subset.refl _)))

theorem canonical_readable : Readable obs (part obs) := by
  intro i x y he
  apply (block_eq _).mpr
  intro B hb
  exact visible obs B ((mem_cone.mp hb) (by simp)) he

omit [Fintype I] [DecidableEq I] in
/-- Paths lift along a surjection. For a nonempty menu, distinct copies of
one base point are joined regardless of which lift is chosen. -/
theorem linked_pullback {π : D → E} (onto : Function.Surjective π)
    {A : Finset I} (ha : A.Nonempty) (x y : D) :
    Linked (fun i => obs i ∘ π) A x y ↔ Linked obs A (π x) (π y) := by
  constructor
  · intro p
    exact (part_eq_iff obs A _ _).mp (restrict obs A π ((part_eq_iff _ A x y).mpr p))
  · intro p
    obtain ⟨i, hi⟩ := ha
    let f := part (fun j => obs j ∘ π) A
    let lift := Function.surjInv onto
    have vis : ∀ j ∈ A, Function.FactorsThrough (f ∘ lift) (obs j) := by
      intro j hj a b he
      apply visible (fun j => obs j ∘ π) A hj
      simp only [Function.comp_apply, lift, Function.surjInv_eq, he]
    have copies (w : D) : f w = f (lift (π w)) :=
      visible (fun j => obs j ∘ π) A hi (by simp [lift, Function.surjInv_eq])
    exact (part_eq_iff _ A x y).mp
      ((copies x).trans ((constant_on_paths obs A vis p).trans (copies y).symm))

variable [Fintype E] [Fintype D] {μ : Law E} {ν : Law D}
  {obs} {π : D → E} {slots : (B : Finset I) → D → Y B}

/-- Identification of the whole cone, without a choice of latent coordinates. -/
theorem Perfect.cone_eq_iff (h : Perfect (fun i => obs i ∘ π) slots ν)
    (push : ν.Push μ π) {A : Finset I} (ha : A.Nonempty) (x y : D) :
    block slots (cone A) x = block slots (cone A) y ↔
      part obs A (π x) = part obs A (π y) :=
  (h.shared.cells ha x y).trans ((linked_pullback obs push.surjective ha x y).trans
    (part_eq_iff obs A _ _).symm)

/-- Replacing every slot by its entire cone preserves an upper family's information. -/
theorem Perfect.joint_eq (h : Perfect (fun i => obs i ∘ π) slots ν)
    (push : ν.Push μ π) {F : Family I} (up : Upper F) :
    ν.joint slots F = μ.joint (part obs) F := by
  rw [Law.joint, Law.joint, ← push.H]
  apply ν.H_congr
  intro x y
  simp only [Function.comp_apply, block_eq]
  constructor
  · intro eq B hb
    apply (h.cone_eq_iff push (up B hb).1 x y).mp
    exact (block_eq _).mpr fun C hc => eq C ((up B hb).2 C (mem_cone.mp hc))
  · intro eq B hb
    have e := (h.cone_eq_iff push (up B hb).1 x y).mpr (eq B hb)
    exact (block_eq _).mp e B (mem_cone.mpr (Finset.Subset.refl _))

theorem Perfect.charge_eq (h : Perfect (fun i => obs i ∘ π) slots ν)
    (push : ν.Push μ π) {B : Finset I} (hb : B.Nonempty) :
    (ν.profile slots).charge B = (μ.profile (part obs)).charge B := by
  have up : Upper ((cone B).erase B) := by
    intro C hc
    obtain ⟨ne, sub⟩ := Finset.mem_erase.mp hc
    have bc := mem_cone.mp sub
    refine ⟨hb.mono bc, fun T ct => Finset.mem_erase.mpr ⟨?_, mem_cone.mpr (bc.trans ct)⟩⟩
    rintro rfl
    exact ne (Finset.Subset.antisymm ct bc)
  exact congrArg₂ (· - ·) (h.joint_eq push (upper_cone hb)) (h.joint_eq push up)

/-- No larger support and no alternative system of slots can improve on the
canonical existence test. Each individual conditioned charge agrees. -/
theorem Perfect.canonical (h : Perfect (fun i => obs i ∘ π) slots ν)
    (push : ν.Push μ π) : Perfect obs (part obs) μ := by
  refine ⟨canonical_decodes obs, fun A => ?_⟩
  have score : ν.score slots A = μ.score (part obs) A :=
    Finset.sum_congr rfl fun B hb => h.charge_eq push (upper_touch A B hb).1
  exact score.symm.trans ((h.tight A).trans (push.H (block obs A)))

/-- Existence quantifies over all finite positive supports and all dependent
label types. Only finitely many labels can be attained. -/
def HasPerfect (obs : (i : I) → E → X i) (μ : Law E) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (ν : Law D) (π : D → E) (Y : Finset I → Type)
    (slots : (B : Finset I) → D → Y B),
    ν.Push μ π ∧ Perfect (fun i => obs i ∘ π) slots ν

theorem canonical_iff : HasPerfect obs μ ↔ Perfect obs (part obs) μ := by
  constructor
  · rintro ⟨D, inst, ν, π, Y, slots, push, h⟩
    exact h.canonical push
  · exact fun h => ⟨E, inferInstance, μ, id, _, part obs, μ.push_id, h⟩

/-- A single entropy equality tests existence, on the base space alone. -/
theorem exists_iff_score :
    HasPerfect obs μ ↔ μ.score (part obs) Finset.univ = μ.joint obs Finset.univ := by
  rw [canonical_iff, perfect_iff, orderedMarkov_iff]
  have d := canonical_decodes obs
  have r := canonical_readable obs
  rw [← (d.readable_iff μ).mp r Finset.univ]
  exact ⟨fun h => sub_eq_zero.mp h.2.2, fun h => ⟨d, r, sub_eq_zero.mpr h⟩⟩

/-- An equivalent test without logarithms, using conditional mass products. -/
theorem exists_iff_markov : HasPerfect obs μ ↔ OrderedMarkov (part obs) μ := by
  rw [canonical_iff, perfect_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨canonical_decodes obs, canonical_readable obs, h⟩⟩

end Rati.Condensation
