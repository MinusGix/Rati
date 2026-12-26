/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Families
import Rati.Condensation.Profile
import Rati.Condensation.Support

/-!
# Finite perfect condensation

The score is Eisenstat's conditioned score. The upper-family form of the
ordered Markov property uses masses only. Perfection is defined by the score,
so the equivalence and its support consequences do not assume independence.
-/

noncomputable section
namespace Rati.Condensation

variable {I E : Type} [Fintype I] [DecidableEq I] {X : I → Type} {Y : Finset I → Type}
  (obs : (i : I) → E → X i) (slots : (B : Finset I) → E → Y B)

/-- The incident slots suffice to reproduce each observation. -/
def Decodes : Prop := ∀ i, Function.FactorsThrough (obs i) (block slots (cone {i}))

/-- Every incident slot is separately readable from the observation. -/
def Readable : Prop := ∀ i, Function.FactorsThrough (block slots (cone {i})) (obs i)

variable [Fintype E] (μ : Law E)

/-- The conditioned score of the model on A. -/
def Law.score (A : Finset I) : ℝ := (μ.profile slots).cost (touch A)

/-- The simple score charges every participating slot in full. -/
def Law.simpleScore (A : Finset I) : ℝ := ∑ B ∈ touch A, μ.H (slots B)

theorem Law.score_le_simple (A : Finset I) : μ.score slots A ≤ μ.simpleScore slots A := by
  apply Finset.sum_le_sum
  intro B _
  have sm := (μ.joint_submod slots {B} ((cone B).erase B)).1
  have hu : {B} ∪ (cone B).erase B = cone B := by
    rw [Finset.singleton_union, Finset.insert_erase (mem_cone.mpr (Finset.Subset.refl _))]
  have hi : {B} ∩ (cone B).erase B = ∅ := by ext; simp
  rw [hu, hi, μ.joint_empty, add_zero, μ.joint_singleton] at sm
  exact sub_le_iff_le_add.mpr sm

/-- The global form of Definition 5.8, as in Proposition 5.9. -/
def OrderedMarkov : Prop := ∀ F G, Upper F → Upper G →
  μ.Independent (block slots F) (block slots G) (block slots (F ∩ G))

/-- Definition 5.3 on a shared probability space. -/
structure Perfect : Prop where
  decode : Decodes obs slots
  tight : ∀ A, μ.score slots A = μ.joint obs A

variable {obs slots}

omit [Fintype E] in
theorem Decodes.on_block (d : Decodes obs slots) (A : Finset I) :
    Function.FactorsThrough (block obs A) (block slots (touch A)) := by
  intro x y he
  apply (block_eq obs).mpr
  intro i hi
  apply d i
  apply (block_eq slots).mpr
  intro B hb
  exact (block_eq slots).mp he _ (mem_touch.mpr ⟨i, hi, (mem_cone.mp hb) (by simp)⟩)

omit [Fintype E] in
theorem Readable.on_block (r : Readable obs slots) (A : Finset I) :
    Function.FactorsThrough (block slots (touch A)) (block obs A) := by
  intro x y he
  apply (block_eq slots).mpr
  intro B hb
  obtain ⟨i, hi, hib⟩ := mem_touch.mp hb
  exact (block_eq slots).mp (r i ((block_eq obs).mp he i hi)) B (by simpa using hib)

omit [Fintype E] in
theorem Readable.cone (r : Readable obs slots) (A : Finset I) {i : I} (hi : i ∈ A) :
    Function.FactorsThrough (block slots (Condensation.cone A)) (obs i) := by
  intro x y he
  exact block_mono slots (fun B hb => mem_cone.mpr (Finset.singleton_subset_iff.mpr
    ((mem_cone.mp hb) hi))) (r i he)

/-- Corrected Lemma 5.5. Equality on all blocks is equivalent to readability.
In the forward direction only singleton equalities are needed. -/
theorem Decodes.readable_iff (d : Decodes obs slots) :
    Readable obs slots ↔ ∀ A, μ.joint slots (touch A) = μ.joint obs A := by
  constructor
  · intro r A
    exact ((μ.H_eq_iff (d.on_block A)).mpr (r.on_block A)).symm
  · intro eq i
    have h := eq {i}
    rw [touch_one, μ.joint_singleton] at h
    exact (μ.H_eq_iff (d i)).mp h.symm

theorem Law.score_lower (slots : (B : Finset I) → E → Y B) (A : Finset I) :
    μ.joint slots (touch A) ≤ μ.score slots A :=
  sub_nonneg.mp ((μ.profile slots).defect_nonneg (μ.joint_empty slots) (upper_touch A))

theorem Decodes.lower (d : Decodes obs slots) (A : Finset I) :
    μ.joint obs A ≤ μ.score slots A :=
  (μ.H_mono (d.on_block A)).trans (μ.score_lower slots A)

/-- Conditional independence is exactly tight submodularity on every upper pair. -/
theorem orderedMarkov_iff (slots : (B : Finset I) → E → Y B) :
    OrderedMarkov slots μ ↔ (μ.profile slots).defect (touch Finset.univ) = 0 := by
  rw [(μ.profile slots).global_zero_iff (μ.joint_empty slots)]
  unfold OrderedMarkov
  refine forall_congr' fun F => forall_congr' fun G => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [← (μ.joint_submod slots F G).2]
  change _ ↔ μ.joint slots F + μ.joint slots G - μ.joint slots (F ∪ G) -
    μ.joint slots (F ∩ G) = 0
  constructor <;> intro h <;> linarith

/-- Test just the singleton scores and the total score. -/
theorem Decodes.perfect_iff_checks (d : Decodes obs slots) :
    Perfect obs slots μ ↔
      (∀ i, μ.score slots {i} = μ.H (obs i)) ∧
      μ.score slots Finset.univ = μ.joint obs Finset.univ := by
  constructor
  · exact fun h => ⟨fun i => by simpa using h.tight {i}, h.tight _⟩
  · rintro ⟨single, total⟩
    have r : Readable obs slots := by
      intro i
      have le := μ.score_lower slots {i}
      rw [single, touch_one] at le
      exact (μ.H_eq_iff (d i)).mp (le_antisymm (μ.H_mono (d i)) le)
    have eq := (d.readable_iff μ).mp r
    have full : (μ.profile slots).defect (touch Finset.univ) = 0 :=
      sub_eq_zero.mpr (total.trans (eq _).symm)
    refine ⟨d, fun A => le_antisymm ?_ (d.lower μ A)⟩
    rw [← eq A]
    exact sub_nonpos.mp (((μ.profile slots).defect_mono (upper_touch A) (upper_touch _)
      (upper_touch A).all).trans_eq full)

/-- Theorem 5.10(B), using the upper-family Markov formulation. -/
theorem perfect_iff (obs : (i : I) → E → X i) (slots : (B : Finset I) → E → Y B) :
    Perfect obs slots μ ↔ Decodes obs slots ∧ Readable obs slots ∧ OrderedMarkov slots μ := by
  rw [orderedMarkov_iff]
  constructor
  · intro h
    have eq (A) := le_antisymm ((μ.score_lower slots A).trans_eq (h.tight A))
      (μ.H_mono (h.decode.on_block A))
    exact ⟨h.decode, (h.decode.readable_iff μ).mpr eq,
      sub_eq_zero.mpr ((h.tight _).trans (eq _).symm)⟩
  · rintro ⟨d, r, full⟩
    refine ⟨d, fun A => ?_⟩
    rw [← (d.readable_iff μ).mp r A]
    exact le_antisymm (sub_nonpos.mp (((μ.profile slots).defect_mono (upper_touch A)
      (upper_touch _) (upper_touch A).all).trans_eq full)) (μ.score_lower slots A)

variable {μ}

/-- The probabilistic justification for the support hypotheses of §5. -/
theorem Perfect.shared (h : Perfect obs slots μ) :
    Shared obs (fun A => block slots (cone A)) := by
  obtain ⟨d, r, markov⟩ := (perfect_iff μ obs slots).mp h
  refine ⟨fun A _ hi => r.cone A hi, d, ?_⟩
  intro A ha i x y he
  change block slots (cone (insert i A)) x = block slots (cone (insert i A)) y at he
  rw [cone_insert] at he
  obtain ⟨w, hw, hw'⟩ := (markov _ _ (upper_cone (Finset.singleton_nonempty i))
    (upper_cone ha)).splice he
  exact ⟨w, d i hw, hw'⟩

end Rati.Condensation
