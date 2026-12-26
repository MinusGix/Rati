/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WeightedScores

/-!
# Compactness of the attainable score vectors at bounded support

Fix the number of available positions. Up to renaming, each slot
uses labels from these positions. Every choice of decoding maps
therefore gives one compact set of score vectors, determined by
the allowed row weights. Their finite union is compact.
-/

noncomputable section
namespace Rati.Condensation
open Set

variable {I E D F : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype D] [Fintype F]
  {X : I → Type} {Y : Finset I → Type}
  {μ : Law E} {ρ : Law F} {obs : (i : I) → E → X i}

omit [Fintype D] [Fintype F] in
/-- Extend the code from the positive support to a larger set of
positions. Each new position gets a private name of its own at each
slot. Decoding remains valid if a previously absent world reappears. -/
theorem Decodes.extend {a : (B : Finset I) → F → Y B} {x : (i : I) → D → X i}
    (e : F ↪ D) (d : Decodes (fun i => x i ∘ e) a) :
    ∃ c : Finset I → D → D, Decodes x c ∧ ∀ (B : Finset I) (j k : F),
      c B (e j) = c B (e k) ↔ a B j = a B k := by
  classical
  let b := fun B => Function.extend e (Sum.inl ∘ a B : F → Y B ⊕ D) Sum.inr
  have valid (B) (i : F) : b B (e i) = Sum.inl (a B i) := e.injective.extend_apply _ _ _
  have outside (B) (z : D) (h : z ∉ Set.range e) : b B z = Sum.inr z :=
    Function.extend_apply' _ _ _ h
  have decode : Decodes x b := by
    intro i j k h
    have eq (B) (m : B ∈ cone {i}) := (block_eq b).mp h B m
    have one := eq {i} (by simp)
    rcases em (j ∈ Set.range e) with ⟨z,rfl⟩|l <;>
      rcases em (k ∈ Set.range e) with ⟨w,rfl⟩|r
    · apply d i
      apply (block_eq a).mpr
      intro B m
      simpa only [valid,Sum.inl.injEq] using eq B m
    · rw [valid,outside _ _ r] at one
      contradiction
    · rw [outside _ _ l,valid] at one
      contradiction
    · rw [outside _ _ l,outside _ _ r] at one
      exact congrArg _ (Sum.inr.inj one)
  cases isEmpty_or_nonempty D with
  | inl h =>
    refine ⟨fun _ => id,fun _ j => isEmptyElim j,fun _ j => isEmptyElim (e j)⟩
  | inr h =>
    let c := fun B => Function.invFun (b B) ∘ b B
    have same (B : Finset I) (j k : D) : c B j = c B k ↔ b B j = b B k := by
      refine ⟨fun l => ?_,congrArg (Function.invFun (b B))⟩
      simpa only [c,Function.comp_apply,Function.apply_invFun_apply] using congrArg (b B) l
    refine ⟨c,fun i j k eq => decode i ?_,fun B j k => by rw [same,valid,valid,Sum.inl.injEq]⟩
    exact (block_eq b).mpr fun B hb => (same B j k).mp ((block_eq c).mp eq B hb)

/-- Recoding all slots by the same partitions preserves all scores. -/
theorem Law.recode {Z : Finset I → Type} (ρ : Law F)
    {c : (B : Finset I) → F → Z B} {a : (B : Finset I) → F → Y B}
    (same : ∀ B j k, c B j = c B k ↔ a B j = a B k) : ρ.score c = ρ.score a := by
  have eq (S : Family I) : ρ.joint c S = ρ.joint a S := by
    apply ρ.H_congr
    intro j k
    simp only [block_eq,same]
  funext A
  exact Finset.sum_congr rfl fun B _ =>
    congrArg₂ (· - ·) (eq (cone B)) (eq ((cone B).erase B))

namespace Weighted

/-- Each slot can be named by a position where the label occurs.
Unused rows can receive separate names while keeping all scores. -/
theorem encode {π : F → E} {a : (B : Finset I) → F → Y B}
    (push : ρ.Push μ π) (d : Decodes (fun i => obs i ∘ π) a)
    (le : Fintype.card F ≤ Fintype.card D) :
    ∃ (p : D → E) (c : Finset I → D → D), Decodes (fun i => obs i ∘ p) c ∧
      ρ.score a ∈ scores c '' allowed μ p := by
  classical
  have := ρ.nonempty
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let r := Function.invFun e
  have inv (i : F) : r (e i) = i := Function.leftInverse_invFun e.injective i
  let p := π ∘ r
  have proj : p ∘ e = π := funext fun i => by simp [p,inv]
  have law : ρ.Push μ (p ∘ e) := proj.symm ▸ push
  have dec : Decodes (fun i => (obs i ∘ p) ∘ e) a := by
    simp only [Function.comp_assoc,proj]
    exact d
  obtain ⟨c,d',same⟩ := Decodes.extend e dec
  refine ⟨p,c,d',ρ.mass e,pad law,?_⟩
  rw [scores_eq (ρ := ρ) (e := e) (fun _ => rfl)]
  exact ρ.recode (c := fun B => c B ∘ e) same

end Weighted

variable (obs μ)

/-- All score vectors attained by decodable models with at most m
positive worlds. Each slot can have its own arbitrary label type. -/
def Law.boundedScores (m : ℕ) : Set (Finset I → ℝ) :=
  {v | ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (π : F → E)
      (Y : Finset I → Type) (a : (B : Finset I) → F → Y B),
    Fintype.card F ≤ m ∧ ρ.Push μ π ∧ Decodes (fun i => obs i ∘ π) a ∧ ρ.score a = v}

/-- A finite list of maps suffices. Only the weights vary continuously. -/
theorem Law.boundedScores_eq (m : ℕ) :
    μ.boundedScores obs m =
      ⋃ p : Fin m → E, ⋃ c : Finset I → Fin m → Fin m,
        ⋃ (_ : Decodes (fun i => obs i ∘ p) c), Weighted.scores c '' Weighted.allowed μ p := by
  ext v
  simp only [boundedScores,mem_ofPred_eq,mem_iUnion]
  constructor
  · rintro ⟨F,inst,ρ,π,Y,a,le,push,d,rfl⟩
    obtain ⟨p,c,h,b⟩ := Weighted.encode push d (le.trans_eq (Fintype.card_fin m).symm)
    exact ⟨p,c,h,b⟩
  rintro ⟨p,c,d,w,hw,rfl⟩
  obtain ⟨F,inst,ρ,e,le,push,h⟩ := Weighted.restrict hw
  exact ⟨F,inst,ρ,p ∘ e,_,fun B => c B ∘ e,le.trans_eq (Fintype.card_fin m),
    push,d.pull e,(Weighted.scores_eq h c).symm⟩

theorem Law.compact_boundedScores (m : ℕ) : IsCompact (μ.boundedScores obs m) := by
  classical
  rw [boundedScores_eq]
  exact isCompact_iUnion fun p => isCompact_iUnion fun c => isCompact_iUnion fun _ =>
    (Weighted.compact μ p).image (Weighted.continuous_scores c)

/-- The canonical slots already supply one vector when no rows are split. -/
theorem Law.boundedScores_nonempty (m : ℕ) (hm : Fintype.card E ≤ m) :
    (μ.boundedScores obs m).Nonempty :=
  ⟨_,E,inferInstance,μ,id,_,part obs,hm,μ.push_id,canonical_decodes obs,rfl⟩

end Rati.Condensation
