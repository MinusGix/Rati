/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.StreamStopping
import RatiSLTExamples.CompactClasses

/-!
# When can the learner commit?

A final answer at a fixed truth is achievable for arbitrarily small
lifetime error exactly when no opposite answer approaches any member
of the truth's class. A single procedure works at all eligible truths.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.CompactSpeed

open Rati.Learning Classification SpeedBand BinaryEvidence Set Filter MeasureTheory
open scoped Topology

def profile : StreamProfile law space compatible (Bool → ℝ) where
  read := statistic
  predict := predicted
  continuous := continuous_predicted
  accurate := accurate
  separates := fun _ hw _ hv => profiles_apart hw hv

variable {Θ A : Type*} {p : Θ → ℝ × ℝ} {f : Θ → A} {δ : ℝ} {w v : ℝ × ℝ}

def eligible (p : Θ → ℝ × ℝ) (f : Θ → A) (θ : Θ) : Prop :=
  ∀ v ∈ compatible (encodePair (p θ)),
    v ∉ closure ((encodePair ∘ p) '' {u | f u ≠ f θ})

theorem law_comp (p : Θ → ℝ × ℝ) : law ∘ (encodePair ∘ p) = actions ∘ p :=
  funext fun θ => law_encode (p θ)

theorem self_compatible (hw : w ∈ space) : w ∈ compatible w := ⟨hw, rfl⟩

theorem compatible_active (h : ¬ finite w) (hv : v ∈ compatible w) : v = w := by
  have he : ¬ finite v := fun hf => h (finite_iff.mpr (by rw [← hv.2]; exact finite_iff.mp hf))
  calc
    _ = encodePair (reduce v) := (active_eq he).symm
    _ = _ := by rw [hv.2, active_eq h]

theorem compatible_finite (h : finite w) (hv : v ∈ space) :
    v ∈ compatible w ↔ finite v := by
  refine ⟨fun he => finite_iff.mpr (by rw [he.2]; exact finite_iff.mp h), fun he => ⟨hv,?_⟩⟩
  simp only [reduce, ite_eq_left h, ite_eq_left he]

theorem eligible_iff (θ : Θ) (hp : admissiblePair (p θ)) :
    eligible p f θ ↔ MenuAround (encodePair ∘ p) f (compatible (encodePair (p θ))) 1 := by
  constructor
  · intro h
    exact ⟨(closure ((encodePair ∘ p) '' {u | f u ≠ f θ}))ᶜ,
      isClosed_closure.isOpen_compl, h, {f θ}, by simp,
      fun u hu => Finset.mem_singleton.mpr (by
        by_contra he; exact hu (subset_closure ⟨u,he,rfl⟩))⟩
  rintro ⟨U,ho,hu,s,hs,ht⟩ v hv he
  obtain ⟨_,hg,u,he',rfl⟩ := mem_closure_iff_nhds.mp he U (ho.mem_nhds (hu hv))
  exact he' (Finset.card_le_one.mp hs _ (ht u hg) _ (ht θ (hu (self_compatible (encode_mem hp)))))

variable (hp : ∀ θ, admissiblePair (p θ))
include hp

theorem confidence (f : Θ → A) (hδ : 0 < δ) :
    ∃ C : Regions Bool A, StreamConfidence (actions ∘ p) f C δ ∧
      ∀ θ m, MenuAround (encodePair ∘ p) f (compatible (encodePair (p θ))) m →
        ∀ᵐ x ∂actions (p θ), ∀ᶠ n in atTop, Short m (C n (ProbDist.samplePrefix n x)) := by
  have h := profile.confidence compact_space (encodePair ∘ p) (fun θ => encode_mem (hp θ)) f hδ
  simpa only [law_comp, Function.comp_apply, law_encode] using h

theorem lists_iff (θ : Θ) (m : ℕ) :
    (∀ δ : ℝ, 0 < δ → ∃ C : Regions Bool A, StreamConfidence (actions ∘ p) f C δ ∧
      ∀ᵐ x ∂actions (p θ), x ∈ (C.narrows m).ever) ↔
        MenuAround (encodePair ∘ p) f (compatible (encodePair (p θ))) m := by
  have h := profile.resolution_iff compact_space (q := encodePair ∘ p)
    (fun θ => encode_mem (hp θ)) prefix_continuous (f := f) (m := m) θ
    (fun _ hv => compatible_ae (encode_mem (hp θ)) hv)
  simpa only [law_comp, Function.comp_apply, law_encode] using h

theorem safe (f : Θ → A) (hδ : 0 < δ) :
    ∃ D : Decision Bool A, StreamSafe (actions ∘ p) f D δ ∧
      ∀ θ, eligible p f θ → ∀ᵐ x ∂actions (p θ), D.answers.first x < ⊤ := by
  obtain ⟨D,hD,he⟩ := profile.safe compact_space (encodePair ∘ p) (fun θ => encode_mem (hp θ)) f hδ
  rw [law_comp] at hD
  refine ⟨D,hD,fun θ hθ => ?_⟩
  simpa only [Function.comp_apply, law_encode] using he θ ((eligible_iff θ (hp θ)).mp hθ)

theorem stopping_at_iff (θ : Θ) :
    (∀ δ : ℝ, 0 < δ → ∃ D : Decision Bool A, StreamSafe (actions ∘ p) f D δ ∧
      ∀ᵐ x ∂actions (p θ), D.answers.first x < ⊤) ↔ eligible p f θ := by
  constructor
  · intro h
    refine (eligible_iff θ (hp θ)).mpr ((lists_iff hp θ 1).mp ?_)
    intro δ hδ
    obtain ⟨D,hD,he⟩ := h δ hδ
    exact ⟨D.regions,hD.confidence,he.mono fun x hx =>
      D.answer_short ((D.answers.first_lt_top x).mp hx)⟩
  intro h δ hδ
  obtain ⟨D,hD,he⟩ := safe hp f hδ
  exact ⟨D,hD,he θ h⟩

theorem stopping_iff :
    (∀ δ : ℝ, 0 < δ → ∃ D : Decision Bool A, StreamSafe (actions ∘ p) f D δ ∧
      ∀ θ, ∀ᵐ x ∂actions (p θ), D.answers.first x < ⊤) ↔ ∀ θ, eligible p f θ := by
  constructor
  · intro h θ
    refine (stopping_at_iff hp θ).mp fun δ hδ => ?_
    obtain ⟨D,hD,he⟩ := h δ hδ
    exact ⟨D,hD,he θ⟩
  intro h δ hδ
  obtain ⟨D,hD,he⟩ := safe hp f hδ
  exact ⟨D,hD,fun θ => he θ (h θ)⟩

end Rati.SLT.DiscountProbe.Ages.CompactSpeed
