/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityKeepAtoms
import Rati.Condensation.ParityRestoreEvents

/-!
# Bounded masks with event probabilities close to the originals

Protect atoms at least as heavy as the required precision. Compress
the two masks independently, retaining the cost inequality and a
way back to the original subset probabilities.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

variable {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {μ : Law U} {ν : Law V} {α : Law A} {β : Law B} {δ η x : ℝ}

/-- An alphabet bound independent of the source masks. -/
def size (δ : ℝ) := ⌊1/δ⌋₊ + 3

/-- Any event in the smaller law can be matched in the original
to within the specified tolerance. -/
def Restores (μ : Law U) (α : Law A) (δ : ℝ) : Prop :=
  ∀ ⦃x η : ℝ⦄, near α.p x η → near μ.p x (η + δ)

theorem bounded_left (n : Noise) (μ : Law U) (ν : Law V) (d : 0 < δ) :
    ∃ (A : Type) (_ : Fintype A) (α : Law A),
      Fintype.card A ≤ size δ ∧ Restores μ α δ ∧ fixedValue n α ν ≤ fixedValue n μ ν := by
  classical
  let s := Finset.univ.filter fun i => δ ≤ μ.p i
  have a := s.card_nsmul_le_sum μ.p δ (fun _ h => (Finset.mem_filter.mp h).2)
  rw [nsmul_eq_mul] at a
  have b : s.card ≤ ⌊1/δ⌋₊ := Nat.le_floor ((le_div_iff₀ d).mpr
    (a.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => μ.p.nonneg i)).trans_eq μ.p.sum_eq_one)))
  obtain ⟨A,_,α,e,card,keep,le⟩ := reduce_left n μ ν s
  refine ⟨A,inferInstance,α,card.trans (Nat.add_le_add_right b _),?_,le⟩
  intro x η h
  have small (i : U) (out : i ∉ s) : μ.p i < δ := by
    exact lt_of_not_ge fun hi => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  exact transfer s d small (α.mass_nonneg e) (α.mass_sum e) keep ((near_embedding e x η).mpr h)

theorem bounded (n : Noise) (μ : Law U) (ν : Law V) (d : 0 < δ) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (α : Law A) (β : Law B),
      Fintype.card A ≤ size δ ∧ Fintype.card B ≤ size δ ∧
      Restores μ α δ ∧ Restores ν β δ ∧ fixedValue n α β ≤ fixedValue n μ ν := by
  obtain ⟨A,_,α,na,a,l⟩ := bounded_left n μ ν d
  obtain ⟨B,_,β,nb,b,r⟩ := bounded_left n ν α d
  rw [fixed_swap n β α,fixed_swap n ν α] at r
  exact ⟨A,B,inferInstance,inferInstance,α,β,na,nb,a,b,r.trans l⟩

/-- Either reader may have priority. -/
def matchesAt (q r δ : ℝ) (w : U → ℝ) (v : V → ℝ) : Prop :=
  (near w q δ ∧ near v r δ) ∨ (near v q δ ∧ near w r δ)

theorem Restores.pair {q r : ℝ} (a : Restores μ α δ) (b : Restores ν β δ)
    (h : matchesAt q r η α.p β.p) : matchesAt q r (η+δ) μ.p ν.p := by
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨a x,b y⟩
  exact Or.inr ⟨b x,a y⟩

omit [Fintype U] [Fintype V] in
theorem open_matches (q r δ : ℝ) :
    IsOpen {z : (U → ℝ) × (V → ℝ) | matchesAt q r δ z.1 z.2} :=
  (((open_near _ _).preimage continuous_fst).inter
    ((open_near _ _).preimage continuous_snd)).union
    (((open_near _ _).preimage continuous_snd).inter ((open_near _ _).preimage continuous_fst))

omit [Fintype A] [Fintype B] in
theorem matches_embedding [Finite A] [Finite B] (e : U ↪ A) (f : V ↪ B) (q r δ : ℝ) :
    matchesAt q r δ (μ.mass e) (ν.mass f) ↔ matchesAt q r δ μ.p ν.p := by
  simp only [matchesAt,near_embedding]

end Rati.Condensation.NoisyParity.Masks.Stability
