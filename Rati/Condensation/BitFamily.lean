/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CommonCopy
import Rati.Condensation.BitFamilyPolynomial
import Rati.Condensation.BitCopy
import Rati.Condensation.BitProduct

/-!
# Copying under uncertainty about the bias
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Marginal
variable {σ τ : Law Bool} {A B : ℤ[X]}

/-- A whole family admits a common rule precisely when its biases
are roots of one passing polynomial. -/
theorem common_bit_iff (S : Set (Law Bool)) :
    CommonPair S ↔ ∃ Q : ℤ[X], Passes Q ∧ ∀ μ ∈ S, aeval (μ.p true) Q = 0 := by
  rw [common_draw_iff]
  constructor
  · rintro ⟨m,f,h⟩
    let T := (fun μ : Law Bool => μ.p true) '' S
    have s : T ⊆ Ioo (0 : ℝ) 1 := by
      rintro _ ⟨μ,_,rfl⟩
      exact bit_inside μ true
    obtain ⟨Q,a,b⟩ := common_polynomial s (F := Flat.event weight f) (by
      rintro _ ⟨μ,u,rfl⟩
      apply fixed_event
      have e (b : Bool) : hit true b = if b then 1 else 0 := by cases b <;> simp [hit]
      simpa only [e] using h μ u true)
        (endpoints f).1 (endpoints f).2
    exact ⟨Q,a,fun μ u => b _ ⟨μ,u,rfl⟩⟩
  rintro ⟨Q,t,b⟩
  obtain ⟨m,f,y⟩ := t.isolated
  exact ⟨m,f,fun μ u => y μ (b μ u)⟩

/-- For two different irreducible polynomials the extra compatibility
condition is an integer Bézout identity between them. -/
theorem two_bits_iff (i : Irreducible A) (j : Irreducible B)
    (a : aeval (σ.p true) A = 0) (b : aeval (τ.p true) B = 0) (d : ¬ A ∣ B) :
    CommonPair {σ, τ} ↔ Passes A ∧ Passes B ∧ IsCoprime A B := by
  rw [common_bit_iff]
  constructor
  · rintro ⟨Q,w,h⟩
    have u := int_dvd i a (h σ (by simp))
    have v := int_dvd j b (h τ (by simp))
    exact ⟨w.of_dvd u,w.of_dvd v,factors_coprime w i u v d⟩
  intro t
  refine ⟨A * B, passes_mul_iff.mpr t,fun μ u => ?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u
  rcases u with rfl | rfl <;> simp [a,b]

end Rati.Condensation.TwoReader.Experiment
