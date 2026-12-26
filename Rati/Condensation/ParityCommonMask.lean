/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventSize
import Rati.Condensation.ParityFlagMasks
import Rati.Condensation.ParityPriorityBound

/-!
# Smallest common mask alphabet

Two biased bits with different laws suffice. If the mask laws must be
identical, three values are necessary and sufficient for exact equality.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

open Priority TwoReader

variable {n : Noise} {U : Type} [Fintype U] {μ : Law U} {q r : ℝ}

theorem Fits.identical_lower (fit : Fits n μ μ) (root : Pinned n (pinScore n)) :
    3 ≤ Fintype.card U := by
  obtain ⟨q,lt,_⟩ := root.biases
  have pair : HasEvent μ (firstMark n (pinScore n)) ∧ HasEvent μ (secondMark n (pinScore n)) := by
    rcases fit with a|a <;> exact a
  exact three_points pair.1 pair.2 q lt
    (by linarith only [first_cap n root.1,second_cap n root.1])

theorem fits_ternary (root : Pinned n (pinScore n)) : ∃ μ : Law (Option Bool), Fits n μ μ := by
  obtain ⟨q,lt,r⟩ := root.biases
  obtain ⟨μ,u,v,a,b⟩ := ternary q lt r
  exact ⟨μ,Or.inl ⟨⟨u,a⟩,⟨v,b⟩⟩⟩

theorem High.identical_lower (h : High n) (e : Attains n μ μ) : 3 ≤ Fintype.card U :=
  (h.masks_necessary e).identical_lower h.pin

theorem High.identical_ternary (h : High n) : ∃ μ : Law (Option Bool), Attains n μ μ := by
  obtain ⟨μ,a⟩ := fits_ternary h.pin
  exact ⟨μ,h.mask_iff.mpr a⟩

/-- Different binary biases suffice. Identically distributed binary
masks never attain the minimum in this interval. -/
theorem High.binary (h : High n) : ∃ μ ν : Law Bool, Attains n μ ν ∧ μ ≠ ν := by
  obtain ⟨q,lt,r⟩ := h.pin.biases
  let μ := coin _ q (lt.trans r)
  let ν := coin _ (q.trans lt) r
  have a : HasEvent μ (firstMark n (pinScore n)) :=
    ⟨id,by simp [Law.mass,μ,coin]⟩
  have b : HasEvent ν (secondMark n (pinScore n)) :=
    ⟨id,by simp [Law.mass,ν,coin]⟩
  have e : Attains n μ ν := h.mask_iff.mpr (Or.inl ⟨a,b⟩)
  refine ⟨μ,ν,e,fun eq => ?_⟩
  rw [eq] at e
  have f := h.identical_lower e
  simp at f

theorem High.identical_strict (h : High n) (small : Fintype.card U ≤ 2)
    {E : Type} [Fintype E] {ρ : Law E} {proj : E → World U U}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (law n μ μ) proj) (dec : Decodes (fun i => obs i ∘ proj) a) :
    optimum n < worst ρ (fun i => obs i ∘ proj) a := by
  refine lt_of_le_of_ne (optimum_le push dec) fun eq => ?_
  have e : Attains n μ μ := ⟨_,inferInstance,ρ,proj,_,a,push,dec,eq.symm⟩
  exact (by decide : ¬ 3 ≤ 2) ((h.identical_lower e).trans small)

end Rati.Condensation.NoisyParity.Masks.Weak
