/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

/-- Two distinct positive event probabilities whose sum is below one
require at least three points. Pick a point in the first event, one
in the second outside the first, and one outside both. -/
theorem three_points (a : HasEvent μ q) (b : HasEvent μ r)
    (pos : 0 < q) (lt : q < r) (small : q + r < 1) : 3 ≤ Fintype.card U := by
  classical
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  obtain ⟨i,ui⟩ := (μ.mass_pos_iff u true).mp pos
  obtain ⟨j,uj,vj⟩ : ∃ j, u j = false ∧ v j = true := by
    by_contra! none
    apply lt.not_ge
    apply Finset.sum_le_sum
    intro j _
    cases e : u j with
    | false => simp [none j e]
    | true => cases v j <;> simp [μ.p.nonneg]
  obtain ⟨k,uk,vk⟩ : ∃ k, u k = false ∧ v k = false := by
    by_contra! none
    apply small.not_ge
    rw [Law.mass,Law.mass,← Finset.sum_add_distrib,← μ.p.sum_eq_one]
    apply Finset.sum_le_sum
    intro k _
    cases e : u k with
    | false => cases f : v k <;> simp_all
    | true => cases v k <;> simp [μ.p.nonneg]
  have ij : i ≠ j := fun e => by simp [e,uj] at ui
  have ik : i ≠ k := fun e => by simp [e,uk] at ui
  have jk : j ≠ k := fun e => by simp [e,vk] at vj
  simpa [ij,ik,jk] using (Finset.card_le_univ ({i,j,k} : Finset U))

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
