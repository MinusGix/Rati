/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityExpansion

/-!
# Small singleton costs force concentration

A change on the parity square costs at least h(p). An assignment constant
on the square has to pay the surprise of that label under the overall law.
Conversely, a very frequent label leaves little joint excess to save.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Rati.Learning

variable {E F S U V : Type} [Fintype E] [Fintype F] [Fintype U] [Fintype V]

private theorem cross_entropy (α : Law F) (ρ : Law E) (f : F → S) (s : E → S)
    (sub : Set.range f ⊆ Set.range s) :
    α.H f ≤ α.p.expect (fun w => -log (ρ.mass s (f w))) := by
  classical
  let A := Finset.univ.image s
  have covers (w : F) : f w ∈ A := by
    obtain ⟨e, he⟩ := sub ⟨w, rfl⟩
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, he⟩
  have a : ∑ z ∈ A, α.mass f z = 1 := by
    simpa [α.p.sum_eq_one] using α.group_on f A covers (fun _ => 1)
  have b : ∑ z ∈ A, ρ.mass s z = 1 := by
    simpa [ρ.p.sum_eq_one] using ρ.group s (fun _ => 1)
  rw [Law.H, ProbDist.expect, ← α.group_on f A covers (fun z => -log (α.mass f z)),
    ← α.group_on f A covers (fun z => -log (ρ.mass s z))]
  calc
    _ = ∑ z ∈ A, (α.mass f z * -log (α.mass f z) + (α.mass f z - ρ.mass s z)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, a, b, sub_self, add_zero]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
      have pos := ρ.mass_pos s e
      by_cases zero : α.mass f (s e) = 0
      · simp [zero, pos.le]
      have h := sub_le_mul_log_div (α.mass_nonneg f (s e)) pos.le (fun _ => pos.ne')
      rw [log_div zero pos.ne'] at h
      linarith only [h]

variable {n : Noise} {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V}

/-- For every budget up to the boundary cost of the parity square,
a cheaper pair of singletons forces a label with surprise below budget. -/
theorem common_label_of_le (push : ρ.Push (law n μ ν) proj) (s : E → S)
    {budget : ℝ} (le : budget ≤ binEntropy n.p)
    (small : ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) < budget) :
    ∃ e, -log (ρ.mass s (s e)) < budget := by
  by_contra! every
  let price := fun z => -log (ρ.mass s z) - budget
  have expected {A : Type} [Fintype A] (α : Law A) (f : A → S) :
      α.p.expect (price ∘ f) = α.p.expect (fun w => -log (ρ.mass s (f w))) - budget := by
    unfold price
    simp only [Function.comp_def, ProbDist.expect_sub, ProbDist.expect_const]
  have cap : gain ρ s (obs false ∘ proj) (obs true ∘ proj) ≤ ρ.p.expect (price ∘ s) := by
    apply gain_le push
    intro f sub
    by_cases zero : (square n).H f = 0
    · have nonneg : 0 ≤ (square n).p.expect (price ∘ f) := by
        apply Finset.sum_nonneg
        intro w _
        obtain ⟨e, he⟩ := sub ⟨w, rfl⟩
        apply mul_nonneg ((square n).pos w).le
        rw [Function.comp_apply, ← he]
        exact sub_nonneg.mpr (every e)
      have sides := (square_bound n f).1
      rw [zero, mul_zero] at sides
      have le := nonneg_of_mul_nonneg_right sides (log_pos (by norm_num : (1 : ℝ) < 2))
      rw [gain, zero]
      linarith only [le, nonneg]
    rw [expected, gain]
    exact sub_le_sub (cross_entropy _ ρ _ _ sub) (le.trans (square_boundary n f zero))
  rw [expected, gain] at cap
  exact small.not_ge (sub_le_sub_iff_left _ |>.mp cap)

/-- Below the cost of two changed edges, some label has surprise smaller
than h(p), regardless of the number or weights of the masks. -/
theorem common_label (push : ρ.Push (law n μ ν) proj) (s : E → S)
    (small : ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) < binEntropy n.p) :
    ∃ e, -log (ρ.mass s (s e)) < binEntropy n.p :=
  common_label_of_le push s le_rfl small

private theorem price_away (α : Law F) (f : F → S) (z : S) (k : ℝ) [DecidableEq S] :
    α.p.expect ((fun a => if a = z then 0 else k) ∘ f) = k * (1 - α.mass f z) := by
  rw [← α.p.sum_eq_one, Law.mass, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : f w = z <;> simp [h, mul_comm]

/-- Each square assignment with positive gain has to omit the chosen
label from at least one agreeing cell, of mass (1-p)/2. -/
theorem gain_away (push : ρ.Push (law n μ ν) proj) (s : E → S) (z : S) :
    gain ρ s (obs false ∘ proj) (obs true ∘ proj) ≤
      (2 * (log 2 - binEntropy n.p) / (1 - n.p)) * (1 - ρ.mass s z) := by
  classical
  let I := log 2 - binEntropy n.p
  let k := 2 * I / (1 - n.p)
  have pos : 0 < I := sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith [n.small]))
  have den : 0 < 1 - n.p := by linarith [n.small]
  have nonneg : 0 ≤ k := (div_pos (mul_pos (by norm_num) pos) den).le
  rw [← price_away ρ s z k]
  apply gain_le push
  intro f _
  have edge (b : Bool) (ne : f (b, b) ≠ z) :
      I ≤ (square n).p.expect ((fun a => if a = z then 0 else k) ∘ f) := by
    have at_b : (square n).p (b, b) * (if f (b, b) = z then 0 else k) = I := by
      rw [ite_eq_right ne]
      change cell n b b * k = I
      simp only [cell, ↓reduceIte, k]
      field_simp
    apply at_b.symm.le.trans
    exact Finset.single_le_sum (f := fun w => (square n).p w * (if f w = z then 0 else k))
      (fun w _ => mul_nonneg ((square n).pos w).le (by split <;> simp [nonneg])) (Finset.mem_univ _)
  have cap : gain (square n) f Prod.fst Prod.snd ≤ I := by
    unfold gain I
    linarith only [square_joint n f]
  by_cases lo : f (false, false) = z
  · by_cases hi : f (true, true) = z
    · apply (sub_nonpos.mpr (square_merged n f z lo hi)).trans
      apply Finset.sum_nonneg
      intro w _
      apply mul_nonneg ((square n).pos w).le
      simp only [Function.comp_apply]
      split <;> simp [nonneg]
    exact cap.trans (edge true hi)
  exact cap.trans (edge false lo)

end Rati.Condensation.NoisyParity.Masks
