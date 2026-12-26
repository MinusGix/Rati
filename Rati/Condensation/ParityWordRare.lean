/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordUniform
import Rati.Condensation.ParityWordMask

/-!
# The rarest report sets the threshold for arbitrary finite masks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak Filter Topology
variable {k : ℕ} {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V)

private theorem has_smallest : ∃ u, ∀ v, α.p u ≤ α.p v := by
  have ne : Nonempty U := by by_contra! empty; simpa using α.p.sum_eq_one
  obtain ⟨u,_,h⟩ := Finset.univ.exists_min_image (fun v => α.p v) Finset.univ_nonempty
  exact ⟨u,fun v => h v (Finset.mem_univ _)⟩

/-- Choose one atom of minimum probability. -/
def smallest := (has_smallest α).choose

/-- The smallest probability of any private atom at either reader. -/
def leastAtom := min (α.p (smallest α)) (β.p (smallest β))

theorem least_left (u : U) : leastAtom α β ≤ α.p u :=
  (min_le_left _ _).trans ((has_smallest α).choose_spec u)

theorem least_right (v : V) : leastAtom α β ≤ β.p v :=
  (min_le_right _ _).trans ((has_smallest β).choose_spec v)

theorem least_range : leastAtom α β ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨lt_min (α.pos _) (β.pos _), (min_le_left _ _).trans ?_⟩
  exact (Finset.single_le_sum (f := fun u => α.p u) (fun i _ => α.p.nonneg i)
    (Finset.mem_univ _)).trans_eq α.p.sum_eq_one

/-- Probability of the rarest complete report. -/
def rarest (k : ℕ) := wordMass k * leastAtom α β

theorem rarest_range (hk : 0 < k) : rarest α β k ∈ Ioc (0 : ℝ) (wordMass k) :=
  ⟨mul_pos (mass_range hk).1 (least_range α β).1,
    mul_le_of_le_one_right (mass_range hk).1.le (least_range α β).2⟩

/-- The same finite threshold calculation for *all* private alphabets.
Only their smallest atom enters the normalized criterion and its error. -/
theorem masked_bracket (n : Noise) (hk : 0 < k) :
    let m := rarest α β k
    (normalized n k m < 1 - radius k m → value n α β k = k * information n) ∧
    (1 ≤ normalized n k m → value n α β k < k * information n) := by
  have b := rarest_range α β hk
  have t := normalized_bounds (k := k) n (m := rarest α β k)
    ⟨b.1,b.2.trans_lt (mass_range hk).2⟩
  constructor
  · intro a
    exact masked_no_gain n α β hk (least_range α β)
      (least_left α β) (least_right α β) (t.1 a)
  intro a
  have h := t.2 a
  rw [rarest,leastAtom] at h
  rcases le_total (α.p (smallest α)) (β.p (smallest β)) with e|e
  · rw [min_eq_left e] at h
    exact masked_gain n α β hk (smallest α) (smallest β) false h
  rw [min_eq_right e] at h
  exact masked_gain n α β hk (smallest α) (smallest β) true h

/-- Uniform even if the masks, source and word length all vary.
At fixed positive length the same estimate holds as the minimum
private probability goes to zero. -/
theorem uniform_threshold (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V)
      (n : Noise) (k : ℕ), 0 < k → rarest α β k ≤ wordMass N →
      let z := normalized n k (rarest α β k)
      ((k:ℝ)^d * (1-z) ≥ ε → value n α β k = k * information n) ∧
      (1 ≤ z → value n α β k < k * information n) := by
  obtain ⟨N,b⟩ := radius_uniform d he
  refine ⟨N,?_⟩
  intro U V u v α β n k hk low
  obtain ⟨pos,le⟩ := rarest_range α β hk
  refine ⟨fun h => (masked_bracket α β n hk).1 ?_,(masked_bracket α β n hk).2⟩
  have a := lt_of_mul_lt_mul_left ((b k hk _ pos le low).trans_le h)
    (pow_nonneg (Nat.cast_nonneg k) d)
  linarith only [a]

end Rati.Condensation.NoisyParity.Words.Silence
