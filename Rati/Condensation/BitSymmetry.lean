/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitWeigh

/-!
# Symmetric integer averages preserve the low-order cancellations
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Finset Equiv
variable {n r : ℕ} {k : Fin (n + 1)} {σ : Law Bool}

theorem falseCount_perm (w : Fin n → Bool) (π : Perm (Fin n)) :
    falseCount (w ∘ π) = falseCount w := by
  have h : falseSlots (w ∘ π) = (falseSlots w).map π.symm.toEmbedding := by
    ext i
    simp [falseSlots]
  apply Fin.ext
  simp [falseCount, h]

theorem words_perm (x y : Words k) : ∃ π : Perm (Fin n), x.val ∘ π = y.val := by
  have h : (falseSlots y.val).card = (falseSlots x.val).card :=
    congrArg Fin.val (y.property.trans x.property.symm)
  obtain ⟨π,e⟩ := Perm.exists_map_finset_eq _ _ h
  refine ⟨π, funext fun i => ?_⟩
  have b : π i ∈ falseSlots x.val ↔ i ∈ falseSlots y.val := by
    rw [← e]
    simp
  simpa [falseSlots] using b

/-- Sum over all permutations of the input positions. -/
def symSum (u : (Fin n → Bool) → ℤ) (w : Fin n → Bool) :=
  ∑ π : Perm (Fin n), u (w ∘ π)

theorem symSum_eq (u : (Fin n → Bool) → ℤ) (x y : Words k) :
    symSum u x.val = symSum u y.val := by
  obtain ⟨π,e⟩ := words_perm x y
  rw [symSum, symSum, ← e]
  exact (Equiv.sum_comp (Equiv.mulLeft π) (fun ρ : Perm (Fin n) => u (x.val ∘ ρ))).symm

theorem symSum_layer (u : (Fin n → Bool) → ℤ) (k : Fin (n + 1)) :
    ∑ w : Words k, symSum u w.val =
      (Fintype.card (Perm (Fin n)) : ℤ) * ∑ w : Words k, u w.val := by
  unfold symSum
  rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun π _ => ?_
  let e : Perm (Fin n → Bool) := π.symm.arrowCongr (Equiv.refl Bool)
  let g : Perm (Words k) := Equiv.subtypeEquiv e (fun w => by
    change falseCount w = k ↔ falseCount (w ∘ π) = k
    rw [falseCount_perm])
  exact Equiv.sum_comp g (fun w => u w.val)

theorem symSum_mul (u : (Fin n → Bool) → ℤ) (x : Words k) :
    (n.choose k : ℤ) * symSum u x.val =
      (Fintype.card (Perm (Fin n)) : ℤ) * ∑ w : Words k, u w.val := by
  rw [← symSum_layer, ← word_count, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_congr rfl fun y _ => symSum_eq u x y

theorem below_perm {u : (Fin n → Bool) → ℝ} (a : OrthogonalBelow σ r u)
    (π : Perm (Fin n)) : OrthogonalBelow σ r (fun w => u (w ∘ π)) := by
  intro s h v t
  have c : (touched π s).card ≤ s.card := by
    rw [← card_image_of_injective _ π.injective]
    exact card_le_card (image_subset_iff.mpr fun _ h => (mem_touched _).mp h)
  have b : Centered (fun _ => σ) s.card u :=
    below_succ.mp (a.mono h)
  exact b.overlap π.injective t c

end Rati.Condensation.Law.BitPoly
