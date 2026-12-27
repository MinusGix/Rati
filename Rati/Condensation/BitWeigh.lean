/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitOrthogonal
import Rati.Condensation.BitPartition
import Rati.Condensation.BernsteinAtom
import Rati.Condensation.BlockPinning

/-!
# The probability polynomial of a signed statistic
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Finset
variable {n m : ℕ} {P : ℤ[X]}

/-- A Hamming layer, indexed by the number of false bits. -/
abbrev Words (k : Fin (n + 1)) := {w : Fin n → Bool // falseCount w = k}

def weighted (u : (Fin n → Bool) → ℤ) : ℤ[X] :=
  ∑ w, C (u w) * ∏ i, weight (w i)

theorem layer_weighted (u : (Fin n → Bool) → ℤ) (k : Fin (n + 1)) :
    layer n k (weighted u) = ∑ w : Words k, u w.val := by
  rw [weighted, layer_sum, ← sum_subtype (univ.filter (fun w => falseCount w = k))
    (by simp : ∀ w, w ∈ univ.filter (fun w => falseCount w = k) ↔ falseCount w = k) u,
    sum_filter]
  apply sum_congr rfl
  intro w _
  rw [word_weight, layer_C_mul, layer_atom (Nat.le_of_lt_succ (falseCount w).isLt)]
  simp only [Fin.val_inj, mul_ite, mul_one, mul_zero]

theorem weighted_mean (u : (Fin n → Bool) → ℤ) (σ : Law Bool) :
    aeval (σ.p true) (weighted u) = (σ.iid n).p.expect (fun w => (u w : ℝ)) := by
  simp only [weighted, map_sum, map_mul, map_prod, weight_prob, aeval_C,
    ProbDist.expect, iid_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem polar_mean (b : P.natDegree ≤ m) (σ : Law Bool) :
    (σ.iid (width m)).p.expect (fun w => (polar m P w : ℤ)) = aeval (σ.p true) P := by
  have h : Contact (σ.p true) (aeval (σ.p true) P) 1 P := by
    rw [Contact, pow_one, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C,
      aeval_def, eval₂_eq_eval_map,sub_self]
  have c := h.polar (r := 0) b (s := ∅) (by simp) (fun _ => 1) (fun _ _ _ => rfl)
  simpa only [mul_one,ProbDist.expect_sub,ProbDist.expect_const,sub_eq_zero] using! c

/-- The signed realization preserves the full probability polynomial,
so it has precisely the required total on each Hamming layer. -/
theorem weighted_polar (b : P.natDegree ≤ m) : weighted (polar m P) = P := by
  have v : Function.Injective (algebraMap ℤ ℝ) := by intro x y h; simpa using h
  apply Polynomial.map_injective _ v
  apply eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono ?_
  intro p hp
  change eval p _ = eval p _
  let σ := TwoReader.toss p hp
  have h := (weighted_mean (polar m P) σ).trans (polar_mean b σ)
  rwa [aeval_def, eval₂_eq_eval_map, aeval_def, eval₂_eq_eval_map] at h

theorem polar_layer (b : P.natDegree ≤ m) (k : Fin (width m + 1)) :
    ∑ w : Words k, polar m P w.val = layer (width m) k P := by
  rw [← layer_weighted, weighted_polar b]

end Rati.Condensation.Law.BitPoly
