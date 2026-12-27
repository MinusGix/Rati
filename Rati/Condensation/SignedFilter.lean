/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OrthogonalBlocks

/-!
# Truncated product weights for a pair of opposite biases

With c p = 1/2 the factors at slopes c and -c have means 1 and 0.
Terms with more than r zero-mean factors are invisible to any test
on r letters. Swapping the slopes interchanges the two tails.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
namespace SignedFilter
variable {n r : ℕ} {c : ℝ} {σ : Law Bool}

def factor (c : ℝ) (b : Bool) := 1 / 2 + if b then c else 0

def term (c : ℝ) (s : Finset (Fin n)) (w : Fin n → Bool) :=
  ∏ i, factor (if i ∈ s then -c else c) (w i)

def small (n r : ℕ) := univ.filter (fun s : Finset (Fin n) => s.card ≤ r)

def low (c : ℝ) (r : ℕ) (w : Fin n → Bool) := ∑ s ∈ small n r, term c s w

theorem term_split (c : ℝ) (s : Finset (Fin n)) (w : Fin n → Bool) :
    term c s w = (∏ i ∈ s, factor (-c) (w i)) * ∏ i ∈ sᶜ, factor c (w i) := by
  rw [term, ← prod_mul_prod_compl s]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i h => by rw [ite_eq_left h])
    (prod_congr rfl fun i h => by rw [ite_eq_right (mem_compl.mp h)])

theorem total (c : ℝ) (w : Fin n → Bool) : ∑ s, term c s w = 1 := by
  simp_rw [term_split]
  rw [← Fintype.prod_add (fun i => factor (-c) (w i)) (fun i => factor c (w i))]
  exact prod_eq_one fun i _ => by cases w i <;> norm_num [factor]; ring

theorem vanishes (z : c * σ.p true = 1 / 2) {s : Finset (Fin n)} {a : ℝ}
    (h : ∀ A : Finset (Fin n), A.card ≤ r →
      ∃ i ∉ A, (if i ∈ s then -a else a) = -c) :
    OrthogonalBelow σ (r+1) (term a s) := by
  intro A l v u
  obtain ⟨i,o,b⟩ := h A (Nat.le_of_lt_succ l)
  apply u.zero_of_avg (fun _ => σ) o
  intro w
  let f (j : Fin n) (y : Bool) := factor (if j ∈ s then -a else a) y
  have e (y) : term a s (update w i y) =
      (∏ j ∈ univ.erase i, f j (w j)) * factor (-c) y := by
    rw [term, ← prod_erase_mul _ _ (mem_univ i), update_self,b]
    refine congrArg (· * factor (-c) y) (prod_congr rfl fun j u => ?_)
    rw [update_of_ne (ne_of_mem_erase u)]
  have m : σ.p.expect (factor (-c)) = 0 := by
    have o := σ.p.sum_eq_one
    rw [Fintype.sum_bool] at o
    simp only [ProbDist.expect,Fintype.sum_bool,factor, Bool.false_eq_true,↓reduceIte]
    linarith only [o,z]
  simp only [avg,e,ProbDist.expect_const_mul,m,mul_zero]

theorem positive (z : c * σ.p true = 1 / 2) (r n : ℕ) :
    OrthogonalBelow σ (r+1) (fun w : Fin n → Bool => low c r w - 1) := by
  have u (w : Fin n → Bool) : low c r w - 1 = -1 * ∑ s ∈ (small n r)ᶜ, term c s w := by
    have h := sum_add_sum_compl (small n r) (fun s => term c s w)
    rw [total] at h
    rw [low]
    linarith only [h]
  simp_rw [u]
  apply OrthogonalBelow.scale
  refine OrthogonalBelow.sum fun s l => vanishes z fun A b => ?_
  have t : r < s.card := by simpa [small] using l
  obtain ⟨i,m,v⟩ := Finset.not_subset.mp (mt Finset.card_le_card (b.trans_lt t).not_ge)
  exact ⟨i,v,ite_eq_left m⟩

theorem negative (z : c * σ.p true = 1 / 2) (b : 2 * r < n) :
    OrthogonalBelow σ (r+1) (low (-c) r (n := n)) := by
  refine OrthogonalBelow.sum fun s l => vanishes z fun A h => ?_
  have t : s.card ≤ r := (mem_filter.mp l).2
  have v : A.card < sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨i,m,u⟩ := Finset.not_subset.mp (mt Finset.card_le_card v.not_ge)
  exact ⟨i,u,ite_eq_right (mem_compl.mp m)⟩

end SignedFilter

end Rati.Condensation.Law.Marginal
