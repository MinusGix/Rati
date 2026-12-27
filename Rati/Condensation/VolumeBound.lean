/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordAtom

/-!
# From the pointwise bound to the number of possible words
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset WordKernel
variable {D E : Type} [Fintype D] [Fintype E] {κ : Law D} {ν : Law E}
    {n r m t s : ℕ}

namespace WordKernel

theorem mean_weight (κ : Law D) :
    κ.p.expect (weight κ) = Fintype.card D - (1 : ℝ) := by
  simp [ProbDist.expect,weight,mul_sub,(κ.pos _).ne',sum_sub_distrib,κ.p.sum_eq_one]

theorem weight_mean (κ : Law D) (s : Finset (Fin n)) :
    (κ.iid n).p.expect (fun w => ∏ i ∈ s, weight κ (w i)) =
      (Fintype.card D - (1 : ℝ)) ^ s.card := by
  let f (i : Fin n) (x : D) := if i ∈ s then weight κ x else 1
  have e (w : Fin n → D) : ∏ i, f i (w i) = ∏ i ∈ s, weight κ (w i) :=
    Fintype.prod_ite_mem s _
  have y (i) : κ.p.expect (f i) = if i ∈ s then Fintype.card D - (1:ℝ) else 1 := by
    by_cases h : i ∈ s <;> simp [f,h,mean_weight]
  have a := κ.iid_factor n f
  simp_rw [e,y] at a
  rw [Fintype.prod_ite_mem s (fun _ => Fintype.card D - (1:ℝ)),prod_const] at a
  exact a

def count (q n t : ℕ) := ∑ a ∈ SignedFilter.small n t, (q - 1) ^ a.card

theorem mean_volume (κ : Law D) (n t : ℕ) :
    (κ.iid n).p.expect (fun w => volume κ w t) = (count (Fintype.card D) n t : ℝ) := by
  have := κ.nonempty
  have l : 1 ≤ Fintype.card D := Fintype.card_pos
  simp only [ProbDist.expect,volume,mul_sum,count,Nat.cast_sum,Nat.cast_pow,
    Nat.cast_sub l,Nat.cast_one]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun s _ => weight_mean κ s

theorem volume_degree (κ : Law D) (n t : ℕ) : Degree t (fun w : Fin n → D => volume κ w t) :=
  .sum _ fun s m => .term (s := s) (mem_filter.mp m).2 fun _ _ e =>
    prod_congr rfl fun i a => congrArg (weight κ) (e i a)

end WordKernel

open Classical in
/-- A lower bound for the size of the actual support, even with unequal probabilities. -/
theorem Tuples.support_bound {f : E → Fin n → D} (h : Tuples ν f κ id r) (l : 2 * t ≤ r) :
    WordKernel.count (Fintype.card D) n t ≤ (Finset.univ.image f).card := by
  have e : ν.p.expect (fun w => volume κ (f w) t) =
      (WordKernel.count (Fintype.card D) n t : ℝ) :=
    (h.degree ((volume_degree κ n t).mono (by omega))).trans (mean_volume κ n t)
  have a := ν.group_on f (Finset.univ.image f)
    (fun y => Finset.mem_image_of_mem _ (Finset.mem_univ y))
    (fun w => volume κ w t)
  have b := sum_le_sum (s := Finset.univ.image f) (fun i _ => h.word_bound l i)
  rw [sum_const,nsmul_eq_mul,mul_one] at b
  exact Nat.cast_le (α := ℝ) |>.mp (e.symm.trans_le (a.symm.trans_le b))

/-- Any deterministic sampler needs at least this many input atoms. -/
theorem Tuples.count_bound {f : E → Fin n → D} (h : Tuples ν f κ id r) (l : 2 * t ≤ r) :
    WordKernel.count (Fintype.card D) n t ≤ Fintype.card E := by
  classical
  exact (h.support_bound l).trans (card_image_le.trans_eq card_univ)

end Rati.Condensation.Law.Marginal
