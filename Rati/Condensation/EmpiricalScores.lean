/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DistinctIndices
import Rati.Condensation.SignedCounts
import Rati.Condensation.UniformImage
import Rati.Condensation.ReferenceEntropy

/-!
# Turning positive means into positive integer scores

Sum a fixed integer score over the injections into a longer
word. With replacement the average is its value at the empirical
law. Removing repetitions costs uniformly little. Every summand
that survives preserves the original inspection equations.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Sampling
open Finset Function Rati.Learning

open Filter
variable {E D : Type} [Fintype E] [Fintype D] {m n N r : ℕ} {σ : Law E} {κ : Law D}

/-- The empirical law may have zero entries. -/
theorem empirical [NeZero n] (x : Fin n → E) (f : (Fin m → E) → ℤ) :
    value ((uniformOn (Fin n)).mass x) f * (n : ℝ)^m =
      ∑ i : Fin m → Fin n, (f (x ∘ i) : ℝ) := by
  let μ := uniformOn (Fin n)
  have h : μ.IsUniform := uniformOn_uniform
  have a : value (μ.mass x) f = ∑ i : Fin m → Fin n, (μ.iid m).p i * (f (x ∘ i) : ℝ) := by
    rw [value]
    simp_rw [← μ.iid_mass m x]
    exact (μ.iid m).group_on (word m x) univ (fun _ => mem_univ _) (fun y => f y)
  rw [a,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have l : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [iid_apply,h.value,Fintype.card_fin,prod_const,card_univ]
  rw [mul_right_comm,← mul_pow,inv_mul_cancel₀ l,one_pow,one_mul]

def symmScore (n : ℕ) (f : (Fin m → E) → ℤ) (x : Fin n → E) : ℤ :=
  ∑ i : Fin m ↪ Fin n, f (x ∘ i)

theorem symm_pos (σ : Law E) {f : (Fin m → E) → ℤ}
    (a : ∀ y ∈ simplex E, 0 < value y f) :
    ∀ᶠ n : ℕ in atTop, ∀ x, 0 < symmScore n f x := by
  obtain ⟨y,s,t⟩ := (compact_simplex E).exists_isMinOn ⟨_,source_mem σ⟩
    (value_cts f).continuousOn
  obtain ⟨C,b⟩ := Finite.bddAbove_range fun x => (f x : ℝ)
  filter_upwards [positive_distinct m C (a y s),eventually_gt_atTop 0] with n h p
  let _ : NeZero n := ⟨p.ne'⟩
  intro x
  let μ := uniformOn (Fin n)
  have v := t (mem_simplex (μ.mass_nonneg x) (μ.mass_sum x))
  have z := h (fun i => (f (x ∘ i) : ℝ)) (fun _ => b (Set.mem_range_self _))
    ((mul_le_mul_of_nonneg_right v (show 0 ≤ (n : ℝ)^m by positivity)).trans_eq
      (empirical x f))
  simpa only [symmScore,← Int.cast_sum,Int.cast_pos] using z

theorem Counts.symm {f : D → (Fin m → E) → ℤ} (a : Counts σ κ r N f) (n : ℕ) :
    Counts σ κ r (Fintype.card (Fin m ↪ Fin n) * N) (fun d => symmScore n (f d)) := by
  constructor
  · intro x
    simp only [symmScore]
    rw [sum_comm]
    simp only [a.total,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  intro d
  have h := Realizes.sum (s := (univ : Finset (Fin m ↪ Fin n)))
    (q := fun _ => (N : ℝ) * κ.p d) (f := fun i w => f d (w ∘ i))
    (fun i _ => (a.mean d).view i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,mul_assoc] using! h

theorem positive_counts (s : ∀ d, Signed σ r (κ.p d)) (a : ∀ d, Positive σ (κ.p d)) :
    ∃ (n N : ℕ) (f : D → (Fin n → E) → ℤ),
      0 < N ∧ Counts σ κ r N f ∧ ∀ d x, 0 < f d x := by
  obtain ⟨_,_,h⟩ := normalize s
  obtain ⟨m,N,f,l,u,v⟩ := h.positive a
  have t : ∀ᶠ n : ℕ in atTop, ∀ d x, 0 < symmScore n (f d) x :=
    eventually_all.mpr fun d => symm_pos σ (v d)
  obtain ⟨n,k,w⟩ := ((eventually_ge_atTop m).and t).exists
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb k⟩
  exact ⟨_,_,_,Nat.mul_pos Fintype.card_pos l,u.symm n,w⟩

end Rati.Condensation.Law.Marginal.Arithmetic.Sampling
