/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitTable
import Rati.Condensation.BalancedFamily

/-!
# Consecutive families with the same cancellations
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Finset Filter
variable {D : Type} [Fintype D] {n r m N : ℕ} {σ : Law Bool}
    {P : D → ℤ[X]} {y : D → ℝ}

theorem table_batch (l : ∀ d, (P d).natDegree ≤ n) (v : ∀ d, aeval (σ.p true) (P d) = y d)
    {A : (Fin n → Bool) → D → ℤ}
    (a : ∀ w d, 0 ≤ A w d) (e : ∀ w, ∑ d, A w d = N)
    (c : ∀ k : Fin (n + 1), ∀ d, ∑ w : Words k, A w.val d = (N : ℤ) * layer n k (P d))
    (u : ∀ d, OrthogonalBelow σ (r + 1) (fun w => (A w d : ℝ) - N * y d)) :
    Batch σ y r n N := by
  classical
  obtain ⟨f,g,b⟩ := table_partition l a e c
  refine ⟨f,fun i d => mean_zero ?_,fun d => ?_⟩
  · rw [← mass_eval, g, v]
  convert u d using 1
  funext w
  simp only [one_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul, ← b w d, hit]
  push_cast
  rfl

theorem blend_batch (s : ∑ i, P i = 1)
    (l : ∀ d, (P d).natDegree ≤ m)
    (h : ∀ d k, 0 ≤ layer (width m) k (P d) ∧
      (P d ≠ 0 → 0 < k → k < width m → 0 < layer (width m) k (P d)))
    (a : ∀ d, Contact (σ.p true) (y d) (r + 1) (P d))
    {t b : ℕ} (v : ∀ d w, (polar m (P d) w).natAbs ≤ t) (e : b ≤ 1) :
    Batch σ y r (width m) (batchSize (width m) t b) := by
  refine table_batch (P := P) (fun d => (l d).trans (width_ge _))
    (fun d => (a d).value (Nat.succ_pos _))
    (A := fun w d => blend t b (polar m (P d)) w)
    (fun w d => blend_nonneg (l d) (h d) w (v d w) e) ?_ ?_ ?_
  · apply blend_total (u := fun d => polar m (P d))
    intro w
    rw [← polar_sum,s]
    simpa using polar_C m (1 : ℤ) w
  · intro k d
    rw [blend_layer,polar_layer (l d)]
  intro d
  exact below_blend t b (below_succ.mpr ((a d).polar (l d)))

/-- Two lists of consecutive lengths, both on the same input bits. -/
theorem consecutive_batches (s : ∑ i, P i = 1) (h : ∀ d, FullLayers (P d))
    (a : ∀ d, Contact (σ.p true) (y d) (r + 1) (P d)) :
    ∃ n N, 0 < N ∧ Batch σ y r n N ∧ Batch σ y r n (N + 1) := by
  have p : ∀ᶠ m : ℕ in atTop, ∀ d, (P d).natDegree ≤ m :=
    eventually_all.mpr fun d => eventually_ge_atTop _
  have g := tendsto_atTop_mono width_ge tendsto_id
  obtain ⟨m,l,u⟩ := (p.and (g.eventually (eventually_all.mpr h))).exists
  have v : ∀ᶠ t : ℕ in atTop, ∀ d w, (polar m (P d) w).natAbs ≤ t :=
    eventually_all.mpr fun d => eventually_all.mpr fun w => eventually_ge_atTop _
  obtain ⟨t,j,b⟩ := ((eventually_gt_atTop 0).and v).exists
  exact ⟨width m, batchSize (width m) t 0,Nat.mul_pos j Fintype.card_pos,
    blend_batch s l u a b (b := 0) (by decide),blend_batch s l u a b (b := 1) le_rfl⟩

end Rati.Condensation.Law.BitPoly
