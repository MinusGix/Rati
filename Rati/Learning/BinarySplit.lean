/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryFollowup

/-!
# Sharing a panel between two successive questions

Take an initial part of an arbitrary array of links. Splitting by
total strength loses at most one unit at the cut, since no single
link contributes more. Each person belongs to exactly one group.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

/-- K consists of A followed by B in the given order. -/
inductive Split {Y : Type*} [Fintype Y] :
    ∀ {n m l : ℕ}, (Fin n → Channel Bool Y ℝ) → (Fin m → Channel Bool Y ℝ) →
      (Fin l → Channel Bool Y ℝ) → Prop
  | start {n : ℕ} (K : Fin n → Channel Bool Y ℝ) : Split K Fin.elim0 K
  | next {n m l : ℕ} {K : Fin n → Channel Bool Y ℝ} {A : Fin m → Channel Bool Y ℝ}
      {B : Fin l → Channel Bool Y ℝ} (c : Channel Bool Y ℝ) (h : Split K A B) :
      Split (Fin.cons c K) (Fin.cons c A) B

variable {Y U : Type*} [Fintype Y] {n m l : ℕ}
    {K : Fin n → Channel Bool Y ℝ} {A : Fin m → Channel Bool Y ℝ}
    {B : Fin l → Channel Bool Y ℝ}

theorem total_cons (c : Channel Bool Y ℝ) (K : Fin n → Channel Bool Y ℝ) :
    total (Fin.cons c K) = strength c + total K := by
  unfold total
  rw [Fin.sum_univ_succ]
  simp

theorem Split.count (h : Split K A B) : m + l = n := by
  induction h with
  | start => simp
  | next _ _ ih => omega

theorem Split.strength_eq (h : Split K A B) : total A + total B = total K := by
  induction h with
  | start => simp [total]
  | next c _ ih => rw [total_cons, total_cons, add_assoc, ih]

theorem split_at (K : Fin n → Channel Bool Y ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hs : r ≤ total K) :
    ∃ (m l : ℕ) (A : Fin m → Channel Bool Y ℝ) (B : Fin l → Channel Bool Y ℝ),
      Split K A B ∧ r - 1 ≤ total A ∧ total A ≤ r := by
  induction n generalizing r with
  | zero =>
    refine ⟨_, _, _, _, Split.start K, ?_, ?_⟩
    · simp [total] at hs ⊢
      linarith
    simpa [total] using hr
  | succ n ih =>
    let L (j : Fin n) := K j.succ
    have he : Fin.cons (K 0) L = K := Fin.cons_self_tail _
    by_cases h : r < strength (K 0)
    · refine ⟨_, _, _, _, Split.start K, ?_, ?_⟩
      · simp [total]
        linarith [(strength_mem (K 0)).2]
      simpa [total] using hr
    have e := total_cons (K 0) L
    rw [he] at e
    obtain ⟨m, l, A, B, hs, hlo, hhi⟩ := ih L (r := r - strength (K 0))
      (by linarith) (by linarith)
    refine ⟨_, _, _, _, he ▸ Split.next (K 0) hs, ?_, ?_⟩ <;> rw [total_cons] <;> linarith

theorem split_half (K : Fin n → Channel Bool Y ℝ) :
    ∃ (m l : ℕ) (A : Fin m → Channel Bool Y ℝ) (B : Fin l → Channel Bool Y ℝ),
      Split K A B ∧ total K / 2 - 1 ≤ total A ∧ total K / 2 ≤ total B := by
  have ht := total_nonneg K
  obtain ⟨_, _, _, _, h, hlo, hhi⟩ := split_at K (r := total K / 2) (by linarith) (by linarith)
  exact ⟨_, _, _, _, h, hlo, by linarith [h.strength_eq]⟩

end Rati.Learning.BinaryLink
