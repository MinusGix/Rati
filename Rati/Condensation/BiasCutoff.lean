/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BiasPowers
import Rati.Condensation.DenseCutoff

/-!
# Every attainable positive cutoff is dense

The first inspection needs separate care when the requested
bias is transcendental. Powers and complements stay
transcendental, so the second inspection always fails.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ} {x : ℝ}

theorem transcendental_cutoff (a : x ∈ finiteBits σ r) (t : Transcendental ℚ x)
    {V : Set ℝ} (o : IsOpen V) (n : (V ∩ Ioo (0 : ℝ) 1).Nonempty) :
    (V ∩ cutoffBits σ (r+1)).Nonempty := by
  let S := {y | y ∈ finiteBits σ r ∧ Transcendental ℚ y}
  have c (y) (h : y ∈ S) : 1-y ∈ S := by
    refine ⟨finiteBits_compl h.1,fun e => h.2 ?_⟩
    simpa only [sub_sub_cancel] using (isAlgebraic_one.sub e)
  have p (y) (h : y ∈ S) (k : ℕ) (l : 0 < k) : y^k ∈ S :=
    ⟨finiteBits_pow h.1 l,h.2.pow l⟩
  obtain ⟨z,u,v,b⟩ := dense_of_powers (S := S) ⟨a,t⟩ a.1 c p o n
  exact ⟨z,u,cutoffBits_iff.mpr ⟨v,fun h => b
    ((finiteBits_signed h).algebraic (Nat.succ_pos r))⟩⟩

theorem cutoff_dense (m : Mixed σ) (a : (cutoffBits σ (r + 1)).Nonempty)
    {V : Set ℝ} (o : IsOpen V) (n : (V ∩ Ioo (0 : ℝ) 1).Nonempty) :
    (V ∩ cutoffBits σ (r+1)).Nonempty := by
  obtain ⟨x,v⟩ := a
  by_cases b : IsAlgebraic ℚ x
  · obtain ⟨g,s,t⟩ := (cutoffBits_signed_iff m (.inr b)).mp v
    obtain ⟨y,w,_,u⟩ := cutoff_interpolation m ⟨x,g⟩ ⟨x,algebraicField_mem s.mem b⟩ s t
      (fun _ => V ∩ Ioo (0 : ℝ) 1) (fun _ => o.inter isOpen_Ioo) (fun _ => n)
      (fun _ => inter_subset_right)
    exact ⟨_,(u ⟨_,original_visible σ _⟩).1,w⟩
  exact transcendental_cutoff (cutoffBits_iff.mp v).1 b o n

end Rati.Condensation.TwoReader.Experiment
