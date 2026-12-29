/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramSimulation

/-!
# A single shuffle restores all categorical samples

For an unused label choose an arbitrary law. On each used label
randomize uniformly over the words in the indicated histogram.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E Y : Type} [Fintype E] [Fintype Y] [Nonempty E] {n : ℕ}
    {P Q : ProbDist E ℝ} {K : Channel (Sample E n) Y ℝ}

open Classical in
def level (k : E → Fin (n + 1)) := Finset.univ.filter (fun w : Sample E n => counts n w = k)

open Classical in
def shuffle (k : E → Fin (n + 1)) : ProbDist (Sample E n) ℝ :=
  if h : (level k).Nonempty then uniformOn (level k) h else ProbDist.uniform

open Classical in
theorem shuffle_apply (w v : Sample E n) :
    shuffle (counts n w) v =
      if counts n v = counts n w then ((level (counts n w)).card : ℝ)⁻¹ else 0 := by
  have h : (level (counts n w)).Nonempty := ⟨w,by simp [level]⟩
  rw [shuffle,dite_eq_left h,uniformOn_apply]
  simp [level]

theorem shuffle_balance (P : ProbDist E ℝ) (w v : Sample E n) :
    P.iid n w * shuffle (counts n w) v = P.iid n v * shuffle (counts n v) w := by
  classical
  rw [shuffle_apply,shuffle_apply]
  by_cases h : counts n v = counts n w
  · rw [group,group,h]
  simp [h,Ne.symm h]

theorem shuffle_exact (P : ProbDist E ℝ) (n : ℕ) :
    (P.iid n).bind (fun w => shuffle (counts n w)) = P.iid n := by
  ext y
  rw [bind_apply]
  simp_rw [shuffle_balance P _ y]
  rw [← Finset.mul_sum,sum_eq_one,mul_one]

theorem Retains.restore (h : Retains K) :
    ∃ D : Channel Y (Sample E n) ℝ, ∀ R, Restores K D R := by
  obtain ⟨f,hf⟩ := h.read
  let D : Channel Y (Sample E n) ℝ := ⟨fun y => shuffle (f y)⟩
  have g (w : Sample E n) : (K w).bind D.kernel = shuffle (counts n w) := by
    ext v
    have e (y : Y) : K w y * D y v = K w y * shuffle (counts n w) v := by
      rcases ((K w).nonneg y).eq_or_lt with z|z
      · rw [← z,zero_mul,zero_mul]
      change _ * shuffle (f y) v = _
      rw [hf _ _ z]
    rw [bind_apply]
    simp_rw [e]
    rw [← Finset.sum_mul,sum_eq_one,one_mul]
  refine ⟨D,fun R => ?_⟩
  rw [Restores,ProbDist.bind_assoc]
  simp_rw [g,shuffle_exact]

theorem Separates.iff_retains (h : Separates P Q) (K : Channel (Sample E n) Y ℝ) :
    (∃ D, Restores K D P ∧ Restores K D Q) ↔ Retains K := by
  constructor
  · rintro ⟨D,a,b⟩
    exact h.retains a b
  intro t
  obtain ⟨D,g⟩ := t.restore
  exact ⟨D,g P,g Q⟩

theorem iff_retains (K : Channel (Sample E n) Y ℝ) :
    (∃ D, ∀ P, Restores K D P) ↔ Retains K := by
  obtain ⟨Q,_,h⟩ := tests E
  exact ⟨fun ⟨_,g⟩ => h.retains (g _) (g Q),Retains.restore⟩

end Rati.Condensation.TwoReader.Histogram
