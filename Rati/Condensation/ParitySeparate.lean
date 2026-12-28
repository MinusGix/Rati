/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAbstention

/-!
# When the mask test gives a definite answer

Use the wider of the two confidence radii. Beyond twice that
radius from the threshold bracket, a correct definite answer
has the same error guarantee as a safe one.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {d k N : ℕ} [NeZero N]

private theorem clears {B : ℕ} {v : ℚ} (ok : B ≤ N) (pos : 0 < (v : ℝ))
    (h : radius N B ≤ (v : ℝ)) : clear N B v := by
  rw [clear,decide_eq_true_eq]
  refine ⟨ok,Rat.cast_pos.mp pos,?_⟩
  have le := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radius_unit ok).1 h 2) (Nat.cast_nonneg (α := ℝ) N)
  rw [radius_sq] at le
  exact_mod_cast le

def wide (d N k : ℕ) := radius N (9 * (2 * d + k + 3))

def Separated (n : Noise) (d N k : ℕ) :=
  n.p + 2 * wide d N k ≤ (low : ℝ) ∨ (high : ℝ) + 2 * wide d N k ≤ n.p

/-- Any tolerance at least as large as the wider radius works.
This lets us keep the accuracy target fixed as the sample grows. -/
theorem Window.definite (W : Window) {n : Noise} {v : ℚ} {ε : ℝ}
    (enough : 9 * (2 * d + k + 3) ≤ N)
    (hw : wide d N k ≤ ε)
    (far : n.p + 2 * ε ≤ (W.lo : ℝ) ∨ (W.hi : ℝ) + 2 * ε ≤ n.p)
    (accurate : |(v : ℝ) - n.p| < ε) :
    (W.screen d N k v).valid n ∧ W.screen d N k v ≠ .undecided := by
  have small : 4 * (k+2) ≤ 9 * (2 * d + k + 3) := by omega
  have r : radius N (4 * (k+2)) ≤ wide d N k :=
    sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr small) (Nat.cast_nonneg _))
  have w : 0 ≤ wide d N k := (radius_unit enough).1
  obtain ⟨l,u⟩ := abs_lt.mp accurate
  rcases far with a|a
  · have top : ¬ clear N (4 * (k+2)) (v-W.hi) := by
      intro h
      have hi := (clear_bound h).2
      rw [Rat.cast_sub] at hi
      linarith only [hw,a,w,u,hi,W.valid.1,W.valid.2,(radius_unit (small.trans enough)).1]
    have c : clear N (9 * (2 * d + k + 3)) (W.lo-v) := by
      apply clears enough
      · rw [Rat.cast_sub]; linarith only [hw,a,w,u]
      rw [Rat.cast_sub]
      change wide d N k ≤ _
      linarith only [hw,a,u]
    rw [Window.screen,ite_eq_right top,ite_eq_left c]
    exact ⟨fun help => by linarith only [(helps_iff n).mp help,W.valid.1,a,w,hw],by decide⟩
  have c : clear N (4 * (k+2)) (v-W.hi) := by
    apply clears (small.trans enough) <;> rw [Rat.cast_sub] <;> linarith only [hw,w,r,a,l]
  rw [Window.screen,ite_eq_left c]
  exact ⟨(helps_iff n).mpr (by linarith only [a,W.valid.2,l,u]),by decide⟩

theorem definite {n : Noise} {v : ℚ} (enough : 9 * (2 * d + k + 3) ≤ N)
    (far : Separated n d N k) (accurate : |(v : ℝ) - n.p| < wide d N k) :
    (screen d N k v).valid n ∧ screen d N k v ≠ .undecided :=
  fixed.definite enough le_rfl far accurate

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
variable [Fintype X] [DecidableEq X]

theorem decisive (e : Experiment n μ x b)
    (enough : 9 * (2 * Fintype.card X + k + 3) ≤ N)
    (far : Separated n (Fintype.card X) N k) :
    (μ.iid N).chance (fun w =>
      ¬ (assess k (reports x ∘ w)).valid n ∨ assess k (reports x ∘ w) = .undecided) ≤
      1 / 2^k := by
  refine le_trans ?_ ((noise_tail N e (radius_unit enough)).trans (stop_price _ _ _))
  apply chance_mono
  intro w h
  obtain ⟨f,good⟩ := (ones N).winner_exists (inputs (reports x ∘ w))
  obtain ⟨top,eq⟩ := sample_fit x w good
  refine ⟨_,top,?_⟩
  rw [eq]
  by_contra! near
  have r := definite enough far near
  exact h.elim (fun no => no r.1) (fun yes => r.2 yes)

end Rati.Condensation.NoisyParity.Refined.Fit
