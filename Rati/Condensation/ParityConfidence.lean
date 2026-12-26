/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFast

/-!
# Joint confidence bounds for the bits and the disagreement rate

Compare to the score of the latent labels first. Its fluctuation
costs one ordinary mean estimate, independent of the alphabet size
up to constant factors. The remaining term comes from selection.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
variable [Fintype X]
variable (N : ℕ) [NeZero N]

omit [Fintype X] in
theorem oracle_tail (e : Experiment n μ x b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (μ.iid N).chance (fun w => 2 * u ≤ |cov (empirical w) b - (1 - 2 * n.p)|) ≤
      4 * exp (-N * u^2 / 4) := by
  have joint (w) : |jointSign b w| ≤ 1 := by simp [jointSign,abs_mul,unit]
  have p := add_le_add (μ.mean_tail N joint hu)
    (μ.mean_tail N (fun w => (unit b false w).le) hu)
  rw [show 4 * exp (-N * u^2 / 4) =
    2 * exp (-N * u^2 / 4) + 2 * exp (-N * u^2 / 4) by ring]
  refine le_trans ?_ (le_trans ((μ.iid N).chance_or _ _) p)
  apply chance_mono
  intro w bad
  rw [← true_score e,cov,cov,balanced e false,zero_mul,sub_zero] at bad
  rw [balanced e false,sub_zero]
  by_contra! low
  have r := mean_unit (empirical w) (f := test b true) fun v => (unit b true v).le
  have s := mul_le_of_le_one_right (abs_nonneg ((empirical w).expect (test b false))) r
  rw [← abs_mul] at s
  rw [sub_right_comm] at bad
  linarith only [bad,low.1,low.2,s,abs_sub
    ((empirical w).expect (jointSign b) - μ.p.expect (jointSign b))
    ((empirical w).expect (test b false) * (empirical w).expect (test b true))]

def Accurate (n : Noise) (μ : Law E) (x : Bool → E → X) (b : E → Bool × Bool)
    (w : Fin N → E) (c : Rule X) (t u : ℝ) :=
  (∃ k, errors μ b (orientBy k ∘ applyRule c x) < t) ∧
    |level (table x w) c - n.p| < u + (1 - 2 * n.p) * t / 8

/-- One event controls the error of both outputs, for every tie break. -/
theorem confidence (e : Experiment n μ x b) {t u : ℝ} (ht : t ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (μ.iid N).chance (fun w => ∃ c, Best (table x w) c ∧ ¬ Accurate N n μ x b w c t u) ≤
      failure X n N t + 4 * exp (-N * u^2 / 4) := by
  refine le_trans ?_ (le_trans ((μ.iid N).chance_or _ _)
    (add_le_add (uniform_tail N e ht) (oracle_tail N e hu)))
  apply chance_mono
  rintro w ⟨c,h,bad⟩
  by_contra! no
  obtain ⟨k,left⟩ := no.1 c
  have right := abs_lt.mp no.2
  have high := best_dominates N e h
  have pos : 0 < 1 - 2 * n.p := by linarith only [n.small]
  have nonneg := mul_nonneg pos.le (errors_pos μ b (orientBy k ∘ applyRule c x))
  apply bad
  constructor
  · refine ⟨k,lt_of_mul_lt_mul_left ?_ pos.le⟩
    linarith only [left,high]
  rw [level,abs_lt]
  constructor <;> linarith only [right.1,right.2,high,nonneg,left]

end Rati.Condensation.NoisyParity.Refined.Fit
