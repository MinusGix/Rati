/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityConfidence

/-!
# A confidence radius for noise without a lower bound on the signal

Apply concentration separately to the product and both individual
signs, then maximize. The radius can be chosen before knowing which
side of a transition the true noise lies on.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
variable [Fintype X]
variable (N : ℕ) [NeZero N]

omit [Fintype X] in
private theorem cov_tail (μ : Law E) (a : E → Bool × Bool) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (μ.iid N).chance (fun w => 3*u ≤ |cov (empirical w) a - cov μ.p a|) ≤
      6 * exp (-N * u^2 / 4) := by
  have joint (w) : |jointSign a w| ≤ 1 := by simp [jointSign,abs_mul,unit]
  have p := add_le_add (μ.mean_tail N joint hu)
    (add_le_add (μ.mean_tail N (fun w => (unit a false w).le) hu)
      (μ.mean_tail N (fun w => (unit a true w).le) hu))
  rw [show 6 * exp (-N * u^2 / 4) =
    2 * exp (-N * u^2 / 4) + (2 * exp (-N * u^2 / 4) + 2 * exp (-N * u^2 / 4)) by ring]
  refine le_trans ?_ p
  refine le_trans ?_ (le_trans ((μ.iid N).chance_or _ _)
    (add_le_add le_rfl ((μ.iid N).chance_or _ _)))
  apply chance_mono
  intro w bad
  by_contra! low
  have r := mean_unit (empirical w) (f := test a true) fun v => (unit a true v).le
  have l := mean_unit μ.p (f := test a false) fun v => (unit a false v).le
  have v := mul_le_of_le_one_right
    (abs_nonneg ((empirical w).expect (test a false) - μ.p.expect (test a false))) r
  have t := mul_le_of_le_one_left
    (abs_nonneg ((empirical w).expect (test a true) - μ.p.expect (test a true))) l
  rw [← abs_mul] at v t
  have ll := abs_lt.mp (lt_of_le_of_lt v low.2.1)
  have rr := abs_lt.mp (lt_of_le_of_lt t low.2.2)
  have jj := abs_lt.mp low.1
  unfold cov at bad
  rcases le_abs.mp bad with b|b <;>
    linarith only [b,jj.1,jj.2,ll.1,ll.2,rr.1,rr.2]

def noiseFailure (X : Type) [Fintype X] (N : ℕ) (ε : ℝ) :=
  6 * 4 ^ Fintype.card X * exp (-N * ε^2 / 9)

theorem noise_tail (e : Experiment n μ x b) {ε : ℝ} (he : ε ∈ Icc (0 : ℝ) 1) :
    (μ.iid N).chance (fun w => ∃ c, Best (table x w) c ∧
      ε ≤ |level (table x w) c - n.p|) ≤ noiseFailure X N ε := by
  classical
  let u := 2 * ε / 3
  let bad (c : Rule X) (w : Fin N → E) :=
    3*u ≤ |cov (empirical w) (applyRule c x) - cov μ.p (applyRule c x)|
  have low (w : Fin N → E) (h : ∃ c, Best (table x w) c ∧ ε ≤ |level (table x w) c - n.p|) :
      ∃ c, bad c w := by
    obtain ⟨c,top,a⟩ := h
    by_contra! no
    have r := abs_lt.mp (not_le.mp (no c))
    have l := abs_lt.mp (not_le.mp (no (labels x b)))
    rw [population,measured] at r
    rw [labels_spec e,true_score e] at l
    rw [level] at a
    have g := best_dominates N e top
    unfold u at r l
    unfold table at g a
    rcases le_abs.mp a with t|t <;> linarith only [t,g,l.1,r.2,upper e c]
  refine le_trans ((μ.iid N).chance_mono low) ((μ.iid N).chance_union bad |>.trans ?_)
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun c _ =>
    cov_tail N μ (applyRule c x) (show u ∈ Icc (0 : ℝ) 1 by
      unfold u; constructor <;> linarith only [he.1,he.2])) ?_
  rw [Finset.sum_const,Finset.card_univ,rule_card,nsmul_eq_mul,noiseFailure,
    show -(N : ℝ) * u^2 / 4 = -N * ε^2 / 9 by unfold u; ring]
  push_cast
  exact le_of_eq (by ring)

/-- An overestimate of the noise can be ruled out without a union
over the assignments, whatever the size of the report alphabet. -/
theorem overestimate (e : Experiment n μ x b) {ε : ℝ} (he : ε ∈ Icc (0 : ℝ) 1) :
    (μ.iid N).chance (fun w => ∃ c, Best (table x w) c ∧
      ε ≤ level (table x w) c - n.p) ≤ 4 * exp (-N * ε^2 / 4) := by
  refine le_trans ?_ (oracle_tail N e he)
  apply chance_mono
  rintro w ⟨c,h,bad⟩
  rw [level] at bad
  exact le_abs.mpr (Or.inr (by linarith only [bad,best_dominates N e h]))

end Rati.Condensation.NoisyParity.Refined.Fit
