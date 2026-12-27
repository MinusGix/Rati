/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DivergenceCap
import Rati.Condensation.PeakCharge

/-!
# A uniform small-interval bound for product information density

The center can depend arbitrarily on the message. Apply the
one-sided estimate to both signs of the centered score.
-/

noncomputable section
namespace Rati.Condensation.Law.Relative
open Real Set Rati.Learning

open Marginal

variable {E : Type} [Fintype E] {P μ : Law E} {n : ℕ}
    {I A D a d V : ℝ}

def twoPeaks (A D a d V : ℝ) := peakFactor A D a V + peakFactor D A d V

theorem twoPeaks_pos (h : 0 < A) (u : 0 < D) (v : 0 < a) (w : 0 < d) (V : ℝ) :
    0 < twoPeaks A D a d V :=
  add_pos (peakFactor_pos h v _ _) (peakFactor_pos u w _ _)

theorem window_product (t : 0 < n)
    (b : Peak P (fun x => log (P.p x / μ.p x) - I) A D a V)
    (c : Peak P (fun x => -(log (P.p x / μ.p x) - I)) D A d V)
    (h : 0 < A) (u : 0 < D) (v : 0 < a) (w : 0 < d) (α : ℝ) :
    √n * windowMass (P.iid n) (μ.iid n) α ≤ twoPeaks A D a d V := by
  let p := fun _ : Fin n => P
  let f := centeredLog p μ I
  let j := log α + n * I
  have l := peak_small_shift (p := p) (f := f) j (fun _ => b) h v t
  have r := peak_small_shift (p := p) (f := fun i y => -f i y) (-j) (fun _ => c) u w t
  have k := add_le_add l r
  rw [← mul_add,← ProbDist.expect_add] at k
  refine le_trans (mul_le_mul_of_nonneg_left ((P.iid n).p.expect_mono fun x => ?_)
    (sqrt_nonneg _)) k
  change taper _ ≤ _
  refine (taper_le _).trans_eq ?_
  have e : linearScore f x + j = log α + log ((P.iid n).p x) - log ((μ.iid n).p x) := by
    unfold f j p
    rw [centered_log_eq,tensor_const,log_div ((P.iid n).pos x).ne' ((μ.iid n).pos x).ne']
    ring
  rw [← e,neg_add,show linearScore (fun i y => -f i y) x = -linearScore f x from
    Finset.sum_neg_distrib _]

theorem window_permute (P μ : Law E) (α : ℝ) (σ : E ≃ E)
    (g : ∀ x, μ.p (σ x) = μ.p x) {Q : Law E} (j : ∀ x, Q.p x = P.p (σ x)) :
    windowMass Q μ α = windowMass P μ α := by
  unfold windowMass ProbDist.expect
  exact Fintype.sum_equiv σ _ _ (fun x => by simp only [g,j])

end Rati.Condensation.Law.Relative
