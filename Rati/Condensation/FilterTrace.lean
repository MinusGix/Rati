/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.EvenEstimate
import Rati.Condensation.FilterBounds

/-!
# A correction whose conjugate sum only uses the squared bias
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
namespace SignedFilter
variable {n r b d j : ℕ} {p a c : ℝ} {σ : Law Bool}

theorem factor_pair (d : ℕ) (x y : Bool) :
    SignedEvaluations p d 1 2 (factor (if x then -(p ^ d) else p ^ d) y)
      (factor (if x then -((-p) ^ d) else (-p) ^ d) y) := by
  have f : SignedEvaluations p d 1 1 (1 / 2) (1 / 2) :=
    .const (by simpa using OnGrid.unit 1) (by norm_num)
  have e (u : ℝ) (g : OnGrid 1 u) (h : |u| ≤ 1) :=
    f.add (SignedEvaluations.term (p := p) g (le_refl d) h)
  cases y with
  | false => simpa [factor] using f.mono le_rfl le_rfl (show (1:ℝ) ≤ 2 by norm_num)
  | true =>
    cases x
    · simpa [factor,one_add_one_eq_two] using e 1 .one (by norm_num)
    simpa [factor,one_add_one_eq_two] using e (-1) OnGrid.one.neg (by norm_num)

theorem low_pair (o : Odd d) (r : ℕ) (w : Fin n → Bool) :
    SignedEvaluations p (n*d) n (2 ^ (2 * n)) (low (p ^ d) r w) (low (-(p ^ d)) r w) := by
  have h (s : Finset (Fin n)) :
      SignedEvaluations p (n*d) n (2^n) (term (p ^ d) s w) (term (-(p ^ d)) s w) := by
    have u := SignedEvaluations.prod (s := univ) (fun i _ =>
      factor_pair (p := p) d (decide (i ∈ s)) (w i))
    simpa only [card_univ,Fintype.card_fin,mul_one, decide_eq_true_eq,o.neg_pow,term] using u
  refine (SignedEvaluations.sum (s := small n r) (fun s _ => h s)).mono le_rfl le_rfl ?_
  rw [two_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (card_bound n r) (by positivity)

/-- A dyadic baseline plus the sum of conjugate correction terms. -/
def correct (p c a : ℝ) (j r : ℕ) (w : Fin n → Bool) :=
  a + ((p^j - a) * low c r w + ((-p)^j - a) * low (-c) r w)

theorem correct_mean (h : c * σ.p true = 1 / 2) (l : 2 * r < n) (j : ℕ) (a : ℝ) :
    OrthogonalBelow σ (r+1)
      (fun w : Fin n → Bool => correct (σ.p true) c a j r w - σ.p true ^ j) := by
  have x := (positive h r n).scale (σ.p true ^ j - a)
  have y := (negative h l).scale (-((-σ.p true)^j - a))
  convert x.sub y using 1
  funext w
  unfold correct
  ring

theorem corrected_pair (o : Odd d) (g : OnGrid b a) (u : a ∈ Icc (0 : ℝ) 1)
    (j r : ℕ) (w : Fin n → Bool) :
    SignedEvaluations p (j+n*d) (b+n) (2 * 2 ^ (2 * n))
      ((p^j - a) * low (p ^ d) r w) (((-p)^j - a) * low (-(p ^ d)) r w) := by
  have t : SignedEvaluations p j b 1 (p ^ j) ((-p)^j) := by
    simpa using SignedEvaluations.term (p := p) (OnGrid.one (b := b))
      (le_refl j) (show |(1:ℝ)| ≤ 1 by norm_num)
  have e := t.add (SignedEvaluations.const g.neg
    (show |-a| ≤ 1 by rw [abs_neg,abs_of_nonneg u.1]; exact u.2))
  simpa only [sub_eq_add_neg,one_add_one_eq_two] using e.mul (low_pair o r w)

end SignedFilter

end Rati.Condensation.Law.Marginal
