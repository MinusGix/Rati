/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FourthMoment

/-!
# Centering lowers the degree along a fixed coordinate
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Function

variable {n r : ℕ} {E : Type} [Fintype E] {p : Fin n → Law E} {C : ℝ}
    {f : (Fin n → E) → ℝ} {A : Finset (Fin n)} {i : Fin n}

def residual (p : Fin n → Law E) (i : Fin n) (f : (Fin n → E) → ℝ) (a : E) (x : Fin n → E) :=
  f (update x i a) - avg p i f x

theorem Degree.residual (h : Degree (r + 1) f) (p : Fin n → Law E) (i : Fin n) (a : E) :
    Degree r (Marginal.residual p i f a) := by
  have e : Marginal.residual p i f a =
      fun x => ∑ v, (p i).p v * (f (update x i a) - f (update x i v)) := by
    funext x
    change _ = (p i).p.expect (fun v => f (update x i a) - f (update x i v))
    rw [ProbDist.expect_sub,ProbDist.expect_const]
    rfl
  rw [e]
  exact Degree.sum Finset.univ fun v _ => (h.replace i a v).scale _

theorem Uses.residual (h : Uses A f) (p : Fin n → Law E) (i : Fin n) (a : E) :
    Uses (A.erase i) (Marginal.residual p i f a) :=
  fun _ _ e => congrArg₂ (· - ·) (h.fix i a e) (h.avg p i e)

theorem second_split (p : Fin n → Law E) (i : Fin n) (f : (Fin n → E) → ℝ) :
    (tensor p).p.expect (fun x => f x ^ 2) =
      (tensor p).p.expect (fun x => avg p i f x ^ 2) +
      (p i).p.expect (fun a => (tensor p).p.expect (fun x => residual p i f a x ^ 2)) := by
  rw [← avg_expect p i (fun x => f x ^ 2),
    ← swap_means _ _ (fun x a => residual p i f a x ^ 2),← ProbDist.expect_add]
  exact (tensor p).p.expect_congr fun x => split_square (p i).p (fun a => f (update x i a))

/-- An upper bound on the squared norm of the average and a bound for
each centered slice combine to give one for the original polynomial. -/
theorem fourth_step (c : 0 ≤ C) (l : ∀ x, 1 ≤ C * (p i).p x)
    (h : RMS (tensor p).p (fun x => avg p i f x ^ 2)
      (spreadFactor C ^ (r + 1) * (tensor p).p.expect (fun x => avg p i f x ^ 2)))
    (g : ∀ a, RMS (tensor p).p (fun x => residual p i f a x ^ 2)
      (spreadFactor C ^ r * (tensor p).p.expect (fun x => residual p i f a x ^ 2))) :
    RMS (tensor p).p (fun x => f x ^ 2)
      (spreadFactor C ^ (r + 1) * (tensor p).p.expect (fun x => f x ^ 2)) := by
  have t := h.add ((RMS.average (p i).p g).scale (zero_le_one.trans (spreadFactor_one c)))
  rw [ProbDist.expect_const_mul,← mul_assoc,← pow_succ',← mul_add,← second_split p i f] at t
  refine ⟨t.nonneg,le_trans ?_ t.sq⟩
  rw [← avg_expect p i (fun x => (f x ^ 2) ^ 2)]
  exact (tensor p).p.expect_mono fun x => fourth (p i).p c l (fun a => f (update x i a))

end Rati.Condensation.Law.Marginal
