/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DegreeCenter

/-!
# Dimension-free moment estimates for sums of local tests

The fourth moment of a degree-r test on a product space is
controlled by its second moment, with a constant exponential
only in r. The underlying laws can vary by coordinate.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Function

variable {n r : ℕ} {E : Type} [Fintype E] {p : Fin n → Law E} {C : ℝ}
    {f : (Fin n → E) → ℝ} {A : Finset (Fin n)} {i : Fin n}

private theorem constant_fourth (p : Fin n → Law E) (r : ℕ) (c : 0 ≤ C)
    (e : ∀ x y, f x = f y) :
    RMS (tensor p).p (fun x => f x ^ 2)
      (spreadFactor C ^ r * (tensor p).p.expect (fun x => f x ^ 2)) := by
  obtain ⟨x⟩ := (tensor p).nonempty
  have b : 1 ≤ spreadFactor C ^ r := one_le_pow₀ (spreadFactor_one c)
  rw [show f = fun _ => f x from funext fun y => e y x]
  simp only [ProbDist.expect_const]
  refine ⟨mul_nonneg (zero_le_one.trans b) (sq_nonneg _),?_⟩
  rw [ProbDist.expect_const]
  exact pow_le_pow_left₀ (sq_nonneg _) (le_mul_of_one_le_left (sq_nonneg _) b) _

theorem Degree.fourth (h : Degree r f) (c : 0 ≤ C) (l : ∀ i x, 1 ≤ C * (p i).p x) :
    RMS (tensor p).p (fun x => f x ^ 2)
      (spreadFactor C ^ r * (tensor p).p.expect (fun x => f x ^ 2)) := by
  suffices ∀ s, Uses s f → RMS (tensor p).p (fun x => f x ^ 2)
      (spreadFactor C ^ r * (tensor p).p.expect (fun x => f x ^ 2)) from
    this Finset.univ (fun x y e => congrArg f (funext fun i => e i (Finset.mem_univ _)))
  intro s u
  induction s using Finset.induction_on generalizing f r with
  | empty => exact constant_fourth p r c fun x y => u (by simp)
  | @insert j A e ih =>
    cases r with
    | zero => exact constant_fourth p 0 c h.zero
    | succ r =>
      refine fourth_step (i := j) c (l j) (ih (h.averaged p j) ?_)
        (fun a => ih (h.residual p j a) ?_)
      · simpa [e] using u.avg p j
      · simpa [e] using u.residual p j a

theorem RMS.interpolate {P : ProbDist E ℝ} {g : E → ℝ}
    (h : RMS P (fun x => g x ^ 2) (C * P.expect (fun x => g x ^ 2))) :
    P.expect (fun x => g x ^ 2) ≤ (C * P.expect (fun x => |g x|)) ^ 2 := by
  let m := P.expect fun x => g x ^ 2
  let l := P.expect fun x => |g x|
  let t := P.expect fun x => |g x| * g x ^ 2
  have a : m^2 ≤ l * t := expect_cs _ (fun x => abs_nonneg (g x))
    (fun x => mul_nonneg (abs_nonneg (g x)) (sq_nonneg (g x))) fun x => by
      rw [← mul_assoc,← _root_.sq,sq_abs,_root_.sq (g x ^ 2)]
  have b : t^2 ≤ m * (C*m)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.sq
      (expect_nonnegative _ (fun x => sq_nonneg (g x))))
    exact expect_cs _ (fun x => sq_nonneg (g x)) (fun x => sq_nonneg (g x ^ 2))
      fun x => by rw [mul_pow,sq_abs]
  have w : 0 ≤ m := expect_nonnegative _ fun _ => sq_nonneg _
  rcases w.eq_or_lt with e|e
  · exact e.symm.trans_le (sq_nonneg _)
  refine le_of_mul_le_mul_right ?_ (pow_pos e 3)
  calc
    m * m ^ 3 = (m ^ 2) ^ 2 := by ring
    _ ≤ (l*t)^2 := pow_le_pow_left₀ (sq_nonneg _) a _
    _ ≤ l^2 * (m * (C*m)^2) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ = (C*l)^2 * m^3 := by ring

theorem Degree.second (h : Degree r f) (c : 0 ≤ C) (l : ∀ i x, 1 ≤ C * (p i).p x) :
    (tensor p).p.expect (fun x => f x ^ 2) ≤
      (spreadFactor C ^ r * (tensor p).p.expect (fun x => |f x|)) ^ 2 :=
  (h.fourth c l).interpolate

/-- Only an exponentially small exceptional mass in r is needed,
even at very large n. -/
theorem Degree.exception (h : Degree r f) (c : 0 ≤ C) (l : ∀ i x, 1 ≤ C * (p i).p x)
    {bad : (Fin n → E) → ℝ} {η : ℝ} (b : ∀ x, bad x ∈ Icc (0 : ℝ) 1)
    (e : 0 ≤ η) (a : (tensor p).p.expect bad ≤ (η / spreadFactor C ^ r) ^ 2) :
    (tensor p).p.expect (fun x => bad x * |f x|) ≤
      η * (tensor p).p.expect (fun x => |f x|) := by
  let q := (tensor p).p
  let m := q.expect (fun x => |f x|)
  have u : 0 ≤ m := expect_nonnegative _ fun _ => abs_nonneg _
  have d := expect_cs q (g := fun x => f x ^ 2) (v := fun x => bad x * |f x|)
    (fun x => (b x).1) (fun _ => sq_nonneg _) (fun x => by
      rw [mul_pow,sq_abs,sq (bad x)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (b x).1 (b x).2) (sq_nonneg _))
  have k : 0 < spreadFactor C := zero_lt_one.trans_le (spreadFactor_one c)
  refine le_of_sq_le_sq (d.trans ?_) (mul_nonneg e u)
  refine (mul_le_mul a (h.second c l) (expect_nonnegative _ (fun _ => sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos k r).ne']

end Rati.Condensation.Law.Marginal
