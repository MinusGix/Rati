/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Overlap

/-! # Rigidity of dense splits

A marked edge costs twice as much in the product measure unless it
participates in triangles. See docs/PARITY_DENSE.md for the application
to a Poisson cloud and the role of spatial resolution.
-/

noncomputable section
namespace Rati.Condensation.Dense
open Rati.Learning Rati.Condensation.Overlap Real

variable {V : Type} [Fintype V] (q : ProbDist V ℝ) (edge mark : V → V → ℝ)

/-- The first edge of this triangle has the extra property being tested. -/
def markedTriangles : ℝ :=
  q.expect fun x => q.expect fun y =>
    mark x y * q.expect (fun z => edge x z * edge y z)

theorem marked_degree {d m : ℝ} (hm : 0 ≤ m) (le : m ≤ d) (hd : d ≤ 1) :
    d + 3*m - 1 ≤ 4*m*d := by
  rcases le_total 3 (4*d) with h | h
  · linarith only [hd, mul_nonneg hm (sub_nonneg.mpr h)]
  · linarith only [sq_nonneg (2*d-1), mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h)]

/-- A weighted triangle inequality for a marked subgraph. For mark = edge
this recovers the overlap bound. Only the mark needs symmetry. -/
theorem marked_bound (sym : ∀ x y, mark x y = mark y x)
    (nonneg : ∀ x y, 0 ≤ mark x y) (sub : ∀ x y, mark x y ≤ edge x y)
    (cap : ∀ x y, edge x y ≤ 1) :
    density q edge + density q mark ≤ 1 + 2 * markedTriangles q edge mark := by
  let d := degree q edge
  let m := degree q mark
  have step (x y : V) : d x + d y - 1 ≤ q.expect (fun z => edge x z * edge y z) := by
    change q.expect (edge x) + q.expect (edge y) - 1 ≤ _
    rw [← ProbDist.expect_add, ← q.expect_const 1, ← ProbDist.expect_sub]
    apply q.expect_mono
    intro z
    linarith only [mul_nonneg (sub_nonneg.mpr (cap x z)) (sub_nonneg.mpr (cap y z))]
  let f := fun x y => mark x y * d x
  have first : (q.expect fun x => q.expect (f x)) = q.expect (fun x => m x * d x) := by
    exact q.expect_congr fun x => q.expect_mul_const (mark x) (d x)
  have second : (q.expect fun x => q.expect fun y => mark x y * d y) =
      q.expect (fun x => m x * d x) := by
    rw [← first]
    simp only [ProbDist.expect, Finset.mul_sum, f]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [sym y x]
    ring
  have t : (q.expect fun x => q.expect fun y =>
      f x y + mark x y * d y - mark x y) ≤ markedTriangles q edge mark := by
    apply q.expect_mono
    intro x
    apply q.expect_mono
    intro y
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (step x y) (nonneg x y)]
  simp only [ProbDist.expect_sub, ProbDist.expect_add] at t
  rw [first, second] at t
  change _ + _ - q.expect m ≤ _ at t
  have a : q.expect (fun x => d x + 3*m x - 1) ≤
      q.expect (fun x => 4 * (m x * d x)) := by
    apply q.expect_mono
    intro x
    have nm : 0 ≤ m x := by
      rw [← q.expect_const 0]
      exact q.expect_mono (nonneg x)
    have md : m x ≤ d x := q.expect_mono (sub x)
    have de : d x ≤ 1 := by
      rw [← q.expect_const 1]
      exact q.expect_mono (cap x)
    linarith only [marked_degree nm md de]
  rw [ProbDist.expect_sub, ProbDist.expect_add, ProbDist.expect_const,
    ProbDist.expect_const_mul, ProbDist.expect_const_mul] at a
  change q.expect d + q.expect m ≤ _
  linarith only [a, t]

/-- Each pair sum in a triangle is close to the same value. -/
theorem triangle_balance {x y z b r : ℝ} (xy : |x + y - b| ≤ r)
    (xz : |x + z - b| ≤ r) (yz : |y + z - b| ≤ r) :
    |x - b/2| ≤ 3 * r / 2 := by
  rw [abs_le] at *
  constructor <;> linarith

/-- If splitting buys a price p per unit, the information bound forces
a minimum probability of well-mixed trials. -/
theorem mixing_floor {p s i gain base mixed err : ℝ}
    (account : gain + i = base) (whole : base ≤ log 2)
    (competitive : p * s ≤ gain)
    (marked : (1 - mixed) * log 2 ≤ i + err) :
    p * s ≤ mixed * log 2 + err := by
  linarith

/-- Pointwise entropy comparison after clipping the likelihood ratio.
Use a = 2 for marked pairs and a = 1 for the rest. -/
theorem clipped_log {p a k : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hk : 0 < k) :
    p * (log a - log p) ≤ min 1 (k*p) * a - p + 1/k := by
  rcases hp.eq_or_lt with h | h
  · simp [← h, hk.le]
  have aux {v : ℝ} (hv : 0 < v) : p * (log v - log p) ≤ v - p := by
    have l := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hv h)) hp
    rw [log_div hv.ne' h.ne', mul_sub p (v / p), mul_div_cancel₀ _ h.ne', mul_one] at l
    exact l
  rcases le_total 1 (k*p) with le | le
  · rw [min_eq_left le, one_mul]
    exact (aux ha).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right le]
  have h1 := aux (show 0 < k*p*a by positivity)
  have h2 := aux (show 0 < 1/k by positivity)
  rw [log_mul (by positivity) ha.ne', log_mul hk.ne' h.ne'] at h1
  rw [log_div one_ne_zero hk.ne', log_one] at h2
  nlinarith only [h1, h2, hp]

/-- One cell has intensity 2u. If it is occupied, the square root of
its avoidance probability is x = exp(-u). -/
theorem cell_moment {u : ℝ} (hu : 0 ≤ u) :
    let x := exp (-u)
    x^2 + (1 - x^2)*x ≤ exp (-(u^2/(1+u))) := by
  intro x
  have xp : 0 < x := exp_pos _
  have low : 1 - x ≤ u := by
    unfold x
    linarith only [add_one_le_exp (-u)]
  have high : x ≤ 1/(1+u) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp u) xp.le
    unfold x at *
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h
    rw [exp_neg]
    linarith only [h]
  calc
    _ = x * (1 + x * (1-x)) := by ring
    _ ≤ x * exp (x*(1-x)) := mul_le_mul_of_nonneg_left
      (by linarith only [add_one_le_exp (x*(1-x))]) xp.le
    _ = exp (-u + x*(1-x)) := (exp_add _ _).symm
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left low xp.le
      have h2 := mul_le_mul_of_nonneg_right high hu
      rw [show -(u^2/(1+u)) = -u + 1/(1+u)*u by field_simp; ring]
      linarith only [h1, h2]

/-- Numeric separation of the sparse-split and coherent bounds at half
a nat. The two error budgets are checked by the interval verifier. -/
theorem coherent_exclusion {s gain err : ℝ} (hs : 0 < s)
    (competitive : s / 2 ≤ gain)
    (rare : gain ≤ (24 * s + err) * s) (small : err ≤ 1 / 1000)
    (cap : gain ≤ 9 / 1000) : False := by
  have h : 1 / 2 ≤ 24 * s + err := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [competitive, rare]
  linarith only [h, small, cap, competitive]

/-- If the selected candidates outside a budget have mass u, the unused
part of the budget dominates the indicated multiple of their score. -/
theorem coverage_penalty {c z r score : ℝ} (hc : 0 < c) (hz : 0 < z)
    (hr : 0 < r) (cap : c * z + (1 - c) * r ≤ 1)
    (tail : 0 ≤ 1 - c) (a : ℝ) (ha : 0 < a)
    (bound : score ≤ c * log z + (1 - c) * log (r / a)) :
    (1 - c) * log a ≤ -score := by
  rw [log_div hr.ne' ha.ne'] at bound
  linarith only [bound, cap,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz) hc.le,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) tail]

/-- The penalty at budget 3/2 grows with the missed fraction. -/
theorem penalty_mono {u v : ℝ} (hu : 0 < u) (le : u ≤ v) :
    u * log (2 + 1/(2*u)) ≤ v * log (2 + 1/(2*v)) := by
  have hv := hu.trans_le le
  let a := 2 + 1/(2*u)
  let b := 2 + 1/(2*v)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have h1 := log_le_sub_one_of_pos (div_pos ha hb)
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [log_div ha.ne' hb.ne'] at h1
  rw [log_inv] at h2
  have h3 : u * (a/b-1) ≤ (v-u)*(1-b⁻¹) := by
    rw [div_eq_mul_inv]
    calc
      _ = (v-u)*(1-2*b⁻¹) := by
        unfold a b
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hb]) (sub_nonneg.mpr le)
  change u * log a ≤ v * log b
  linarith only [mul_le_mul_of_nonneg_left h1 hu.le, h3,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr le)]

end Rati.Condensation.Dense
