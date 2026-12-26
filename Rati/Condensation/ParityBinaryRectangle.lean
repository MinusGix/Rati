/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryRefund

/-!
# Comparing a channel with its own silent rectangle

On each cell the two charges add up to the exact charge of their
union plus a correction on their intersection. A price that is exact
on this rectangle gives a lower bound for the original channel.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

variable {A B : Side}

variable (T) in
def crossingFee (K : ℝ) (A B : Side) (w : I × J) :=
  T.tag w.1 * T.swap.tag w.2 *
    (K + log (T.grid.ratio w) + T.credit A w + T.credit B w)

theorem cell_sum (T : Channel n I J S) (K : ℝ) (A B : Side) (w : I × J) :
    T.collect K B w + T.swap.collect K A w.swap + T.crossingFee K A B w =
    T.tag w.1 * T.credit A w + T.swap.tag w.2 * T.swap.credit B w.swap +
      (K * T.kept.d w + T.kept.d w * log (T.grid.ratio w)) := by
  have e (D : Side) : T.swap.credit D w.swap = T.credit D w := by
    simp [credit,swap,eq_comm]
  unfold collect crossingFee
  rw [show T.swap.grid = T.grid.swap from rfl,T.grid.ratio_swap,e,e]
  simp only [kept,Prod.fst_swap,Prod.snd_swap,show T.swap.swap = T by rfl]
  ring

theorem exact_balance (u : T.Exact K A B) (v : T.swap.Exact K B A) :
    Cells.contribution T.kept.retained + A.rate * T.quietCost + B.rate * T.swap.quietCost =
    information n + (K * T.kept.mass - negMulLog (1 - T.kept.mass)) +
      T.size * A.lower + T.swap.size * B.lower - T.P.expect (T.crossingFee K A B) := by
  have eq := congrArg T.P.expect (funext (T.cell_sum K A B))
  simp only [ProbDist.expect_add,ProbDist.expect_const_mul] at eq
  have a := v.quiet
  have b := v.refund
  rw [show T.swap.P = T.grid.swap.P from rfl,T.grid.mean_swap,T.kept_swap] at a
  rw [show T.swap.P = T.grid.swap.P from rfl,T.grid.mean_swap] at b
  rw [RareEvent.retained_entropy]
  change T.P.expect (fun w => (1 - T.kept.d w) * log (T.grid.ratio w)) + _ + _ - _ + _ + _ = _
  simp only [sub_mul,one_mul,ProbDist.expect_sub,T.grid.mean_info]
  rw [show T.kept.mass = T.P.expect T.kept.d from rfl]
  simp only [Prod.fst_swap] at b
  unfold P at eq ⊢
  have l := u.quiet
  have r := u.refund
  unfold P at l r
  linarith only [a,b,l,r,eq]

theorem overlap_below (pos : ∀ w, 0 ≤ K + log (T.grid.ratio w) + T.credit A w + T.credit B w) :
    T.P.expect (T.overlap (1 / 2) K A B) ≤ T.P.expect (T.crossingFee K A B) := by
  apply ProbDist.expect_mono
  intro w
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg (T.mark_mem _ _).1 (T.swap.mark_mem _ _).1)
    (T.d_mem w).2) (pos w)

def slope (T : Channel n I J S) := 1 + log (1 - T.kept.mass)

theorem slope_swap (T : Channel n I J S) : T.swap.slope = T.slope := by
  rw [slope,slope,T.kept_swap,RareEvent.mass_swap]

/-- Slack in the tangent inequality for the entropy of silence. -/
def deviation (T : Channel n I J S) :=
  T.slope * T.mass - negMulLog (1 - T.mass) -
    (T.slope * T.kept.mass - negMulLog (1 - T.kept.mass))

theorem swap_deviation (T : Channel n I J S) : T.swap.deviation = T.deviation := by
  rw [deviation,deviation,T.slope_swap,T.swap_mass,T.kept_swap,RareEvent.mass_swap]

theorem Square.deviation_pos (e : T.Square x) (rare : T.mass ≤ 0.31)
    (ne : T.mass ≠ T.kept.mass) : 0 < T.deviation := by
  have p : 0 < 1 - T.mass := by linarith only [rare]
  have a := sub_lt_mul_log_div p.le e.silent.le (fun _ => e.silent.ne')
    (by intro eq; exact ne (by linarith only [eq]))
  rw [log_div p.ne' e.silent.ne'] at a
  unfold deviation slope negMulLog
  linarith only [a]

theorem Square.deviation_nn (e : T.Square x) (rare : T.mass ≤ 0.31) : 0 ≤ T.deviation := by
  rcases eq_or_ne T.mass T.kept.mass with h|h
  · simp [deviation,h]
  exact (e.deviation_pos rare h).le

/-- Compare the actual shared record directly to the rectangle.
The signed allowances a,b let the comparison retain the actual
entropy paid on the marked lines. -/
theorem Square.compare (e : T.Square x) {a b : ℝ} {g : Bool}
    (k : K = T.slope)
    (u : T.Exact K A B) (v : T.swap.Exact K B A)
    (l : T.Pure x f) (r : T.swap.Pure x g)
    (p : Binary.Screens f n.p (1 / 2) K x A B) (q : Binary.Screens g n.p (1 / 2) K x B A)
    (base : K + log (2 * (1 - n.p)) ≤ A.base + B.base)
    (pos : ∀ w, 0 ≤ K + log (T.grid.ratio w) + T.credit A w + T.credit B w)
    (left : T.Marked (1 / 2) A a) (right : T.swap.Marked (1 / 2) B b) :
    Priority.joint n.p (2 * x) (2 * x) + A.rate * T.quietCost + B.rate * T.swap.quietCost +
      T.room + T.deviation - x * a - x * b ≤ T.joint + A.rate * T.cost + B.rate * T.swap.cost := by
  subst K
  have z1 : T.width (1 / 2) = x := e.left
  have z2 : T.swap.width (1 / 2) = x := e.right
  have d := T.dual (by norm_num : (1:ℝ)/2 ∈ Icc 0 1) l.1 r.1
    (by rw [z2]; exact p) left (by rw [z1]; exact q) right base le_rfl
  have z := exact_balance u v
  rw [z1,z2] at d
  rw [e.left,e.right] at z
  unfold deviation
  linarith only [e.joint,d,z,overlap_below pos]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
