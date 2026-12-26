/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryIdeal
import Rati.Condensation.ParityBinaryDual

/-!
# The exact cost on unmarked lines
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

variable {A B : Side}

/-- At full lines, the rebate exactly covers the cost on the opposite
quiet lines. This includes the possibility that the marks ignore the bit. -/
structure Exact (T : Channel n I J S) (K : ℝ) (A B : Side) : Prop where
  full : A.lower = n.p * A.off + (1-n.p) * A.on
  fee : ∀ i j, T.swap.tag j = 1 →
    T.chance i * (K + log (T.grid.ratio (i,j)) + T.credit B (i,j)) =
      payment A.rate (T.chance i)

variable (T) in
def quietCost := T.x.marginal.p.expect (fun i => (1 - T.tag i) * binEntropy (T.chance i))

variable (T) in
def collect (K : ℝ) (B : Side) (w : I × J) :=
  (1 - T.tag w.1) * (T.swap.tag w.2 * (K + log (T.grid.ratio w) + T.credit B w))

theorem Exact.refund (h : T.Exact K A B) :
    T.P.expect (fun w => T.tag w.1 * T.credit A w) = T.size * A.lower := by
  have a (i) : (T.grid.cond i).expect (fun j => T.credit A (i,j)) = A.lower := by
    let g (j : J) : ℝ := if T.x.bit i = T.y.bit j then 1 else 0
    have k : (T.grid.cond i).expect g = 1-n.p := agreements T.grid i
    have u (j) : T.credit A (i,j) = A.off + g j * (A.on - A.off) := by
      unfold credit g
      dsimp only
      split <;> ring
    simp only [u,ProbDist.expect_add,ProbDist.expect_mul_const,ProbDist.expect_const,k,h.full]
    ring
  rw [T.grid.mean_row]
  simp only [ProbDist.expect_const_mul,a,ProbDist.expect_mul_const]
  rfl

theorem Exact.row (h : T.Exact K A B) (i : I) :
    (T.grid.cond i).expect (fun j => T.collect K B (i,j)) =
      negMulLog (1 - T.kept.freq i) + A.rate * ((1 - T.tag i) * binEntropy (T.chance i)) := by
  let v (j : J) := K + log (T.grid.ratio (i,j)) + T.credit B (i,j)
  have fee : (T.grid.cond i).expect (fun j => T.swap.tag j * v j) =
      payment A.rate (T.chance i) := by
    by_cases a : ∃ j, T.swap.tag j = 1
    · obtain ⟨j,hj⟩ := a
      have e (l : J) : T.swap.tag l * v l = T.swap.tag l * v j := by
        rcases T.swap.tag_cases l with b|b
        · rw [b,zero_mul,zero_mul]
        have u : T.chance i * v l = T.chance i * v j := (h.fee i l b).trans (h.fee i j hj).symm
        have pos : 0 < T.chance i := by
          have z := Finset.single_le_sum (f := fun k => T.grid.cond i k * T.swap.tag k)
            (fun k _ => mul_nonneg ((T.grid.cond i).nonneg k) (T.swap.mark_mem _ _).1)
            (Finset.mem_univ j)
          rw [hj,mul_one,RareEvent.cond_eq] at z
          exact (mul_pos (T.y.marginal.pos _) (T.grid.ratio_pos _)).trans_le z
        rw [mul_left_cancel₀ pos.ne' u]
      simp only [e,ProbDist.expect_mul_const]
      exact h.fee _ _ hj
    push Not at a
    have z : T.swap.tag = fun _ => 0 := funext fun j => (T.swap.tag_cases j).resolve_right (a j)
    simp [chance,z,payment]
  change (T.grid.cond i).expect (fun j => (1 - T.tag i) * (T.swap.tag j * v j)) = _
  have e : T.kept.freq i = T.tag i + T.chance i - T.tag i * T.chance i := by
    change (T.grid.cond i).expect (fun j =>
      T.tag i + T.swap.tag j - T.tag i * T.swap.tag j) = _
    simp only [ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,
      ProbDist.expect_const,chance]
  rw [ProbDist.expect_const_mul,fee,e,payment]
  rcases T.tag_cases i with a|a <;> simp [a]

theorem Exact.quiet (h : T.Exact K A B) :
    T.P.expect (T.collect K B) = T.kept.rowEntropy + A.rate * T.quietCost := by
  rw [T.grid.mean_row]
  simp only [h.row,ProbDist.expect_add,ProbDist.expect_const_mul]
  rfl

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
