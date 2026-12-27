/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRigidityWindow
import Rati.Condensation.ParityWordFlip
import Rati.Condensation.DivergenceTree

/-!
# A sequential comparison without assumptions on the public message

At each node, turn the next pair toward the closer of the two
extremal posteriors. The sum of the divergence costs is paid by
the same support defect as for an exact local observation.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Rigidity
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order

open Relative

variable (p : Noise) {F S Y : Type} [Fintype F] {n : ℕ} {C : ℝ}
    {ν : Law F} {z : F → Fin n → State} {s : F → S} {y : Bool → F → Y}

def orient (b : Bool) : State ≃ State where
  toFun := turn b
  invFun := turn b
  left_inv := by rintro ⟨x,y⟩; cases b <;> cases x <;> cases y <;> rfl
  right_inv := by rintro ⟨x,y⟩; cases b <;> cases x <;> cases y <;> rfl

theorem invariant (b : Bool) (x : State) : (square p).p (orient b x) = (square p).p x := by
  obtain ⟨u,v⟩ := x
  cases b <;> cases u <;> cases v <;> rfl

theorem fixed (b : Bool) :
    (permuted (raised p false) (orient b)).p.prob = (raised p b).p.prob := by
  funext x
  obtain ⟨u,v⟩ := x
  cases b <;> cases u <;> cases v <;> rfl

def strategy (ν : Law F) (z : F → Fin n → State) (s : F → S) (i : Fin n)
    (a : prefixData State S i) :=
  orient (closest p (ν.posterior (fresh z i) (reveal z s (Finset.Iio i)) a))

theorem tree_bound (m : LossBound p C) (u : 0 < C)
    (ν : Law F) (z : F → Fin n → State) (s : F → S) :
    ν.p.expect (fun v => divergence (ν.posterior z s (s v))
      (reference (strategy p ν z s) (raised p false) (s v)).p.prob) ≤
      C * whole p ν z s Finset.univ := by
  rw [chain,← sub_zero (whole p ν z s Finset.univ),← whole_empty (s := s) (z := z) (ν := ν) p,
    ← telescope (whole p ν z s),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let a := reveal z s (Finset.Iio i)
  have t := ν.p.expect_mono fun v => m.closest_le p (ν.posterior_simplex (fresh z i) a v)
  rw [ProbDist.expect_const_mul,single_eq] at t
  simp only [strategy,fixed]
  have e : i ∉ Finset.Iio i := by simp
  exact t.trans (mul_le_mul_of_nonneg_left (single_le_increment p e) u.le)

theorem tree_cost (h : ν.Push ((square p).iid n) z) (l : 0 < n) (s : F → S)
    (m : LossBound p C) (u : 0 < C) :
    log n / 2 - log (windowFactor p) ≤
      ν.given s z + 2 * (C * whole p ν z s Finset.univ) + 2 := by
  let τ := strategy p ν z s
  have v := windowFactor_pos p
  have d : (0:ℝ) < n := Nat.cast_pos.mpr l
  have a := concentration_cost h s (reference τ (raised p false))
    (div_pos (sqrt_pos_of_pos d) v) (fun w => by
      rw [window_tree τ (raised p false) (square p) _ _ (fun i a x =>
        invariant p (closest p (ν.posterior (fresh z i) (reveal z s (Finset.Iio i)) a)) x)]
      exact window_le p l _)
  rw [log_div (sqrt_pos_of_pos d).ne' v.ne',log_sqrt d.le] at a
  linarith only [a,tree_bound p m u ν z s]

end Rati.Condensation.NoisyParity.Words.Rigidity
