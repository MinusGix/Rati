/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonStep
import Rati.Condensation.ParitySweepDecimal

/-!
# Arbitrary precision for the private-mask crossing

Start from the independently verified single-trial certificate. The
rational update then encloses all three coordinates at every precision,
without any more tests of proposed digits.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Filter Topology

/-- Start where the fixed-precision decimal sweep stabilizes. -/
def seed : Point ℚ :=
  let z := Sweep.Decimal.proposed
  ⟨z.1,z.2.1,z.2.2⟩

theorem seed_eq_sweep :
    (seed.p, seed.q, seed.r) = Sweep.Decimal.run 16 := Sweep.Decimal.run_sixteen.symm

def iterate : ℕ → Point ℚ
  | 0 => seed
  | n+1 => step (2 * digits n) (iterate n)

def target : Point ℝ := ⟨star.p,star.q,star.r⟩

theorem target_balanced : Balanced target := by
  have a := star.costs.1
  have b := star.costs.2.1
  have c := star.e
  rw [left] at a
  rw [side] at b
  rw [total] at c
  constructor
  · dsimp only [target]
    linarith only [b]
  · dsimp only [target]
    linarith only [a]
  change 2 * log 2 = 2 * entropy star.p star.q star.r + binEntropy star.p
  linarith only [c]

theorem seed_close : Close target seed.real (radius 0) := by
  have h : dist Sweep.root (Sweep.Decimal.realPoint Sweep.Decimal.proposed) ≤ radius 0 := by
    rw [dist_comm,radius_zero]
    exact Sweep.Decimal.precise.2.1.le.trans (by norm_num)
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff] at h
  exact h

theorem in_box {n : ℕ} {v : Point ℝ} (h : Close target v (radius n)) : Box v := by
  have p := Trial.peak_precise.2
  obtain ⟨q,r⟩ := Trial.peak_marks_precise
  simp only [Close,target,abs_le] at h
  obtain ⟨a,b,c⟩ := h
  have u := radius_bound n
  exact ⟨⟨by linarith only [u,p.1,a.2],by linarith only [u,p.2,a.1]⟩,
    ⟨by linarith only [u,q.1,b.2],by linarith only [u,q.2,b.1]⟩,
    ⟨by linarith only [u,r.1,c.2],by linarith only [u,r.2,c.1]⟩⟩

theorem target_box : Box target := by
  apply in_box (n := 0)
  simp [Close, radius_zero]

/-- After `n` updates the noise and both marks are simultaneously
within `2^-(19 + 40 * 2^n)` of the computed values. -/
theorem iterate_close (n : ℕ) : Close target (iterate n).real (radius n) := by
  induction n with
  | zero => exact seed_close
  | succ n ih => exact advance (in_box ih) target_box target_balanced ih

theorem noise_error (n : ℕ) : |star.p - ((iterate n).p : ℝ)| ≤ radius n :=
  (iterate_close n).1

theorem first_error (n : ℕ) : |star.q - ((iterate n).q : ℝ)| ≤ radius n :=
  (iterate_close n).2.1

theorem other_error (n : ℕ) : |star.r - ((iterate n).r : ℝ)| ≤ radius n :=
  (iterate_close n).2.2

private theorem limit {a : ℝ} {x : ℕ → ℚ} (h : ∀ n, |a - (x n : ℝ)| ≤ radius n) :
    Tendsto (fun n => (x n : ℝ)) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [radius_limit.eventually_lt_const he] with n hn
  rw [dist_comm,Real.dist_eq]
  exact (h n).trans_lt hn

theorem noise_limit : Tendsto (fun n => ((iterate n).p : ℝ)) atTop (𝓝 star.p) :=
  limit noise_error

theorem first_limit : Tendsto (fun n => ((iterate n).q : ℝ)) atTop (𝓝 star.q) :=
  limit first_error

theorem other_limit : Tendsto (fun n => ((iterate n).r : ℝ)) atTop (𝓝 star.r) :=
  limit other_error

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
