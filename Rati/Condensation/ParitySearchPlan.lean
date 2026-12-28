/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchQuote

/-!
# Search for a code with two N-sided private masks

Only the noise and the desired mask size enter this algorithm.
It returns two integer cutoffs, a choice between the gate and
priority, and an interval for both the optimum and the actual code.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

/-- Finish a search by rounding down to available marks and comparing
the two prescriptions at those actual marks. -/
def finish (b : ℕ) (p : ℚ) (N : ℕ) (z : Square) : Plan N :=
  let i := cut N (z.x-z.e)
  let j := cut N (z.y-z.e)
  quote N i j (prices b p (rate N i) (rate N j))

/-- A bounded computation on rationals and integers. -/
def plan (p : ℚ) (N : ℕ) : Plan N :=
  finish (12 + steps N) p N (run p (steps N))

/-- The cutoff probabilities also locate the exact marks, even if
the plan selects the gate. -/
structure Certified (n : Noise) {N : ℕ} (o : Plan N) : Prop where
  below : Below n o.x o.y
  first_le : first n - o.x ≤ 7 * mesh N / 6
  other_le : other n - o.y ≤ 7 * mesh N / 6
  lo : (o.lo : ℝ) ≤ optimum n
  hi : o.price n ≤ (o.hi : ℝ)

variable {n : Noise} {N b : ℕ} {p : ℚ} {z : Square} {o : Plan N}

theorem Covers.finish (cover : Covers n b z) (sample : n.p = p)
    (h : 0 < N) (small : 2 * (z.e : ℝ) ≤ mesh N / 6) :
    Certified n (finish b p N z) := by
  let i := cut N (z.x-z.e)
  let j := cut N (z.y-z.e)
  obtain ⟨u,a⟩ := cover.x.round_down h
  obtain ⟨v,d⟩ := cover.y.round_down h
  have l : Below n (rate N i) (rate N j) := ⟨u,v⟩
  have c := prices_error b sample (rate_inside l.x_mem) (rate_inside l.y_mem)
  have le : 2 * (z.e : ℝ) + mesh N ≤ 7 * mesh N / 6 := by linarith only [small]
  refine ⟨l,a.trans le,d.trans le,quote_lo h ?_,quote_hi h ?_⟩
  · refine c.best.trans ?_
    linarith only [l.loss,a,d,small,cover.fine,mesh_pos h]
  exact c.score_le.trans (add_le_add_right (by
    linarith only [cover.fine,small,mesh_pos h]) _)

theorem certified (sample : n.p = p) (h : 0 < N) :
    Certified n (plan p N) :=
  (run_covers sample (steps N)).finish sample h (fine_grid p h)

theorem Certified.minimum (c : Certified n o) : optimum n ≤ o.price n :=
  c.below.le_score _

theorem Certified.loss (c : Certified n o) (h : 0 < N) :
    o.price n - optimum n ≤ 1 / (N : ℝ) :=
  (sub_le_sub c.hi c.lo).trans (by simpa using (Rat.cast_le (K := ℝ)).mpr (o.width h))

theorem Certified.cutoffs (c : Certified n o) (h : 0 < N) : o.i < N ∧ o.j < N :=
  ⟨lt_size h c.below.x_mem,lt_size h c.below.y_mem⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Search
