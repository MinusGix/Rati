/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearch

/-!
# Six fair bits at one-fifth noise

The kernel evaluates all twenty search rounds, the rounding of both
marks, the gate comparison and the price quote. The structural proof
supplies the cost without expanding the full table of reports.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

open TwoReader

set_option maxHeartbeats 2000000 in
-- Reduce the twenty rational steps, including their finite logarithm series.
set_option maxRecDepth 6000 in
theorem six : plan (1/5) 64 = ⟨false,5,6,90⟩ := by decide +kernel

private theorem old_price (n : Noise) (hp : n.p = 1 / 5) : 0.19 < n.target := by
  have u := binary_spec (show (1/5 : ℚ) ∈ Ioo 0 1 by norm_num)
  have l := ln_spec (show (0:ℚ) < 2 by norm_num)
  have h := ((Rat.cast_lt (K := ℝ)).mpr
    (show 0.5 < (Bracket.binary (1/5)).lo by decide +kernel)).trans_le u.1
  have k := u.2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr
    (show (Bracket.binary (1/5)).hi < 0.501 by decide +kernel))
  have g := ((Rat.cast_lt (K := ℝ)).mpr
    (show 0.693 < (ln 2).lo by decide +kernel)).trans_le l.1
  norm_num at h k g
  rw [Noise.target,hp,lt_min_iff]
  constructor <;> linarith only [h,k,g]

theorem six_bounds (n : Noise) (hp : n.p = 1 / 5) :
    let s := priority (mark (N := 64) 5) (mark (N := 64) 6)
    let w := worst (dice n 64) obs (raw obs s)
    Decodes obs (raw obs s) ∧ 21/128 ≤ optimum n ∧
      optimum n < w ∧ w ≤ 23/128 ∧ w < n.target := by
  have sample : n.p = ((1/5 : ℚ) : ℝ) := by simpa using hp
  have c := certified sample (show 0 < 64 by decide)
  have k := strict_price sample (by linarith only [hp,star.hp.2]) 64
  rw [six] at c k
  have lo : ((Plan.lo (N := 64) ⟨false,5,6,90⟩) : ℝ) = 21/128 := by
    norm_num [Plan.lo,rate]
  have hi : ((Plan.hi (N := 64) ⟨false,5,6,90⟩) : ℝ) = 23/128 := by
    norm_num [Plan.hi,rate]
  refine ⟨raw_decodes _ _,lo.symm.trans_le c.lo,?_⟩
  have e : worst (dice n 64) obs (raw obs (priority (mark 5) (mark 6))) =
      (Plan.mk (N := 64) false 5 6 90).price n := c.uniform_price
  rw [e]
  exact ⟨k,c.hi.trans_eq hi,(c.hi.trans_eq hi).trans_lt (by linarith only [old_price n hp])⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Search
