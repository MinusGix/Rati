/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySampleCost
import Rati.Condensation.ParityRareIndex
import Rati.Condensation.ParityDisclosure

/-!
# A rare report forces the confidence term

With just four possible row names, the sample cost for high confidence
also contains the logarithm of inverse failure probability divided by
the target error and the squared signal strength.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit.Indexed
open Real Set TwoReader Masks Words Law Rati.Learning Rati.Learning.Coordinate

variable {I : Type} [Fintype I] (n : Noise) (α : Law I) (o : I)
  [DecidableEq I] (N : ℕ) (M : Channel (Fin N → Datum I) (Labeling I) ℝ)

open Classical in
def tail (t : ℝ) (θ : I → Bool) (c : Labeling I) : ℝ :=
  if t ≤ error n α o θ c then 1 else 0

omit [DecidableEq I] in
private theorem paid (i : I) (θ : I → Bool) (c : Labeling I) :
    (if decode o false c i = θ i then (0 : ℝ) else 1) ≤
      tail n α o (α.p i / 2) θ c := by
  have nn (l : Bool) (j : I) (_ : j ∈ Finset.univ) :
      0 ≤ α.p j * if decode o l c j = θ j then (0 : ℝ) else 1 :=
    mul_nonneg (α.pos j).le (by split <;> norm_num)
  have r := reduce n α o θ c
  unfold loss at r
  unfold tail
  split
  · split <;> norm_num
  rename_i wrong
  have h := Finset.single_le_sum (nn false) (Finset.mem_univ i)
  rw [ite_eq_right wrong,mul_one] at h
  rw [ite_eq_left (by linarith only [r,h,Finset.sum_nonneg (nn true)])]

theorem heavy_tail (i : I) (small : α.p i ≤ 1 / 2) :
    exp (-2 * N * α.p i * (1 - 2 * n.p)^2) / 4 ≤
      average α.p (channel n) N M (tail n α o (α.p i / 2)) := by
  have h := single α.p (channel n) N M (decode o false) i
  rw [factor_eq] at h
  exact (residual_lower n α N i small).trans (h.trans
    (average_mono α.p (channel n) N M (paid n α o i)))

/-- The two-index family can be chosen once against all estimators. -/
theorem high_confidence {t : ℝ} (lo : 0 < t) (hi : t ≤ 1 / 4) :
    ∃ β : Law Bool, ∀ C : Channel (Fin N → Datum Bool) (Labeling Bool) ℝ,
      exp (-4 * N * (1 - 2 * n.p)^2 * t) / 4 ≤
        average β.p (channel n) N C (tail n β false t) := by
  let β := coin (2*t) (by linarith only [lo]) (by linarith only [hi])
  have f : β.p true = 2*t := rfl
  refine ⟨β,fun C => ?_⟩
  have h := heavy_tail n β false N C true (by rw [f]; linarith only [hi])
  rw [f,mul_div_cancel_left₀ t two_ne_zero] at h
  rwa [show -4 * (N : ℝ) * (1 - 2 * n.p)^2 * t =
    -2 * N * (2*t) * (1 - 2 * n.p)^2 by ring]

end Rati.Condensation.NoisyParity.Refined.Fit.Indexed
