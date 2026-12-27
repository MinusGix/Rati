/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TagLimit
import Rati.Condensation.ParityParallelAtomBounds

/-!
# A common half-bit equation for two different experiments

For square-root copying, no limiting fraction can exceed twice the
noise where the unmasked parallel parity protocol changes choice.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter Topology NoisyParity.Masks.Parallel
variable {σ : Law Bool} {n r : ℕ → ℕ} {x : ℝ}

/-- A ceiling on every subsequential limit of achievable fractions.
No assertion of equality is needed. -/
theorem square_limit (e : σ.p true ^ 2 = 1 / 2) (g : Tendsto n atTop atTop)
    (h : Tendsto (fun i => r i / (n i : ℝ)) atTop (𝓝 x))
    (v : ∀ᶠ i in atTop, r i ≤ n i ∧
      ExactCode σ (fun _ => id) (withTag σ id σ) (n i) (r i) 0) :
    x ≤ 2 * pivot.p := by
  have p : x ≤ 1 := by
    apply le_of_tendsto h
    filter_upwards [v,g.eventually (eventually_gt_atTop 0)] with i l a
    exact (div_le_one (Nat.cast_pos.mpr a)).mpr (Nat.cast_le.mpr l.1)
  have b := Supplies.limit (σ := σ) (κ := σ) g h
    (v.mono fun _ a => ⟨a.1,tag_iff.mp a.2⟩) true one_pos (square_peak e)
  have z := congrArg log e
  rw [log_pow,one_div,log_inv] at z
  norm_num only [Nat.cast_ofNat] at z
  simp only [TagRate.profile,log_one,mul_zero,add_zero] at b
  by_contra! w
  have q := pivot.pos
  have y := binEntropy_strictMonoOn (a := pivot.p) (b := x/2)
    ⟨q.le,by linarith only [pivot.small]⟩
    ⟨by linarith only [w,q],by linarith only [p]⟩ (by linarith only [w])
  linarith only [pivot_eq,b,z,y]

theorem square_limit_bound (e : σ.p true ^ 2 = 1 / 2) (g : Tendsto n atTop atTop)
    (h : Tendsto (fun i => r i / (n i : ℝ)) atTop (𝓝 x))
    (v : ∀ᶠ i in atTop, r i ≤ n i ∧
      ExactCode σ (fun _ => id) (withTag σ id σ) (n i) (r i) 0) :
    x < 0.220055728876719106 := by
  have a := pivot_bracket.2
  norm_num [pivotHi] at a
  linarith only [square_limit e g h v,a]

end Rati.Condensation.TwoReader.Experiment
