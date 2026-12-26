/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBracket

/-!
# Monotonicity at the priority intersection

Subtract h(p)/2 from each singleton cost. In the box of interest these
differences decrease with noise. The entropy of the shared message
increases when noise and both biases increase together.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

abbrev rates := Icc (0.11 : ℝ) 0.17
abbrev firstRange := Icc (0.126 : ℝ) 0.127
abbrev otherRange := Icc (0.147 : ℝ) 0.148

def leftGap (p q r : ℝ) := left p q r - binEntropy p / 2
def rightGap (p q : ℝ) := side p q - binEntropy p / 2
def total (p q r : ℝ) := entropy p q r + binEntropy p / 2

variable {p p' q q' r r' u : ℝ}

private theorem noise_gap (hu : u ∈ Icc (0.12 : ℝ) 0.15) :
    StrictMonoOn (fun p => binEntropy p - binEntropy (p * u)) rates := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (binEntropy_continuous.sub
      (binEntropy_continuous.comp (continuous_id.mul continuous_const))).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have pos : 0 < x := by linarith [hx.1]
  have up : 0 < u := by linarith [hu.1]
  have lo : 0.0132 ≤ x * u :=
    (show 0.0132 ≤ (0.11 : ℝ) * 0.12 by norm_num).trans
      (mul_le_mul hx.1.le hu.1 (by norm_num) pos.le)
  have hi : x * u < 1 := by nlinarith [hx.2, hu.2]
  have d := (hasDerivAt_binEntropy pos.ne' (by linarith [hx.2])).sub
    ((hasDerivAt_binEntropy (mul_pos pos up).ne' hi.ne).comp x ((hasDerivAt_id' x).mul_const u))
  change 0 < deriv (binEntropy - binEntropy ∘ fun y => y * u) x
  rw [d.deriv, one_mul]
  have small : 2 * log 2 < log (1-x) - log x := by
    rw [lt_sub_iff_add_lt, show 2 * log 2 = log 4 by
      simpa using (log_pow 2 2).symm.trans (congrArg log (show (2:ℝ)^2 = 4 by norm_num)),
      ← log_mul (by norm_num) pos.ne']
    exact log_lt_log (by positivity) (by linarith [hx.2])
  have large : log (1-x*u) - log (x*u) ≤ 7 * log 2 := by
    rw [sub_le_iff_le_add, show (7:ℝ) = ((7:ℕ) : ℝ) by norm_num,
      ← log_pow, ← log_mul (by positivity) (mul_pos pos up).ne']
    exact log_le_log (by linarith) (by linarith)
  have le := mul_le_mul_of_nonneg_right large up.le
  have logpos := log_pos (show (1 : ℝ) < 2 by norm_num)
  linarith only [small, le, logpos, mul_le_mul_of_nonneg_right hu.2 logpos.le]

private theorem pieces (hp : p ∈ rates) (hu : u ∈ Icc (0.12 : ℝ) 0.15) :
    p*u ∈ Icc (0 : ℝ) 2⁻¹ ∧ (1-p)*u ∈ Icc (0 : ℝ) 2⁻¹ := by
  obtain ⟨a,b⟩ := hp
  obtain ⟨c,d⟩ := hu
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private theorem fst_bias (hq : q ∈ firstRange) : q ∈ Icc (0.12 : ℝ) 0.15 :=
  ⟨by linarith [hq.1], by linarith [hq.2]⟩

private theorem snd_bias (hr : r ∈ otherRange) : r ∈ Icc (0.12 : ℝ) 0.15 :=
  ⟨by linarith [hr.1], by linarith [hr.2]⟩

theorem right_strict (hp : p ∈ rates) : StrictMonoOn (rightGap p) firstRange := by
  intro x hx y hy lt
  obtain ⟨a,b⟩ := pieces hp (fst_bias hx)
  obtain ⟨c,d⟩ := pieces hp (fst_bias hy)
  have h := binEntropy_strictMonoOn a c (mul_lt_mul_of_pos_left lt (by linarith [hp.1]))
  have k := binEntropy_strictMonoOn b d (mul_lt_mul_of_pos_left lt (by linarith [hp.2]))
  unfold rightGap side
  linarith

theorem left_strict (hp : p ∈ rates) (hq : q ∈ firstRange) :
    StrictMonoOn (leftGap p q) otherRange := by
  intro x hx y hy lt
  obtain ⟨a,b⟩ := pieces hp (snd_bias hx)
  obtain ⟨c,d⟩ := pieces hp (snd_bias hy)
  have h := binEntropy_strictMonoOn a c (mul_lt_mul_of_pos_left lt (by linarith [hp.1]))
  have k := binEntropy_strictMonoOn b d (mul_lt_mul_of_pos_left lt (by linarith [hp.2]))
  unfold leftGap left
  linarith only [h, mul_lt_mul_of_pos_left k (show 0 < 1-q by linarith [hq.2])]

theorem left_decreases (hp : p ∈ rates) (hr : r ∈ otherRange) (le : q ≤ q') :
    leftGap p q' r ≤ leftGap p q r := by
  have h := (pieces hp (snd_bias hr)).2
  have pos := binEntropy_nonneg h.1 (by linarith [h.2])
  unfold leftGap left
  linarith only [mul_le_mul_of_nonneg_right le pos]

private theorem smaller (hp : p ∈ rates) (hp' : p' ∈ rates) (lt : p < p')
    (hu : u ∈ Icc (0.12 : ℝ) 0.15) :
    binEntropy ((1-p')*u) ≤ binEntropy ((1-p)*u) :=
  binEntropy_strictMonoOn.monotoneOn (pieces hp' hu).2 (pieces hp hu).2
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hu.1]))

theorem right_falls (hq : q ∈ firstRange) : StrictAntiOn (fun p => rightGap p q) rates := by
  intro x hx y hy lt
  have bias := fst_bias hq
  have d := noise_gap bias hx hy lt
  unfold rightGap side
  linarith only [d, smaller hx hy lt bias]

theorem left_falls (hq : q ∈ firstRange) (hr : r ∈ otherRange) :
    StrictAntiOn (fun p => leftGap p q r) rates := by
  intro x hx y hy lt
  have bias := snd_bias hr
  have d := noise_gap bias hx hy lt
  have le := mul_le_mul_of_nonneg_left (smaller hx hy lt bias) (show 0 ≤ 1-q by linarith [hq.2])
  unfold leftGap left
  linarith only [d, le]

private theorem second_bounds (hp : p ∈ rates) (hq : q ∈ firstRange) (hr : r ∈ otherRange) :
    second p q r ∈ Icc (0.0635 : ℝ) 0.074 := by
  have main : 0.87 ≤ 1-(1-p)*q ∧ 1-(1-p)*q ≤ 1 := by
    constructor <;> nlinarith [hp.1, hp.2, hq.1, hq.2]
  unfold second
  exact ⟨by nlinarith [main.1, hr.1], by nlinarith [main.2, hr.1, hr.2]⟩

private theorem marked_mono (hp : p ∈ rates) (hr : r ∈ otherRange)
    (hq' : q' ∈ firstRange) (dp : p ≤ p') (dq : q ≤ q') (dr : r ≤ r') :
    q / 2 + second p q r ≤ q' / 2 + second p' q' r' := by
  have a : 0 ≤ 1-(1-p)*r := by nlinarith [hp.1, hr.1, hr.2]
  have b : 0 ≤ 1-(1-p)*q' := by nlinarith [hp.1, hq'.1, hq'.2]
  have c : 0 ≤ q'*r' := mul_nonneg (by linarith [hq'.1]) (by linarith [hr.1])
  unfold second
  linarith only [mul_le_mul_of_nonneg_left dq a, mul_le_mul_of_nonneg_left dr b,
    mul_le_mul_of_nonneg_right dp c]

/-- The first mass grows, stays below the old second mass, and the sum
of the two grows. Two transfers towards equality therefore suffice. -/
theorem entropy_mono (hp : p ∈ rates) (hq : q ∈ firstRange) (hr : r ∈ otherRange)
    (hp' : p' ∈ rates) (hq' : q' ∈ firstRange) (hr' : r' ∈ otherRange)
    (dp : p ≤ p') (dq : q ≤ q') (dr : r ≤ r') : entropy p q r ≤ entropy p' q' r' := by
  have hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) negMulLog :=
    concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc _ _)
  have h := second_bounds hp hq hr
  have k := second_bounds hp' hq' hr'
  have sum := marked_mono hp hr hq' dp dq dr
  let t := q/2 + second p q r - q'/2
  have mid : 0 ≤ t := by dsimp [t]; linarith only [hq.1, h.1, hq'.2]
  have lo : t ≤ second p' q' r' := by dsimp [t]; linarith only [sum]
  have same : second p' q' r' + (1-q'/2-second p' q' r') =
      t + (1-q/2-second p q r) := by dsimp [t]; ring
  have a := Converse.concentrate hf (a := q/2) (b := second p q r) (x := q'/2) (y := t)
    (by linarith [hq.1]) (by linarith [h.2]) (by linarith)
    (by linarith only [hq'.2, h.1]) (by dsimp [t]; ring)
  have b := Converse.concentrate hf mid (by linarith only [hq.1, h.1]) lo
    (by linarith only [hq.2, h.2, k.2]) same
  unfold entropy
  linarith only [a,b]

theorem total_strict (hp : p ∈ rates) (hq : q ∈ firstRange) (hr : r ∈ otherRange)
    (hp' : p' ∈ rates) (hq' : q' ∈ firstRange) (hr' : r' ∈ otherRange)
    (dp : p < p') (dq : q ≤ q') (dr : r ≤ r') : total p q r < total p' q' r' := by
  have mem : rates ⊆ Icc (0 : ℝ) 2⁻¹ := Icc_subset_Icc (by norm_num) (by norm_num)
  exact add_lt_add_of_le_of_lt (entropy_mono hp hq hr hp' hq' hr' dp.le dq dr)
    (div_lt_div_of_pos_right (binEntropy_strictMonoOn (mem hp) (mem hp') dp) (by norm_num))

theorem target_eq (n : Noise) (hi : n.p ≤ 0.17) : n.target = binEntropy n.p / 2 := by
  have bound := binEntropy_strictMonoOn.monotoneOn
    ⟨n.pos.le, by linarith [n.small]⟩ (by norm_num) hi
  exact min_eq_left (by linarith [and_branch])

end Rati.Condensation.NoisyParity.Masks.Priority
