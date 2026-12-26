/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTrial

/-!
# Certified values in the noisy-parity guide

The first four numbers of each row are the flip probability, the
displayed marks and the displayed optimum. The last two are trial
probabilities used only to verify those rounded values.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Trial
open Real Set Rati.Condensation.Bracket

/-- A single trial gives a short enclosure at 16 percent noise. -/
theorem at_16 {n : Noise} (hp : n.p = 0.16) :
    optimum n ∈ Icc 0.2178200932 0.2178200939 := by
  have h := bound (n := n) (p := 0.16) (q := 0.125689708) (r := 0.145716866)
    (l := 0.2178200932) (u := 0.2178200939) (by norm_num at hp ⊢; exact hp) (by decide +kernel)
  norm_num at h ⊢
  exact h

structure Row where
  p : ℚ
  q : ℚ
  r : ℚ
  score : ℚ
  x : ℚ
  y : ℚ

/-- Strict error below half of the last displayed place. -/
def Rounded (t : ℝ) (s : ℚ) :=
  t ∈ Ioo ((s : ℝ) - 0.0000000000005) ((s : ℝ) + 0.0000000000005)

private def inside (l u s : ℚ) : Prop :=
  s - 0.0000000000005 < l ∧ u < s + 0.0000000000005

private instance (l u s : ℚ) : Decidable (inside l u s) := by
  unfold inside
  infer_instance

private theorem rounded_of_inside {l u s : ℚ} {v : ℝ}
    (h : inside l u s) (e : v ∈ Icc (l : ℝ) u) : Rounded v s := by
  have a := (Rat.cast_lt (K := ℝ)).mpr h.1
  have b := (Rat.cast_lt (K := ℝ)).mpr h.2
  unfold Rounded
  norm_num at a b ⊢
  exact Icc_subset_Ioo a b e

private def Row.test (d : Row) :=
  let ε : ℚ := 0.000000000000001
  let z := estimate d.p d.x d.y
  checkMarks d.p d.x d.y (d.x - ε) (d.x + ε) (d.y - ε) (d.y + ε) &&
    decide (inside (d.x - ε) (d.x + ε) d.q ∧ inside (d.y - ε) (d.y + ε) d.r ∧
      inside z.lo z.hi d.score)

def table : List Row := [
    ⟨0.16,0.125689707558,0.145716865650,0.217820093323,0.125689707557811093,0.145716865649802439⟩,
    ⟨0.17,0.115945091070,0.132333823281,0.206820209489,0.115945091070338702,0.132333823281235687⟩,
    ⟨0.175,0.111265406562,0.126080484933,0.201321874455,0.111265406561824225,0.126080484932854150⟩,
    ⟨0.18,0.106713485746,0.120098740337,0.195834687927,0.106713485745542669,0.120098740337419756⟩,
    ⟨0.2,0.089761715893,0.098622283680,0.174126776670,0.089761715892883534,0.098622283679729344⟩,
    ⟨0.25,0.055576415234,0.058529790334,0.123233307716,0.055576415233956148,0.058529790334292016⟩,
    ⟨0.3,0.031475125360,0.032317664415,0.079635725930,0.031475125360436690,0.032317664414506325⟩,
    ⟨0.4,0.005880723204,0.005904561849,0.020016678011,0.005880723204288694,0.005904561849076001⟩,
    ⟨0.49,0.000033328815,0.000033329432,0.000200006669,0.000033328814914615,0.000033329431921438⟩]

private theorem checked : table.all Row.test := by
  decide +kernel

/-- The two mark probabilities and the unrestricted optimum round
to the twelve decimal places in each row of PARITY_PINNING.md. -/
theorem table_spec {d : Row} (row : d ∈ table) {n : Noise} (sample : n.p = d.p) :
    Rounded (firstMark n (optimum n)) d.q ∧ Rounded (secondMark n (optimum n)) d.r ∧
    Rounded (optimum n) d.score := by
  have h := List.all_eq_true.mp checked d row
  simp only [Row.test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ok,x,y,t⟩ := h
  obtain ⟨q,r⟩ := marks sample ok
  simp only [checkMarks,decide_eq_true_eq] at ok
  exact ⟨rounded_of_inside x q,rounded_of_inside y r,
    rounded_of_inside t (estimate_spec sample ok.2.1 ok.2.2.1)⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Trial
