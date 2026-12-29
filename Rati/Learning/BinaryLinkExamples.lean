/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryLink
import Rati.Learning.TwoStateSymmetric

/-!
# Flips and erasures carry different amounts of usable evidence

The two channels have the same optimal probability of guessing a
fair bit. Their strengths can differ by an arbitrarily large factor.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Channel.TwoState

variable {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2))

theorem flip_strength : strength (symmetric u hu) = (1 - 2 * u)^2 := by
  simp [strength_formula, symmetric]
  ring

theorem erasure_strength : strength (erase u hu) = 1 - 2 * u := by
  by_cases e : 1 - 2 * u = 0
  · simp [strength_formula, Fintype.sum_option, erase_none, erase_some, e]
  simp [strength_formula, Fintype.sum_option, erase_some, erase_none]
  field_simp
  ring

theorem square_relation : strength (symmetric u hu) = strength (erase u hu) ^ 2 := by
  rw [flip_strength, erasure_strength]

theorem fair_accuracy :
    (symmetric u hu).optimum (Channel.guess (fun _ => 1 / 2)) = 1 - u ∧
    (erase u hu).optimum (Channel.guess (fun _ => 1 / 2)) = 1 - u := by
  have h := hu.2
  constructor
  · rw [gain_guess]
    norm_num [gain, symmetric, ProbDist.mix_apply, ProbDist.dirac_apply]
    simp only [max_def]; split_ifs <;> linarith
  rw [gain_guess]
  simp only [gain, Fintype.sum_option, Fintype.sum_bool, erase_none, erase_some]
  norm_num
  simp only [max_def]; split_ifs <;> linarith

end Rati.Learning.BinaryLink
