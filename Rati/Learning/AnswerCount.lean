/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ValueStorage

/-!
# Counting realized posteriors from an observation table

When the nonzero entries of each column are constant, the distinct
support patterns are exactly the distinct posteriors. The observation
probabilities and the prior may be nonuniform.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math Filter
open scoped Topology

variable {Θ Y D : Type} [Fintype Θ] [Fintype Y] [Fintype D]
  {B : Channel Θ Y ℝ} {π : ProbDist Θ ℝ}

/-- Count classes via any surjective labelling, provided every raw
observation has positive probability. -/
theorem count (f : Y → D) (s : Function.Surjective f)
    (p : ∀ y, 0 < B.marginal π y)
    (e : ∀ y z, B.reversal π y = B.reversal π z ↔ f y = f z) :
    Fintype.card (Answers B π) = Fintype.card D := by
  classical
  choose g h using s
  let q : D → Answers B π := fun i => ⟨_, g i, p _, rfl⟩
  apply Eq.symm
  apply Fintype.card_congr
  refine Equiv.ofBijective q ⟨?_, ?_⟩
  · intro i j a
    have d := (e (g i) (g j)).mp (congrArg Subtype.val a)
    rwa [h, h] at d
  intro a
  obtain ⟨y, _, l⟩ := Answers.represented B π a
  exact ⟨f y, Subtype.ext (((e (g (f y)) y).mpr (h (f y))).trans l)⟩

omit [Fintype D] in
theorem posterior_support (p : ∀ θ, 0 < π θ) {y : Y} (m : 0 < B.marginal π y) (i : Θ) :
    0 < B.reversal π y i ↔ 0 < B i y := by
  rw [← mul_pos_iff_of_pos_left m, reversal_bayes, mul_pos_iff_of_pos_left (p i)]

omit [Fintype D] in
theorem proportional {y z : Y} (m : 0 < B.marginal π y) (l : 0 < B.marginal π z)
    (e : ∀ i j, B i y * B j z = B i z * B j y) :
    B.reversal π y = B.reversal π z := by
  ext i
  apply mul_left_cancel₀ (mul_pos m l).ne'
  conv_lhs => rw [mul_comm _ (B.marginal π z), mul_assoc, reversal_bayes]
  conv_rhs => rw [mul_assoc, reversal_bayes]
  simp only [marginal_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  linarith only [congrArg (fun v => π i * π j * v) (e i j)]

theorem count_support (p : ∀ θ, 0 < π θ) (f : Y → D) (s : Function.Surjective f)
    (full : ∀ y, ∃ i, 0 < B i y)
    (flat : ∀ y i j, 0 < B i y → 0 < B j y → B i y = B j y)
    (e : ∀ y z, (∀ i, 0 < B i y ↔ 0 < B i z) ↔ f y = f z) :
    Fintype.card (Answers B π) = Fintype.card D := by
  have m (y) : 0 < B.marginal π y := by
    obtain ⟨i, a⟩ := full y
    rw [marginal_apply]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (π.nonneg j) ((B j).nonneg y))
      ⟨i, Finset.mem_univ _, mul_pos (p i) a⟩
  refine count f s m fun y z => ?_
  rw [← e]
  constructor
  · intro a i
    rw [← posterior_support p (m y), ← posterior_support p (m z), a]
  intro a
  apply proportional (m y) (m z)
  intro i j
  rcases ((B i).nonneg y).eq_or_lt with u | u
  · have l := ((B i).nonneg z).eq_or_lt.resolve_right (mt (a i).mpr u.not_lt)
    rw [← u, ← l, zero_mul, zero_mul]
  rcases ((B j).nonneg y).eq_or_lt with v | v
  · have l := ((B j).nonneg z).eq_or_lt.resolve_right (mt (a j).mpr v.not_lt)
    rw [← v, ← l, mul_zero, mul_zero]
  rw [flat y i j u v, flat z i j ((a i).mp u) ((a j).mp v), mul_comm]

end Rati.Learning.Channel.DecisionTest
