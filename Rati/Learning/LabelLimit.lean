/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LabelRecovery

/-! # When the limit of a learning process is a label

A refining sequence has a deterministic limit exactly when the
label separates asymptotically distinguishable classes and every
finite experiment is constant within a class. Its limiting mutual
information is then just the entropy of that label.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Set Filter
open scoped Topology

variable {Θ Y Z A : Type*} [Fintype Y] [Fintype Z] [Fintype A] [DecidableEq A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {f : Θ → A} {ε : ℝ}
variable [Fintype Θ] [Nonempty Θ] [Nonempty A]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  {F : ∀ n, Channel Θ (I n) ℝ}

omit [Fintype Θ] [Nonempty A] in
theorem ofDet_dominates_iff :
    (Channel.ofDet f).BlackwellDominates K ↔ ∀ x y, f x = f y → K x = K y := by
  classical
  constructor
  · rintro ⟨G, rfl⟩ x y h
    ext a
    simp [comp_apply, ite_mul, h]
  intro h
  let g (a : A) := if ha : ∃ x, f x = a then ha.choose else Classical.arbitrary Θ
  have hg (x : Θ) : f (g (f x)) = f x := by
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    dsimp only [g]
    rw [dite_eq_left hx]
    exact hx.choose_spec
  refine ⟨⟨fun a => K (g a)⟩, ?_⟩
  ext x y
  simp [comp_apply, ite_mul, h _ _ (hg x)]

omit [Nonempty Θ] [Nonempty A] in
theorem info_ofDet (π : ProbDist Θ ℝ) (f : Θ → A) :
    mutualInfo π (Channel.ofDet f) = entropy (π.map f) := by
  have hm : (Channel.ofDet (R := ℝ) f).marginal π = π.map f := by
    ext a
    simp [mul_ite, eq_comm]
  rw [mutualInfo_rows, hm, entropy]
  have he (x : Θ) : klDiv (Channel.ofDet f x) (π.map f) = -Real.log (π.map f (f x)) := by
    rw [klDiv, Finset.sum_eq_single (f x)]
    · simp only [ofDet_apply, ite_true, one_mul, one_div, Real.log_inv]
    · intro b _ hb
      rw [ofDet_apply, ite_eq_right hb, zero_mul]
    simp
  simp_rw [he]
  have ht (a : A) : Real.negMulLog (π.map f a) =
      ∑ x, if f x = a then π x * -Real.log (π.map f a) else 0 := by
    conv_lhs => rw [Real.negMulLog, neg_mul, ← mul_neg]
    nth_rw 1 [ProbDist.map_apply]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp

theorem Refining.label_limit_iff (h : Refining F) :
    LimitExperiment F (Channel.ofDet f) ↔
      (∀ x y, f x = f y → ∀ n, F n x = F n y) ∧
      (∀ x y, f x ≠ f y → Tendsto (fun n => tvDist (F n x) (F n y)) atTop (𝓝 1)) := by
  refine ⟨fun ha => ⟨fun x y he n => ofDet_dominates_iff.mp (ha.dominates h n) x y he,
    label_recovery_iff.mp ha.to_limit⟩, fun ha => ⟨label_recovery_iff.mpr ha.2, ?_⟩⟩
  have hu (n) : (Channel.ofDet f).BlackwellDominates (F n) :=
    ofDet_dominates_iff.mpr fun x y he => ha.1 x y he n
  exact tendsto_const_nhds.congr fun n => (deficiency_zero.mpr (hu n)).symm

theorem LimitExperiment.label_info (h : LimitExperiment F (Channel.ofDet f))
    (π : ProbDist Θ ℝ) :
    Tendsto (fun n => mutualInfo π (F n)) atTop (𝓝 (entropy (π.map f))) := by
  rw [← info_ofDet]
  exact h.info π

end Rati.Learning.Channel
