/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ObservedMoments

/-! # Likelihood representation for arbitrary affine panels

The observations may have different finite alphabets and
arbitrarily many replicas. Each person supplies a single
factor in the likelihood, even with a long record.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y : W} {N : I → ℕ}
    [TopologicalSpace W] {M : Mixtures W} {t u s : ℝ} [DecidableEq I]

omit [TopologicalSpace W] in
theorem joint_strict (N : I → ℕ) (hx : ∀ i a, 0 < p i x a) (v : Data N Y) :
    0 < joint N p x v := by
  simp only [joint, ProbDist.pi_apply, ProbDist.iid_apply]
  exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => hx _ _

theorem panelScores_ratio (N : I → ℕ) (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (v : Data N Y) (s : unitInterval) :
    joint N p (M.mix x y s.val) v / joint N p x v =
      exp (sampleLog (panelScores N p x y v) s.val) := by
  have hs := panel_positive h hx hy s.property
  have hh := div_pos (joint_strict N hs v) (joint_strict N hx v)
  refine (exp_log hh).symm.trans (congrArg exp ?_)
  change logRatio (joint N p x) (joint N p (M.mix x y s.val)) v = _
  rw [joint_log N hx hs, sampleLog, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [logScore, logRatio, panelScores]
  have he : p i (M.mix x y s.val) = mixtureLaw (p i x) (p i y) s := by
    ext a
    exact h i a x y s.val s.property
  rw [he, mixtureLaw_ratio (hx i)]

theorem panel_observed (N : I → ℕ) (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) {P : unitInterval → ProbDist (Data N Y) ℝ}
    (he : ∀ v : unitInterval, P v = joint N p (M.mix x y v.val)) :
    ObservedScore P (panelScores N p x y) (panelInfo N p x y) (panelFourth N p x y) := by
  have hn : P 0 = joint N p x := by rw [he, show (0 : unitInterval).val = 0 from rfl, M.left]
  refine ⟨hn.symm ▸ joint_strict N hx, ?_, ?_, ?_, ?_⟩
  · intro v j
    unfold panelScores mixtureScore
    linarith only [div_pos (hy j.1 (v j.1 j.2)) (hx j.1 (v j.1 j.2))]
  · intro i s
    rw [hn, he s, panelScores_ratio N h hx hy]
  · rw [hn]
    exact panelScores_variance N hx y
  rw [hn, panelScores_fourth]

end Rati.SLT.Switch
