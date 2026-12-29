/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SimulatedActions
import Rati.Learning.VectorObservation
import Rati.Learning.IndependentProduct

/-!
# A dimension bound for decisions with feedback

The observed law need only be a continuous function of a fixed
number of affine readings per stage. Compare with a more generous
experiment which gives independent copies at finitely many known
mixtures. It depends on exactly the same readings. The copies are
a lower-bound argument, and are never requested by the survey.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B I D : Type*} [TopologicalSpace Θ] [Fintype B] [Nonempty B]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A} {M : Mixtures Θ}
    {u : I → Θ → B → ℝ} {F : Θ → D}

variable {J : ℕ → Type*} {f : ∀ i, J i → M.Test} [CompactSpace Θ] [Nonempty Θ]
    [MetricSpace D]

theorem Mixtures.Observes.action_read [DecidableEq (MixTest I Θ)] (h : Mixtures.Observes P f)
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hr : ∀ i, ∃ R, Acts P (actionRegret (u i)) R)
    (hf : Continuous F) (hg : FromGaps u F) :
    ∃ s : ℕ → Finset (MixTest I Θ),
      ∃ Q : Sequence Θ (fun i => ↥(s i) → A i),
        Mixtures.Observes Q f ∧ ∃ R, Consistent Q F R := by
  classical
  choose R hR using hr
  obtain ⟨s, hs, he⟩ := (hg.separates hu ha).restrict (continuous_mixedRegret M hu) hf
  let K := {j : MixTest I Θ // ∃ n, j ∈ s n}
  let W (i : ℕ) := ↥(s i)
  let T (j : MixTest I Θ) x := M.mix j.2.1 x j.2.2.val
  let a (i) (x : Θ) (j : W i) := P i (T j.val x)
  let Q : Sequence Θ (fun i => W i → A i) := fun i x => ProbDist.pi (a i x)
  refine ⟨s, Q, ⟨?_, ?_⟩, ?_⟩
  · intro i x y e
    apply congrArg ProbDist.pi
    funext j
    apply h.same
    intro k
    have eq (v) : (f i k).val (T j.val v) =
        (1 - j.val.2.2.val) * (f i k).val j.val.2.1 + j.val.2.2.val * (f i k).val v :=
      (f i k).property _ _ _ j.val.2.2.property
    exact (eq x).trans (by rw [e, eq y])
  · intro i w
    simp only [Q, ProbDist.pi_apply]
    refine continuous_finsetProd _ fun j _ => ?_
    exact (h.continuous i (w j)).comp
      (M.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  let d (j : K) (i) (w : W i → A i) : ProbDist B ℝ :=
    ProbDist.dirac (if hj : j.val ∈ s i then R j.val.1 i (w ⟨j.val, hj⟩)
      else Classical.arbitrary B)
  apply he.consistent (d := d) (fun j => continuous_mixedRegret M hu j.val)
    (fun _ _ _ => actionRegret_nonneg _ _ _) hf
  intro j x
  obtain ⟨n, hn⟩ := j.property
  apply (hR j.val.1 (T j.val x)).congr'
  filter_upwards [eventually_ge_atTop n] with i hi
  have hi' : j.val ∈ s i := hs hi hn
  simp only [taskLoss, d, dite_eq_left hi', ProbDist.expect_dirac]
  exact (ProbDist.expect_pi_eval (a i x) (⟨j.val, hi'⟩ : W i)
    (fun w => mixedRegret M u j.val x (R j.val.1 i w))).symm

end Rati.Learning.Experiments
