/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelDistance
import Rati.Learning.ScalarObservation
import Rati.Learning.ScalarEstimation

/-! # A modulus of continuity for a finite statistical problem

Maximize the change in the desired scalar subject to triangular
discrimination of expected counts at most one. Compactness gives
a worst pair. For the lower bound, only continuity is needed.
Convexity enters the upper bound.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
variable [TopologicalSpace W] {M : Mixtures W}

def changes (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (g : W → ℝ) :=
  {d : ℝ | ∃ x y, separation N p x y ≤ 1 ∧ d = g x - g y}

def modulus (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (g : W → ℝ) :=
  sSup (changes N p g)

def ContinuousLaws (p : ∀ i, W → ProbDist (Y i) ℝ) : Prop :=
  ∀ i a, Continuous fun x => p i x a

def AffineLaws (M : Mixtures W) (p : ∀ i, W → ProbDist (Y i) ℝ) : Prop :=
  ∀ i a, M.Affine fun x => p i x a

omit [Fintype I] in
theorem ContinuousLaws.counts_continuous (hp : ContinuousLaws p) (N : I → ℕ) :
    Continuous (counts N p) :=
  continuous_pi fun j => continuous_const.mul (hp j.1 j.2)

theorem ContinuousLaws.close_pairs (hp : ContinuousLaws p) (N : I → ℕ) :
    IsClosed {z : W × W | separation N p z.1 z.2 ≤ 1} :=
  distance_closed ((hp.counts_continuous N).comp continuous_fst)
    ((hp.counts_continuous N).comp continuous_snd)
    (fun _ => counts_nonneg _ _ _) (fun _ => counts_nonneg _ _ _) _

variable [CompactSpace W] [Nonempty W]

theorem modulus_greatest (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    IsGreatest (changes N p g) (modulus N p g) := by
  let f := fun z : W × W => g z.1 - g z.2
  have hc : Continuous f := (hg.comp continuous_fst).sub (hg.comp continuous_snd)
  obtain ⟨x⟩ := ‹Nonempty W›
  obtain ⟨z, hz, hm⟩ := (hp.close_pairs N).isCompact.exists_isMaxOn
    ⟨(x, x), show separation N p x x ≤ 1 by rw [separation_self]; exact zero_le_one⟩
    hc.continuousOn
  have he : IsGreatest (changes N p g) (f z) := by
    refine ⟨⟨z.1, z.2, hz, rfl⟩, ?_⟩
    rintro _ ⟨u, v, h, rfl⟩
    exact hm (show (u, v) ∈ {q : W × W | separation N p q.1 q.2 ≤ 1} from h)
  rwa [modulus, he.csSup_eq]

theorem modulus_attained (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    ∃ x y, separation N p x y ≤ 1 ∧ modulus N p g = g x - g y :=
  (modulus_greatest N hp hg).1

theorem modulus_nonneg (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    0 ≤ modulus N p g := by
  obtain ⟨x⟩ := ‹Nonempty W›
  exact (modulus_greatest N hp hg).2 ⟨x, x, by rw [separation_self]; exact zero_le_one,
    (sub_self _).symm⟩

theorem modulus_bound (hp : ContinuousLaws p) (hg : Continuous g) (h : separation N p x y ≤ 1) :
    |g x - g y| ≤ modulus N p g := by
  have hu := (modulus_greatest N hp hg).2
  exact abs_sub_le_iff.mpr ⟨hu ⟨x, y, h, rfl⟩,
    hu ⟨y, x, (separation_comm _ _ _ _).trans_le h, rfl⟩⟩

theorem modulus_le_iff (hp : ContinuousLaws p) (hg : Continuous g) {r : ℝ} :
    modulus N p g ≤ r ↔ ∀ x y, separation N p x y ≤ 1 → |g x - g y| ≤ r := by
  refine ⟨fun hh _ _ h => (modulus_bound hp hg h).trans hh, fun h => ?_⟩
  obtain ⟨x, y, hu, he⟩ := modulus_attained N hp hg
  rw [he]
  exact (le_abs_self _).trans (h x y hu)

variable [DecidableEq I]

theorem mse_lower (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    modulus N p g ^ 2 / 8 ≤ minimaxMSE (joint N p) g := by
  obtain ⟨x, y, hu, he⟩ := modulus_attained N hp hg
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine le_minimaxMSE (M := L) (fun w => (Real.norm_eq_abs _).symm.trans_le
    (hL w (mem_univ _))) fun f b hf => ?_
  rw [he]
  linarith only [(two_values hu (g x) (g y) f).trans (add_le_add (hf x) (hf y))]

end Rati.Learning.Experiments.Panels
