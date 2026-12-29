/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AbundantInput
import Rati.Learning.ClippedCoin
import Rati.Learning.PanelLimits

/-!
# Simulating rare coins from a signed score

No lower bound on a target probability is needed if the number
of inputs grows faster than the square of the requested count.
A single clipped estimate drives the whole sample.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {Θ A : Type*} [Fintype A] {K : Channel Θ A ℝ} {U : Channel Θ Bool ℝ}
    {M N : ℕ → ℕ} {t : ℝ} {m : ℕ}

theorem Vanishing.preprocess {B C : Type*} [Fintype B] [Fintype C]
    {L : Channel Θ B ℝ} {F : Channel Θ C ℝ}
    (h : Vanishing L F M N) (hp : K.BlackwellDominates L) :
    Vanishing K F M N := by
  intro ε he
  filter_upwards [h ε he] with i hi
  simpa only [zero_add] using (Channel.simulates_zero.mpr (hp.iid (M i))).trans hi

theorem clip_error (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) : |t - clipUnit s| ≤ |t - s| := by
  rcases le_total s 0 with hl | hl
  · rw [clipUnit,max_eq_left ((min_le_left _ _).trans hl),
      abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr (hl.trans ht.1))]
    exact sub_le_sub_left hl _
  rcases le_total s 1 with hu | hu
  · rw [clipUnit_eq ⟨hl,hu⟩]
  rw [clipUnit,min_eq_right hu,max_eq_right zero_le_one,
    abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr (ht.2.trans hu))]
  exact neg_le_neg (sub_le_sub_left hu _)

theorem scaled_error (P Q : ProbDist A ℝ) (n : ℕ) :
    tvDist (P.iid n) (Q.iid n) ≤ n * tvDist P Q := by
  have h := (Rare.seen_bound n ⟨tvDist_nonneg P Q,tvDist_le_one P Q⟩).1
  unfold Rare.seen at h
  linarith only [h, Panel.iid_overlap P Q n]

theorem signed_simulation (f : A → ℝ) (he : ∀ x, (K x).expect f = U x true)
    (hm : 0 < m) (n : ℕ) :
    (K.iid m).Simulates (U.iid n) (n * √(magnitude f ^ 2 / m)) := by
  refine ⟨⟨fun w => (ClippedCoin.toss f m w).iid n⟩,fun x => ?_⟩
  refine (((K x).iid m).tv_mixture_le ((U x).iid n)
    (fun w => (ClippedCoin.toss f m w).iid n)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (average_error (K x) f hm)
    (Nat.cast_nonneg (α:=ℝ) n))
  rw [← expect_const_mul,he]
  apply expect_mono
  intro w
  refine (scaled_error _ _ n).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  rw [ClippedCoin.tv_bool,ClippedCoin.heads]
  exact clip_error ⟨(U x).nonneg _,(U x).le_one _⟩ _

/-- Enough input for the absolute error of one estimate to be o(1/N). -/
def Superquadratic (M N : ℕ → ℕ) :=
  Tendsto (fun i => (M i : ℝ) / (N i : ℝ)^2) atTop atTop

theorem superquadratic_iff (hn : Tendsto N atTop atTop) :
    Superquadratic M N ↔ ∀ c : ℝ, 0 ≤ c → ∀ᶠ i in atTop, c * (N i : ℝ)^2 < M i := by
  have ht : Tendsto (fun i => N i ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide) (N i)) hn
  simpa only [Superquadratic, Abundant, Nat.cast_pow] using (abundant_iff (M:=M) ht).symm

theorem signed_sufficient (f : A → ℝ) (he : ∀ x, (K x).expect f = U x true)
    (hn : Tendsto N atTop atTop) (hs : Superquadratic M N) : Vanishing K U M N := by
  intro ε hε
  have hh := (superquadratic_iff hn).mp hs
  filter_upwards [hh (magnitude f ^ 2 / ε ^ 2) (by positivity),hh 0 le_rfl] with i hi hm
  rw [zero_mul] at hm
  refine relax (signed_simulation f he (Nat.cast_pos.mp hm) _) (le_of_sq_le_sq ?_ hε.le)
  rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hm]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < ε^2)] at hi
  linarith only [hi]

end Rati.Learning.SampleConversion
