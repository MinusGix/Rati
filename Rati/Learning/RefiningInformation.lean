/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.InformationLimits

/-! # How much can a longer record improve a decision?

For any finite state space, a refining family approaches every
future experiment uniformly in its horizon. No independence or
identifiability assumption is needed. Its remaining information
bounds the benefit of waiting for any additional data.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Set Filter
open scoped Topology

variable {Θ : Type*} [Fintype Θ] [Nonempty Θ]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  {K : ∀ n, Channel Θ (I n) ℝ} {π : ProbDist Θ ℝ} {c ε : ℝ} {n m : ℕ}

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem Refining.info_mono (h : Refining K) (π : ProbDist Θ ℝ) :
    Monotone (fun n => mutualInfo π (K n)) :=
  fun _ _ hmn => mutualInfo_le_of_blackwellDominates π (h hmn)

def infoLimit (π : ProbDist Θ ℝ) (K : ∀ n, Channel Θ (I n) ℝ) :=
  ⨆ n, mutualInfo π (K n)

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem info_bdd (π : ProbDist Θ ℝ) (K : ∀ n, Channel Θ (I n) ℝ) :
    BddAbove (range fun n => mutualInfo π (K n)) :=
  ⟨entropy π, by rintro _ ⟨n, rfl⟩; exact mutualInfo_le_entropy_prior _ _⟩

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem info_le_limit (π : ProbDist Θ ℝ) (K : ∀ n, Channel Θ (I n) ℝ) (n : ℕ) :
    mutualInfo π (K n) ≤ infoLimit π K := le_ciSup (info_bdd π K) n

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem infoLimit_le (π : ProbDist Θ ℝ) (K : ∀ n, Channel Θ (I n) ℝ) :
    infoLimit π K ≤ entropy π :=
  ciSup_le fun _ => mutualInfo_le_entropy_prior π _

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem Refining.info_tendsto (h : Refining K) (π : ProbDist Θ ℝ) :
    Tendsto (fun n => mutualInfo π (K n)) atTop (𝓝 (infoLimit π K)) :=
  tendsto_atTop_ciSup (h.info_mono π) (info_bdd π K)

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem Refining.info_series (h : Refining K) (π : ProbDist Θ ℝ) :
    HasSum (fun n => mutualInfo π (K (n + 1)) - mutualInfo π (K n))
      (infoLimit π K - mutualInfo π (K 0)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.mpr (h.info_mono π
    (Nat.le_succ i)))]
  simp only [Finset.sum_range_sub (fun i => mutualInfo π (K i))]
  exact (h.info_tendsto π).sub_const _

theorem Refining.future_bound (h : Refining K) (hc : 0 < c) (hp : ∀ θ, c ≤ π θ) (n m : ℕ) :
    (K n).deficiency (K m) ≤ √((infoLimit π K - mutualInfo π (K n)) / (2 * c)) := by
  rcases le_total m n with he|he
  · rw [deficiency_zero.mpr (h he)]
    exact Real.sqrt_nonneg _
  exact (simulates_iff_deficiency.mp ((h he).reverse hc hp)).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_sub_right
      (info_le_limit π K m) _) (mul_pos two_pos hc).le))

omit [Fintype Θ] in
/-- One sample size suffices simultaneously for all target lengths.
The simulator is allowed to depend on the target length. -/
theorem Refining.simulates_future [Finite Θ] (h : Refining K) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m, (K n).Simulates (K m) ε := by
  let _ := Fintype.ofFinite Θ
  let p : ProbDist Θ ℝ := ProbDist.uniform
  have hp (θ : Θ) : 0 < p θ := by simp only [p, ProbDist.uniform_apply]; positivity
  have hc := min_prior_pos hp
  have hu := (((h.info_tendsto p).const_sub (infoLimit p K)).div_const
    (2 * finMin p.prob)).sqrt
  rw [sub_self, zero_div, Real.sqrt_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds he)] with n hn m
  exact simulates_iff_deficiency.mpr ((h.future_bound hc (finMin_le p.prob) n m).trans
    (le_of_lt hn))

theorem Refining.future_diagonal (h : Refining K) {N M : ℕ → ℕ}
    (hn : Tendsto N atTop atTop) :
    Tendsto (fun k => (K (N k)).deficiency (K (M k))) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hb => Eventually.of_forall fun _ =>
    hb.trans_le deficiency_nonneg, fun b hb => ?_⟩
  filter_upwards [hn.eventually (h.simulates_future (half_pos hb))] with k hk
  exact (simulates_iff_deficiency.mp (hk (M k))).trans_lt (half_lt_self hb)

theorem BlackwellDominates.deficiency_sq_le_info
    {Y Z : Type*} [Fintype Y] [Nonempty Y] [Fintype Z]
    {E : Channel Θ Y ℝ} {F : Channel Θ Z ℝ} (h : E.BlackwellDominates F)
    (hc : 0 < c) (hp : ∀ θ, c ≤ π θ) :
    2 * c * F.deficiency E ^ 2 ≤ mutualInfo π E - mutualInfo π F := by
  have hu := simulates_iff_deficiency.mp (h.reverse hc hp)
  have hs := (sq_le_sq₀ deficiency_nonneg (Real.sqrt_nonneg _)).mpr hu
  have ht := mul_pos two_pos hc
  rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr
    (mutualInfo_le_of_blackwellDominates π h)) ht.le)] at hs
  rw [mul_comm]
  exact (le_div_iff₀ ht).mp hs

end Rati.Learning.Channel
