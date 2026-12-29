/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RareTest

/-!
# A score constraint at the boundary of the simplex

If a target outcome can be arbitrarily rare, every finite
attainable rate r requires a table taking values in [0,r]
whose expectation is exactly its probability in every state.
This direction works for arbitrary finite output alphabets.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {Θ A B : Type*} [Fintype A] [Fintype B] {M N : ℕ → ℕ} {r : ℝ}
    {K : Channel Θ A ℝ} {L : Channel Θ B ℝ}

/-- A nonnegative representation of the probability of one cell. -/
def Table (K : Channel Θ A ℝ) (L : Channel Θ B ℝ) (b : B) (r : ℝ) :=
  ∃ f : A → ℝ, (∀ i, f i ∈ Icc (0 : ℝ) r) ∧ ∀ x, (K x).expect f = L x b

/-- No constraint on a cell whose probability stays above a
positive floor. Otherwise a bounded nonnegative table must exist. -/
def Boundary (K : Channel Θ A ℝ) (L : Channel Θ B ℝ) (r : ℝ) :=
  ∀ b, (∃ d > 0, ∀ x, d ≤ L x b) ∨ Table K L b r

theorem Table.of_approx {b : B}
    (h : ∀ d > 0, ∃ f : A → ℝ, (∀ i, f i ∈ Icc (0 : ℝ) (r + d)) ∧
      ∀ x, |(K x).expect f - L x b| ≤ d) : Table K L b r := by
  let d (n : ℕ) : ℝ := 1 / (n+1)
  choose f hf he using fun n => h (d n) (by unfold d; positivity)
  have hb (n) : f n ∈ Icc (fun _ => (0:ℝ)) (fun _ => r+1) := by
    have hd : d n ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact ⟨fun i => (hf n i).1,fun i => (hf n i).2.trans (add_le_add_right hd _)⟩
  obtain ⟨g,hg,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hb
  have hd : Tendsto (fun n => d (φ n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨g,fun i => ⟨hg.1 i,?_⟩,fun x => ?_⟩
  · simpa using le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp ht i)
      (hd.const_add r) (Eventually.of_forall fun n => (hf (φ n) i).2)
  have hc : Continuous (fun z => |(K x).expect z - L x b|) := by
    unfold expect
    fun_prop
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
    (hc.continuousAt.tendsto.comp ht) hd (Eventually.of_forall fun n => he (φ n) x)))

/-- The rate need only be approached along a subsequence. -/
theorem Vanishing.boundary (h : Vanishing K L M N)
    (ha : JointlyAffine K L) (hn : Tendsto N atTop atTop) (hr : 0 ≤ r)
    (hm : ∀ c > r, ∃ᶠ i in atTop, (M i : ℝ) / N i ≤ c) :
    Boundary K L r := by
  intro b
  by_cases hp : ∃ d > 0, ∀ x, d ≤ L x b
  · exact Or.inl hp
  push Not at hp
  right
  apply Table.of_approx
  intro d hd
  let c := r+d
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min zero_lt_one
    (div_pos hd (by positivity : 0 < 5 + c^2)))
  obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp hw'
  obtain ⟨i,hi,hni,hs⟩ := ((hm c (lt_add_of_pos_right r hd)).and_eventually
    ((hn.eventually (eventually_gt_atTop 0)).and (h _ (pow_pos hw 2)))).exists
  have hn' : 0 < (N i:ℝ) := by positivity
  have hn₁ : (1 : ℝ) ≤ N i := by exact_mod_cast hni
  obtain ⟨z,hz⟩ := hp _ (div_pos (pow_pos hw 2) hn')
  obtain ⟨f,hf,he⟩ := Rare.score ha hs hni b z
  refine ⟨f,fun j => ⟨(hf j).1,(hf j).2.trans hi⟩,fun x => ?_⟩
  have hu := he x (w / N i) ⟨(div_pos hw hn').le,(div_le_one hn').mpr (hw₁.le.trans hn₁)⟩
  rw [mul_div_cancel₀ _ hn'.ne'] at hu
  have hl : (M i : ℝ) * (w / N i) ≤ c * w := by
    rw [← mul_div_assoc, mul_comm (M i : ℝ), mul_div_assoc, mul_comm c]
    exact mul_le_mul_of_nonneg_left hi hw.le
  have hx := pow_le_pow_left₀ (by positivity : 0 ≤ (M i : ℝ) * (w / N i)) hl 2
  apply le_of_mul_le_mul_left _ hw
  linarith only [hu, hx, (lt_div_iff₀ hn').mp hz,
    mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0 < 5 + c^2)).mp hw₂) hw]

end Rati.Learning.SampleConversion
