/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityReturnStep
import Rati.Condensation.ParitySolution

/-!
# A global iteration for the noisy-parity optimum

Start from the better of silence and the agreement gate. A single
evaluation bounds the possible saving. Filling the marks at the
resulting upper bound realizes at least three quarters of it.
Repeated updates converge to the unrestricted minimum.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Budget
open Real Set Filter Topology TwoReader

variable (n : Noise)

theorem top : n.target ∈ range n := ⟨target_nonneg n,le_rfl⟩

/-- The same feedback equation specifies the unrestricted answer
at every noise, without testing which optimizer wins. -/
theorem optimum_iff {t : ℝ} : t = optimum n ↔ t ∈ range n ∧ feedback n t = t := by
  rw [optimum_eq_pinScore]
  exact ⟨fun h => h.symm ▸ And.intro (value_mem n) (feedback_at_value n),
    fun h => (fixed_iff h.1).mp h.2⟩

/-- From the old minimum, the mixed iteration contracts the error
relative to the best possible saving. -/
theorem error (k : ℕ) :
    |(step n)^[k] n.target - optimum n| ≤ (1/7 : ℝ)^k * (n.target - optimum n) := by
  rw [optimum_eq_pinScore]
  have h := (iterate n (top n) k).2
  rwa [abs_of_nonneg (sub_nonneg.mpr (value_mem n).2)] at h

theorem limit : Tendsto (fun k : ℕ => (step n)^[k] n.target) atTop (𝓝 (optimum n)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (error n) (by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num)).mul_const (n.target - optimum n))

/-- The size of the first step from the old minimum, before mixing. -/
def gap := n.target - feedback n n.target

/-- The one-step gap bounds the maximum possible saving. The relative
overestimate is at most one third, and vanishes at independence. -/
theorem saving :
    n.target - optimum n ≤ gap n ∧
    gap n ≤ (1+rate n) * (n.target-optimum n) := by
  rw [optimum_eq_pinScore,gap]
  have d := drop (value_mem n) (top n) (value_mem n).2
  rw [feedback_at_value] at d
  exact ⟨by linarith only [d.1],by linarith only [d.2]⟩

theorem gap_nonneg : 0 ≤ gap n := sub_nonneg.mpr (feedback_mem (top n)).2

/-- The gap is a complete test for the usefulness of independent masks. -/
theorem gap_pos_iff : 0 < gap n ↔ Helps n := by
  rw [helps_iff_optimum_lt,← sub_pos (a := n.target) (b := optimum n)]
  refine ⟨fun p => ?_,fun p => p.trans_le (saving n).1⟩
  exact pos_of_mul_pos_right (p.trans_le (saving n).2)
    (add_nonneg zero_le_one (rate_range n).1.le)

/-- A second budget computed directly from the first gap, without
using the unknown optimum. -/
def offer := n.target - gap n / (1+rate n)

theorem offer_bounds : offer n ∈ Icc (optimum n) n.target := by
  have le := (saving n).2
  have pos := add_pos zero_lt_one (rate_range n).1
  rw [offer,mem_Icc,le_sub_comm,div_le_iff₀ pos,mul_comm]
  exact ⟨le,sub_le_self _ (div_nonneg (gap_nonneg n) pos.le)⟩

/-- This budget retains at least three quarters of the saving. -/
theorem offer_saving :
    (n.target - optimum n)/(1+rate n) ≤ n.target - offer n ∧
    3/4 * (n.target - optimum n) ≤ n.target - offer n := by
  have p := add_pos zero_lt_one (rate_range n).1
  have q := sub_nonneg.mpr (optimum_bounds n).2
  rw [offer,sub_sub_cancel]
  refine ⟨div_le_div_of_nonneg_right (saving n).1 p.le,?_⟩
  rw [le_div_iff₀ p]
  linarith only [(saving n).1,mul_le_mul_of_nonneg_left (rate_range n).2 q]

theorem offer_lt_iff : offer n < n.target ↔ star.p < n.p := by
  rw [← sub_pos (a := n.target) (b := offer n),offer,sub_sub_cancel,
    div_pos_iff_of_pos_right (add_pos zero_lt_one (rate_range n).1),
    gap_pos_iff,helps_iff]

/-- From the crossing onward any budget between the optimum and the old
minimum costs exactly the amount requested when both marks are filled. -/
theorem filled_cost (high : star.p ≤ n.p) {t : ℝ} (ht : t ∈ Icc (optimum n) n.target) :
    cost n.p (firstMark n t) (secondMark n t) = t := by
  rw [optimum_eq_pinScore] at ht
  have h := budget (show t ∈ range n from ⟨(value_mem n).1.trans ht.1,ht.2⟩)
  have root := pinScore_pinned n high
  have j := (remaining_strict n).antitoneOn root.1 h ht.1
  rw [(pinned_iff n root.1).mp root] at j
  rw [cost,(first_spec n h).2,(second_spec n h).2,max_self]
  exact max_eq_left (j.trans ht.1)

/-- Binary realizations at the indicated biases, with both the private
and the shared records. This includes all the upper bounds in the search. -/
theorem filled_binary (high : star.p ≤ n.p) {t : ℝ} (ht : t ∈ Icc (optimum n) n.target) :
    ∃ μ ν : Law Bool,
      μ.mass id true = firstMark n t ∧ ν.mass id true = secondMark n t ∧
      Decodes obs (raw obs (priority (id : Bool → Bool) (id : Bool → Bool))) ∧
      worst (law n μ ν) obs (raw obs (priority id id)) = t := by
  have l := (optimum_eq_pinScore n).symm.trans_le ht.1
  have h := budget (show t ∈ range n from ⟨(value_mem n).1.trans l,ht.2⟩)
  have pos := (pinScore_pinned n high).pos.trans_le l
  have x := first_strict n (start_mem n) h pos
  have y := second_strict n (start_mem n) h pos
  rw [first_zero] at x
  rw [second_zero] at y
  let μ := coin _ x (first_spec n h).1.2
  let ν := coin _ y (second_spec n h).1.2
  refine ⟨μ,ν,μ.push_id true,ν.push_id true,raw_decodes _ _,?_⟩
  rw [worst_eq,μ.push_id,ν.push_id]
  exact filled_cost n high ht

/-- The cheaper unmasked strategy works when t is the old minimum.
Every strictly better upper bound has the explicit priority realization. -/
theorem realizes {t : ℝ} (ht : t ∈ Icc (optimum n) n.target) :
    ∃ (μ ν : Law Bool) (s : World Bool Bool → Bool × Bool),
      Decodes obs (raw obs s) ∧ worst (law n μ ν) obs (raw obs s) = t := by
  rcases le_total n.p star.p with low|high
  · rw [le_antisymm ht.2 ((optimum_eq_target_iff n).mpr low ▸ ht.1),
      ← (optimum_eq_target_iff n).mpr low]
    exact optimum_binary n
  obtain ⟨μ,ν,_,_,dec,eq⟩ := filled_binary n high ht
  exact ⟨μ,ν,priority id id,dec,eq⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Budget
