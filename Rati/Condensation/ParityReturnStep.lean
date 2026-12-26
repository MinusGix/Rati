/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityReturnBounds

/-!
# Return the remaining joint cost as the next budget

Below the crossing the capped feedback is constant. Above it, the
information carried by each flag limits the fall in the joint cost
as the common singleton budget rises.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Budget
open Real Set

variable {n : Noise} {x t u : ℝ}

/-- Return the joint cost left over after spending the trial budget
on each singleton, capped at the old minimum. -/
def feedback (n : Noise) (t : ℝ) := min n.target (remaining n t)

theorem feedback_zero (n : Noise) : feedback n 0 = n.target := by
  rw [feedback,remaining_zero]
  exact min_eq_left (min_le_right _ _)

theorem feedback_mem (ht : t ∈ range n) : feedback n t ∈ range n := by
  have hx := (first_spec n (budget ht)).1.2
  have hy := (second_spec n (budget ht)).1.2
  have pos := joint_strict_left n hy (mem_Iic.mpr hx.le) (mem_Iic.mpr le_rfl) hx
  simp only [joint_one] at pos
  exact ⟨le_min (target_nonneg n) pos.le,min_le_left _ _⟩

theorem antitone (n : Noise) : AntitoneOn (feedback n) (range n) := by
  intro t ht u hu le
  exact min_le_min_left _ ((remaining_strict n).antitoneOn (budget ht) (budget hu) le)

theorem feedback_low (lo : n.p ≤ star.p) (ht : t ∈ range n) : feedback n t = n.target := by
  have e : pinning n ≤ 0 := not_lt.mp (mt (pinning_sign n).2.2.mp lo.not_gt)
  rw [pinning_remaining] at e
  have l := (remaining_strict n).antitoneOn (budget ht) (end_mem n) (budget ht).2
  exact min_eq_left ((min_le_left _ _).trans ((sub_nonpos.mp e).trans l))

theorem feedback_at_value (n : Noise) : feedback n (pinScore n) = pinScore n := by
  rcases le_total n.p star.p with l|h
  · rw [feedback_low l (value_mem n),pinScore_before n l,target_eq n (l.trans star.hp.2)]
  have f := pinScore_pinned n h
  rw [feedback,(pinned_iff n f.1).mp f,min_eq_right (value_mem n).2]

/-- A coordinate move can start at zero. Extend the positive first
coordinate estimate by continuity of the joint entropy formula. -/
private theorem move (n : Noise) (hx : x ∈ Icc (0 : ℝ) 0.162)
    (ht : 0 ≤ t) (hu : u ≤ 0.162) (le : t ≤ u) :
    joint n.p x t - joint n.p x u ≤ 0.606 * Weak.information n * (u-t) := by
  let S := {z : ℝ | joint n.p z t - joint n.p z u ≤ 0.606 * Weak.information n * (u-t)}
  have closed : IsClosed S := by
    unfold S joint left side entropy second
    exact isClosed_le (by fun_prop) (by fun_prop)
  have sub : Ioc (0 : ℝ) 0.162 ⊆ S := by
    intro z hz
    have a := Weak.joint_move n (x := z/2) (u := t/2) (v := u/2) (K := 1.212)
      (s := 0.081) ⟨half_pos hz.1,by linarith only [hz.2]⟩
      (by linarith only [ht]) (by linarith only [hu]) (by linarith only [le])
      (by norm_num) (by norm_num)
    rw [mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero,
      mul_div_cancel₀ _ two_ne_zero] at a
    change joint n.p z t - joint n.p z u ≤ _
    linarith only [a]
  apply closure_minimal sub closed
  rwa [closure_Ioc (by norm_num : (0 : ℝ) ≠ 0.162)]

theorem remaining_drop (hi : star.p ≤ n.p) (ht : t ∈ range n) (hu : u ∈ range n) (le : t ≤ u) :
    remaining n t - remaining n u ≤ 1.3 * Weak.information n * (u-t) := by
  have x := (first_strict n).monotoneOn (budget ht) (budget hu) le
  have y := (second_strict n).monotoneOn (budget ht) (budget hu) le
  have q : firstMark n u ≤ 0.162 := (marks hi hu).1.trans (by norm_num)
  have r := (marks hi hu).2
  have l := (first_spec n (budget ht)).1.1
  have m := (second_spec n (budget ht)).1.1
  have a := move n ⟨l,x.trans q⟩ m r y
  have b := move n ⟨m.trans y,r⟩ l q x
  rw [joint_swap,joint_swap n.p (secondMark n u) (firstMark n u)] at b
  unfold remaining
  linarith only [a,b,mul_le_mul_of_nonneg_left (mark_motion hi ht hu le) (Weak.info_pos n).le,
    mul_nonneg (Weak.info_pos n).le (sub_nonneg.mpr le)]

/-- A tracking bound that vanishes when the reports become independent. -/
def rate (n : Noise) := min (1/3) (1.3 * Weak.information n)

theorem rate_range (n : Noise) : rate n ∈ Ioc (0 : ℝ) (1/3) :=
  ⟨lt_min (by norm_num) (mul_pos (by norm_num) (Weak.info_pos n)),min_le_left _ _⟩

/-- Opposite variation and a uniform Lipschitz constant of one third.
The information bound becomes much smaller near independence. -/
theorem drop (ht : t ∈ range n) (hu : u ∈ range n) (le : t ≤ u) :
    feedback n t - feedback n u ∈ Icc (0 : ℝ) (rate n * (u-t)) := by
  refine ⟨sub_nonneg.mpr (antitone n ht hu le),?_⟩
  have d := sub_nonneg.mpr le
  rcases le_total n.p star.p with l|h
  · rw [feedback_low l ht,feedback_low l hu,sub_self]
    exact mul_nonneg (rate_range n).1.le d
  have i := remaining_drop h ht hu le
  rw [rate,min_eq_right (show 1.3 * Weak.information n ≤ 1 / 3 by linarith only [info_cap h])]
  unfold feedback
  rcases le_total (remaining n u) n.target with a|a
  · rw [min_eq_right a]
    exact (sub_le_sub (min_le_right _ _) le_rfl).trans i
  rw [min_eq_left a]
  linarith only [min_le_left n.target (remaining n t),
    mul_nonneg (Weak.info_pos n).le d]

theorem feedback_contract (ht : t ∈ range n) (hu : u ∈ range n) :
    |feedback n t - feedback n u| ≤ rate n * |t-u| := by
  rcases le_total t u with l|l
  · rw [abs_of_nonneg (drop ht hu l).1,abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr l)]
    exact (drop ht hu l).2
  rw [abs_sub_comm,abs_of_nonneg (drop hu ht l).1,abs_of_nonneg (sub_nonneg.mpr l)]
  exact (drop hu ht l).2

/-- The map either stays at the old optimum or returns the remaining
joint cost at the unique balance of the three costs. -/
theorem fixed_iff (ht : t ∈ range n) : feedback n t = t ↔ t = pinScore n := by
  refine ⟨fun h => le_antisymm (le_of_not_gt fun a => ?_) (le_of_not_gt fun a => ?_),
    fun h => h.symm ▸ feedback_at_value n⟩
  · have k := antitone n (value_mem n) ht a.le
    rw [h,feedback_at_value] at k
    exact a.not_ge k
  have k := antitone n ht (value_mem n) a.le
  rw [h,feedback_at_value] at k
  exact a.not_ge k

/-- The optimum lies in the last quarter of the segment from the
old budget to the returned one, whichever endpoint is larger. -/
theorem bracket (ht : t ∈ range n) :
    pinScore n ∈ uIcc (feedback n t) ((t+3*feedback n t)/4) := by
  have v := value_mem n
  rcases le_total (pinScore n) t with l|l
  · have a := drop v ht l
    rw [feedback_at_value] at a
    have e := a.2.trans (mul_le_mul_of_nonneg_right (rate_range n).2 (sub_nonneg.mpr l))
    exact ⟨(min_le_left _ _).trans (sub_nonneg.mp a.1),
      le_max_of_le_right (by linarith only [e])⟩
  have a := drop ht v l
  rw [feedback_at_value] at a
  have e := a.2.trans (mul_le_mul_of_nonneg_right (rate_range n).2 (sub_nonneg.mpr l))
  exact ⟨min_le_of_right_le (by linarith only [e]),
    (sub_nonneg.mp a.1).trans (le_max_left _ _)⟩

/-- Mix the current budget with its feedback. This choice of weights
centers the possible slopes of the update at zero. -/
def mix (n : Noise) (k t : ℝ) := (k*t + 2*feedback n t)/(2+k)

theorem mix_mem {k : ℝ} (hk : 0 ≤ k) (ht : t ∈ range n) : mix n k t ∈ range n := by
  have f := feedback_mem ht
  have l := add_pos_of_pos_of_nonneg zero_lt_two hk
  exact ⟨div_nonneg (add_nonneg (mul_nonneg hk ht.1)
    (mul_nonneg zero_le_two f.1)) l.le,(div_le_iff₀ l).mpr
    (by linarith only [mul_le_mul_of_nonneg_left ht.2 hk,f.2])⟩

theorem mix_fixed (n : Noise) {k : ℝ} (hk : 0 ≤ k) : mix n k (pinScore n) = pinScore n := by
  rw [mix,feedback_at_value,div_eq_iff (by linarith : 2 + k ≠ 0)]
  ring

theorem mix_contract {k : ℝ} (hk : rate n ≤ k) (ht : t ∈ range n) (hu : u ∈ range n) :
    |mix n k t - mix n k u| ≤ k/(2+k) * |t-u| := by
  have b {x y : ℝ} (hx : x ∈ range n) (hy : y ∈ range n) (le : x ≤ y) :
      |mix n k x - mix n k y| ≤ k/(2+k) * |x-y| := by
    have l := (rate_range n).1.trans_le hk
    have p : 0 < 2+k := by linarith only [l]
    have r := drop hx hy le
    have e := r.2.trans (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr le))
    rw [mix,mix,← sub_div,abs_div,abs_of_pos p,div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right p,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr le),abs_le]
    constructor <;> linarith only [e,r.1]
  rcases le_total t u with l|l
  · exact b ht hu l
  rw [abs_sub_comm,abs_sub_comm t]
  exact b hu ht l

variable (n : Noise)

/-- A simple fixed weight works simultaneously for all noise levels. -/
def step (t : ℝ) := (t + 6 * feedback n t) / 7

theorem step_eq (t : ℝ) : step n t = mix n (1/3) t := by
  unfold step mix
  ring

theorem step_mem (ht : t ∈ range n) : step n t ∈ range n :=
  (step_eq n t).symm ▸ mix_mem (by norm_num : (0 : ℝ) ≤ 1/3) ht

theorem contraction (ht : t ∈ range n) (hu : u ∈ range n) :
    |step n t - step n u| ≤ |t-u| / 7 := by
  rw [step_eq,step_eq]
  linarith only [mix_contract (rate_range n).2 ht hu]

theorem step_fixed : step n (pinScore n) = pinScore n := by
  rw [step,feedback_at_value]
  ring

/-- The raw update alone already brackets the optimum. The mixed
update reduces the worst possible error by at least sevenfold. -/
theorem iterate (ht : t ∈ range n) (k : ℕ) :
    (step n)^[k] t ∈ range n ∧
    |(step n)^[k] t - pinScore n| ≤ (1/7 : ℝ)^k * |t-pinScore n| := by
  induction k with
  | zero => exact ⟨ht,by simp⟩
  | succ k ih =>
    have h := contraction n ih.1 (value_mem n)
    rw [step_fixed] at h
    rw [Function.iterate_succ_apply',pow_succ]
    exact ⟨step_mem n ih.1,by linarith only [h,ih.2]⟩

/-- The stated mixing weights minimize the worst slope for the two
extreme input slopes 0 and −k. -/
theorem best_weight {k : ℝ} (hk : 0 ≤ k) :
    IsLeast {r : ℝ | ∃ a : ℝ, max |a| |a - (1-a)*k| = r} (k/(2+k)) := by
  have p : 0 < 2+k := by linarith
  constructor
  · refine ⟨k/(2+k),?_⟩
    rw [show k/(2+k) - (1-k/(2+k))*k = -(k/(2+k)) by field_simp; ring,
      abs_neg,max_self,abs_of_nonneg (div_nonneg hk p.le)]
  rintro r ⟨a,e⟩
  have x := (le_abs_self a).trans ((le_max_left _ _).trans_eq e)
  have y := (neg_le_abs (a-(1-a)*k)).trans ((le_max_right _ _).trans_eq e)
  rw [div_le_iff₀ p]
  linarith only [x,y,mul_le_mul_of_nonneg_right x hk]

end Rati.Condensation.NoisyParity.Masks.Priority.Budget
