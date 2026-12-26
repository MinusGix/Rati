/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySymmetricMotion

/-!
# All thresholds on the symmetric curve

At noise p, divide the cost of the two balanced tests by the cost of a
complete bit. This is a continuous, strictly decreasing bijection onto
the positive reals. The complete bit and the agreement gate correspond
to levels one and one half.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set

variable {n m : Noise} {d t : ℝ}

theorem relative_order : relativeCost n < relativeCost m ↔ m.p < n.p := by
  refine ⟨fun h => ?_,relative_strict m⟩
  rcases lt_trichotomy m.p n.p with l|e|u
  · exact l
  · have k : m = n := by cases m; cases n; cases e; rfl
    exact (h.ne (congrArg relativeCost k.symm)).elim
  exact (h.not_ge (relative_strict n u).le).elim

theorem relative_injective : Function.Injective relativeCost := by
  intro x y eq
  have e : x.p = y.p := le_antisymm
    (le_of_not_gt fun h => (relative_order.mpr h).ne eq)
    (le_of_not_gt fun h => (relative_order.mpr h).ne eq.symm)
  cases x
  cases y
  cases e
  rfl

theorem symmetric_info (n : Noise) : balancedCost n < log 2 - binEntropy n.p := by
  have h := balanced_mem n
  have a := joint_strict_left n (balanced_lt_one n) (mem_Iic.mpr zero_le_one)
    (balanced_lt_one n).le h.1
  have b := joint_strict_right n zero_lt_one (mem_Iic.mpr zero_le_one)
    (balanced_lt_one n).le h.1
  rw [balancedCost,← balanced_joint]
  exact (a.trans b).trans_eq (by simp [joint,entropy,second,left,side])

theorem symmetric_pos (n : Noise) : 0 < balancedCost n :=
  (half_pos (binEntropy_pos (balanced_mem n).1 (balanced_lt_one n))).trans_le
    (side_half n (balanced_unit n))

theorem noise_of_entropy (h : t ∈ Ioo (0 : ℝ) (log 2)) :
    ∃ m : Noise, binEntropy m.p = t := by
  have upper : binEntropy (1 / 2 : ℝ) = log 2 := by rw [one_div,binEntropy_two_inv]
  obtain ⟨p,hp,e⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    binEntropy_continuous.continuousOn (show t ∈ Ioo _ _ by rwa [binEntropy_zero,upper])
  exact ⟨⟨p,hp.1,hp.2⟩,e⟩

/-- Near independence, even silence costs less than any fixed
positive fraction of the bit. -/
private theorem below (hd : 0 < d) : ∃ n, relativeCost n < d := by
  have a : 0 < log 2 := log_pos (by norm_num)
  have one : 1 < 1+d := by linarith
  let t := log 2/(1+d)
  have tpos : 0 < t := div_pos a (by linarith)
  obtain ⟨n,h⟩ := noise_of_entropy ⟨tpos,div_lt_self a one⟩
  refine ⟨n,(div_lt_iff₀ (entropy_pos n)).mpr ((symmetric_info n).trans_eq ?_)⟩
  rw [h]
  have k : t*(1+d) = log 2 := div_mul_cancel₀ _ (by linarith)
  linarith only [k]

/-- At low noise the balanced signal stays informative while the
cost of directly sending a bit goes to zero. -/
private theorem above (hd : 0 < d) : ∃ n, d < relativeCost n := by
  let m : Noise := ⟨1/4,by norm_num,by norm_num⟩
  let b := binEntropy (balanced m) / 2
  have bp : 0 < b := half_pos (binEntropy_pos (balanced_mem m).1 (balanced_lt_one m))
  let t := min (binEntropy m.p / 2) (b/(2*d))
  have tm : t < binEntropy m.p := (min_le_left _ _).trans_lt (half_lt_self (entropy_pos m))
  have tp : 0 < t := lt_min (half_pos (entropy_pos m)) (div_pos bp (by positivity))
  have room : binEntropy m.p < log 2 :=
    binEntropy_lt_log_two.mpr (by linarith only [m.small])
  obtain ⟨n,e⟩ := noise_of_entropy ⟨tp,tm.trans room⟩
  have up : n.p < m.p := (binEntropy_strictMonoOn.lt_iff_lt
    ⟨n.pos.le,by linarith [n.small]⟩ ⟨m.pos.le,by linarith [m.small]⟩).mp (e.trans_lt tm)
  have k : b ≤ balancedCost n := (side_half n (balanced_unit m)).trans
    ((side_rises n).monotoneOn (balanced_half m) (balanced_half n) (balanced_strict n up).le)
  refine ⟨n,(lt_div_iff₀ (entropy_pos n)).mpr (lt_of_lt_of_le ?_ k)⟩
  have i : t ≤ b/(2*d) := min_le_right _ _
  rw [e]
  linarith only [bp,(le_div_iff₀ (by positivity : 0 < 2*d)).mp i]

/-- Every positive multiple of the bit entropy meets the cost of the
balanced tests exactly once. -/
theorem unique_level (hd : 0 < d) : ∃! n : Noise, relativeCost n = d := by
  obtain ⟨a,u⟩ := above hd
  obtain ⟨b,v⟩ := below hd
  let P := Ioo (0 : ℝ) (1/2)
  let f : P → Noise := fun p => ⟨p,p.2.1,p.2.2⟩
  have c := continuous_relative f continuous_subtype_val
  have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨p,_,e⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (⟨b.p,b.pos,b.small⟩ : P)) (mem_univ (⟨a.p,a.pos,a.small⟩ : P)) c.continuousOn
    (show d ∈ Icc (relativeCost b) (relativeCost a) from ⟨v.le,u.le⟩)
  exact ⟨f p,e,fun _ h => relative_injective (h.trans e.symm)⟩

def level (d : ℝ) (hd : 0 < d) := (unique_level hd).exists.choose

theorem level_eq (hd : 0 < d) : relativeCost (level d hd) = d :=
  (unique_level hd).exists.choose_spec

theorem level_order {k : ℝ} (hd : 0 < d) (hk : 0 < k) :
    (level d hd).p < (level k hk).p ↔ k < d := by
  rw [← relative_order,level_eq,level_eq]

theorem level_test (n : Noise) (hd : 0 < d) :
    (balancedCost n < d * binEntropy n.p ↔ (level d hd).p < n.p) ∧
    (balancedCost n = d * binEntropy n.p ↔ n = level d hd) ∧
    (d * binEntropy n.p < balancedCost n ↔ n.p < (level d hd).p) := by
  rw [← relative_order,← relative_order,level_eq]
  refine ⟨(div_lt_iff₀ (entropy_pos n)).symm,?_,(lt_div_iff₀ (entropy_pos n)).symm⟩
  rw [← div_eq_iff (entropy_pos n).ne']
  change relativeCost n = d ↔ _
  exact ⟨fun eq => relative_injective (eq.trans (level_eq hd).symm),
    fun e => e.symm ▸ level_eq hd⟩

/-- A trial on the increasing branch brackets the true cost on both
sides, independently of whether the full bit or gate is cheaper. -/
theorem balanced_window (n : Noise) {q : ℝ} (h : q ∈ Icc (0 : ℝ) (1 / 2)) :
    balancedCost n ∈ Icc (min (side n.p q) (joint n.p q q))
      (max (side n.p q) (joint n.p q q)) := by
  have m := (balanced_lt_one n).le
  have o : q ≤ 1 := by linarith only [h.2]
  rcases le_total q (balanced n) with a|b
  · exact ⟨min_le_of_left_le ((side_rises n).monotoneOn h (balanced_half n) a),
      le_max_of_le_right ((balanced_joint n).symm.trans_le (joint_anti n a m a m))⟩
  exact ⟨min_le_of_right_le ((joint_anti n b o b o).trans_eq (balanced_joint n)),
    le_max_of_le_left ((side_rises n).monotoneOn (balanced_half n) h b)⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
