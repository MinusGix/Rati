/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskRegion
import Rati.Condensation.ParityInteractiveOneMaskSwitch
import Rati.Condensation.ParityInteractiveOnePhase

/-!
# One active mask chooses the smaller of two widths
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

variable {n : Noise} {q r : ℝ}

/-- The only width needed at equal budgets. -/
def width (n : Noise) := min (Dialogue.fullRate n) (OneWay.mark n)

def value (n : Noise) := side n.p (width n)

theorem width_mem (n : Noise) : width n ∈ Ioo (0 : ℝ) (1/2) :=
  ⟨lt_min (Dialogue.full_mem n).1 (OneWay.mark_mem n).1,
    (min_le_left _ _).trans_lt (Dialogue.full_mem n).2⟩

theorem before (l : n.p ≤ switchNoise.p) : width n = Dialogue.fullRate n := by
  apply min_eq_left
  rcases l.eq_or_lt with h|h
  · rw [Noise.p_injective h,switch_eq]
  exact (rates_lt h).le

theorem after (h : switchNoise.p ≤ n.p) : width n = OneWay.mark n := by
  apply min_eq_right
  rcases h.eq_or_lt with l|l
  · rw [← Noise.p_injective l,switch_eq]
  exact (rates_gt l).le

theorem full (l : n.p ≤ switchNoise.p) : value n = Dialogue.fullPrice n := by
  rw [value,before l,Dialogue.fullPrice]

theorem single (h : switchNoise.p ≤ n.p) : value n = Interactive.price n 1 := by
  rw [value,after h,OneWay.after (order.1.le.trans h)]

theorem reply_gain (l : n.p < switchNoise.p) : Dialogue.fullPrice n < Interactive.price n 1 := by
  rw [OneWay.formula]
  exact lt_min (Dialogue.full_below n) (lt_of_not_ge fun e =>
    (rates_lt l).not_ge (Dialogue.full_forces n (Ioo_subset_Icc_self (OneWay.mark_mem n)) e))

theorem stop_gain (h : switchNoise.p < n.p) : Interactive.price n 1 < Dialogue.fullPrice n := by
  rw [OneWay.after (order.1.trans h).le,Dialogue.fullPrice]
  exact side_rises n ⟨(OneWay.mark_mem n).1.le,
    (rates_gt h).le.trans (Dialogue.full_mem n).2.le⟩
    (Ioo_subset_Icc_self (Dialogue.full_mem n)) (rates_gt h)

/-- The smaller width also gives the smaller price. This holds even
when the dual mark is off the increasing branch of the side cost. -/
theorem formula (n : Noise) :
    value n = min (Dialogue.fullPrice n) (Interactive.price n 1) := by
  rcases lt_trichotomy n.p switchNoise.p with l|e|h
  · rw [full l.le,min_eq_left (reply_gain l).le]
  · rw [← full e.le,← single e.ge,min_self]
  rw [single h.le,min_eq_right (stop_gain h).le]

theorem bit_bound (n : Noise) : value n < binEntropy n.p :=
  ((formula n).trans_le (min_le_left _ _)).trans_lt (Dialogue.full_below n)

theorem beats_plain (n : Noise) : value n < plain n := by
  apply lt_min (bit_bound n)
  exact ((formula n).trans_le (min_le_right _ _)).trans_lt
    ((OneWay.gain n).trans_eq (OneWay.silence n))

theorem stop_cost (k : q ∈ Icc (0 : ℝ) 1) :
    maxExcess (Dialogue.prices n q 0) = OneWay.cost n q := by
  rw [single_costs,maxExcess,max_eq_right (side_nn n k)]
  rfl

theorem full_lower (n : Noise) (k : q ∈ Icc (0 : ℝ) 1) :
    Dialogue.fullPrice n ≤ maxExcess (Dialogue.prices n q 1) := by
  by_contra! h
  obtain ⟨l,r⟩ := max_lt_iff.mp (max_lt_iff.mp h).1
  exact l.not_ge (Dialogue.full_le n (Dialogue.full_forces n k r.le))

/-- Lower bound for every choice of the mask, alphabets, public
turns, extension and decodable private records. -/
theorem lower {z} (h : z ∈ attainable n) : value n ≤ maxExcess z := by
  obtain ⟨q,k,r,a,m⟩ := reduce h
  rw [formula]
  refine le_trans ?_ (maxExcess_mono m)
  rcases a with rfl|rfl
  · rw [stop_cost k]
    exact (min_le_right _ _).trans (OneWay.upper n k)
  exact (min_le_left _ _).trans (full_lower n k)

/-- Both corners of the tie, expressed as actual vectors. -/
theorem full_vector (l : n.p ≤ switchNoise.p) :
    Dialogue.prices n (width n) 1 = (value n,value n,0) := by
  rw [reply_costs,before l,full l,← Dialogue.full_eq]
  rfl

theorem single_vector (h : switchNoise.p ≤ n.p) :
    Dialogue.prices n (width n) 0 = (0,value n,value n) := by
  rw [single_costs,value,after h,OneWay.marked]

theorem width_unit_mem (n : Noise) : width n ∈ Icc (0 : ℝ) 1 :=
  ⟨(width_mem n).1.le,(width_mem n).2.le.trans (by norm_num)⟩

theorem nonneg (n : Noise) : 0 ≤ value n := side_nn n (width_unit_mem n)

theorem minimum (n : Noise) : IsLeast (maxExcess '' attainable n) (value n) := by
  have k := width_unit_mem n
  refine ⟨?_,?_⟩
  · rcases le_total n.p switchNoise.p with l|h
    · refine ⟨_,marks n k (.inr rfl),?_⟩
      simp [full_vector l,maxExcess,nonneg]
    refine ⟨_,marks n k (.inl rfl),?_⟩
    simp [single_vector h,maxExcess,nonneg]
  rintro _ ⟨_,a,rfl⟩
  exact lower a

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
