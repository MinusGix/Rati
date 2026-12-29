/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicRecovery
import Rati.Learning.TwoStateBinaryBand

/-!
# Sharp transfer at the source prior

When the target has two outputs, two actions witness the largest
possible benefit even if the rival has arbitrarily many outputs.
This permits a sharper estimate at the source prior.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning
open Channel TwoState Rati.Math

variable (n : Noise) {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]
    (G : Channel Bool Y ℝ) (H : Channel Bool Z ℝ) {ε : ℝ}

/-- The converse of the reduction from binary decisions to two
Bayes risks. The weight is the scale required at that prior. -/
theorem binary_of_risk (h : 0 ≤ ε)
    (b : Tent.Bound (room n) (span n) ε (risk G (span n)) (risk H (span n))) :
    ε ∈ upperBounds (binarySet n G H) := by
  apply (binary_iff n (available n G) (available n H)).mpr
  intro w f
  rw [diagonal_readout,diagonal_readout]
  have l : 0 < 1 / 2 - n.p := sub_pos.mpr n.small
  have r : 1 / 2 < 1 - n.p := by linarith only [n.small]
  apply (binary_curve_iff _ _ (TwoState.positive l r f)).mpr
  refine ⟨h,fun t v => ?_⟩
  rcases le_or_gt (diff n G H t) 0 with z|z
  · exact z.trans (mul_nonneg (factor_pos (TwoState.positive l r f) v).le h)
  have m := mass_pos n
  have c := mul_le_mul_of_nonneg_left (cost_le l r f v) m.le
  have u : Tent.weight (room n) (span n) (shift n t) ≤ (1 - n.p) * TwoState.factor w t := by
    rw [shift_weight]
    unfold TwoState.cost at c
    rw [mul_max_of_nonneg _ _ m.le,mul_max_of_nonneg _ _ m.le,
      mul_one_div,div_self m.ne',show 1 - n.p - (1 / 2 - n.p) = 1 / 2 by ring,
      max_comm ((1 - n.p) * (t / _)),
      show (1 - n.p) * ((1 - t) / (1 / 2)) = 2 * (1 - n.p) * (1 - t) by ring,
      show (1 - n.p) * (t / (1 / 2)) = 2 * (1 - n.p) * t by ring] at c
    exact c
  apply le_of_mul_le_mul_left _ m
  rw [← mul_assoc (1 - n.p),scaled_diff]
  exact (b _ (informative n G H z)).trans (mul_le_mul_of_nonneg_right u h)

omit [Nonempty Y] in
theorem gains_vs_bit {K : Channel (Bool × Bool) Y ℝ}
    (b : ε ∈ upperBounds (values n Bool K (bitChannel n))) :
    ε ∈ upperBounds (K.gains (bitChannel n) (prior n).prob) := by
  have p : ∀ w ∈ ({(prior n).prob} : Set (Bool × Bool → ℝ)), ∀ x, 0 ≤ w x := by
    simpa using (prior n).nonneg
  rw [← fixed_iff _ (prior n).nonneg]
  have v : K.SimulatesOn (bitChannel n) {(prior n).prob} ε := by
    apply (optimumOn_iff (convex_singleton _) p).mpr
    intro u f
    exact sub_le_iff_le_add'.mp (b ((weighted_values n Bool _).mpr ⟨u,f,rfl⟩))
  simpa [SimulatesOn] using v

/-- Largest source-prior advantage consistent with a given shortfall. -/
def priorCeiling (g : ℝ) :=
  ceiling n g / max 1 (1 + 2 * (room n - ceiling n g))

theorem source_transfer {K : Channel (Bool × Bool) Y ℝ} (k : Available n K) (i : Bool) :
    priorCeiling n (shortfall n i K) ∈ upperBounds (K.gains (bitChannel n) (prior n).prob) := by
  obtain ⟨G,rfl⟩ := (attainable_iff_bit n _).mp k
  apply gains_vs_bit
  rw [shortfall_eq]
  have F := risk_profile G (span n)
  have p := span_pos n
  have a : 2 * (span n - room n) ≤ 1 := by unfold span room; linarith only [n.pos]
  have e : 0 ≤ priorCeiling n (risk G (span n) (span n / 2)) :=
    div_nonneg (Tent.meeting_mem p (F.middle p)).1
      (zero_le_one.trans (le_max_left _ _))
  suffices b : Tent.Bound (room n) (span n) (priorCeiling n (risk G (span n) (span n / 2)))
      (risk G (span n)) (risk Channel.id (span n)) by
    simpa only [binarySet,id_comp] using binary_of_risk n G Channel.id e b
  intro x v
  rw [risk_id v,sub_zero,priorCeiling,← mul_div_assoc,
    le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))]
  exact F.weighted_recovery p v a

theorem binary_at {x : ℝ} (v : x ∈ Icc 0 (span n)) :
    (risk G (span n) x - risk H (span n) x) / Tent.weight (room n) (span n) x ∈
      binarySet n G H := by
  obtain ⟨t,z,rfl⟩ := shift_range n v
  let c := Tent.weight (room n) (span n) (shift n t)
  have r : max (2 * (1 - n.p) * (1 - t)) (2 * (1 - n.p) * t) ≤ c := by
    rw [show c = _ from shift_weight n t]
    exact le_max_right _ _
  have u := scaled n (available n G) (available n H) z (show 1 ≤ c from le_max_left _ _)
    ((le_max_right _ _).trans r) ((le_max_left _ _).trans r)
  rw [diagonal_readout,diagonal_readout] at u
  rwa [← scaled_diff]

/-- With the same prediction error, symmetric mistakes attain the
lower endpoint and one-sided mistakes attain the upper endpoint.
Both extremal advantages are witnessed by two actions. -/
theorem source_endpoints {g : ℝ} (h : g ∈ Icc 0 (span n / 2)) :
    ∃ K L : Channel (Bool × Bool) Bool ℝ,
      Available n K ∧ Available n L ∧
      (∀ i, shortfall n i K = g ∧ shortfall n i L = g) ∧
      IsGreatest (K.gains (bitChannel n) (prior n).prob) g ∧
      IsGreatest (L.gains (bitChannel n) (prior n).prob) (priorCeiling n g) ∧
      priorCeiling n g ∈ values n Bool L (bitChannel n) := by
  have p := span_pos n
  let F := symmetric _ (single_rate p h)
  let J := oneSided _ (double_rate p h)
  have d (i : Bool) : shortfall n i (F.comp (bitChannel n)) = g ∧
      shortfall n i (J.comp (bitChannel n)) = g := by
    rw [shortfall_eq,shortfall_eq]
    exact ⟨symmetric_middle p h,oneSided_middle p h⟩
  have m := (Tent.meeting_mem p h).2
  have b := binary_at n J Channel.id (meeting_range p h)
  have a : 1 + 2 * (room n - (span n - Tent.meeting (span n) g)) ≤
      1 + 2 * (room n - Tent.meeting (span n) g) := by linarith only [m]
  rw [risk_id (meeting_range p h),sub_zero,show risk J _ _ = _ from oneSided_meeting p h,
    Tent.weight,max_eq_left a,binarySet,id_comp] at b
  refine ⟨_,_,available n F,available n J,d,⟨?_,?_⟩,⟨subset n _ b,?_⟩,b⟩
  · apply subset n Bool
    refine ⟨predict false,predict_unit false,?_⟩
    have c := (d false).1
    have e := shortfall_bit n false
    unfold shortfall at c e
    linarith only [c,e]
  · have c := upper n (available n F) (bit_available n)
    rwa [recovery_eq,show span n * F.deficiency Channel.id = _ from symmetric_recovery p h] at c
  have c := source_transfer n (available n J) false
  rwa [(d false).2] at c

end Rati.Condensation.NoisyParity.Words.Public
