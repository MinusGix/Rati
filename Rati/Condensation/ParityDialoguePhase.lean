/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueSwitch

/-!
# Which of the two optimum formulas applies?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable (n : Noise) {q r : ℝ}

theorem full_iff : value n = fullPrice n ↔ n.p ≤ switchNoise.p := by
  constructor
  · exact fun h => le_of_not_gt fun g => (after g).ne h
  exact fun h => full_of_gap (le_of_not_gt fun g => h.not_gt ((gap_sign n).2.2.mp g))

theorem partial_iff : (∃ q r, Pin n q r) ↔ switchNoise.p ≤ n.p := by
  constructor
  · rintro ⟨q,r,h⟩
    exact le_of_not_gt fun low => h.gap_nonneg.not_gt (before low)
  intro ge
  rcases ge.eq_or_lt with e|g
  · rw [← Noise.p_injective e]
    exact ⟨_,_,switch_pin⟩
  exact pin_of_strict n (after g)

theorem phase (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    Priority.cost n.p q r = value n ↔
      (n.p ≤ switchNoise.p ∧ q = fullRate n ∧ r = 1) ∨
      (switchNoise.p ≤ n.p ∧ Pin n q r) := by
  rw [best_iff n hq hr,full_iff]
  have h : Pin n q r → switchNoise.p ≤ n.p := fun k => (partial_iff n).mp ⟨_,_,k⟩
  tauto

/-- At the switch the first rate is still unique. There are exactly
two second rates, with the same singleton prices and different joint costs. -/
theorem at_switch (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    Priority.cost switchNoise.p q r = value switchNoise ↔
      q = fullRate switchNoise ∧ (r = 1 ∨ r = short switchNoise) := by
  rw [phase switchNoise hq hr]
  have h : Pin switchNoise q r ↔ q = fullRate switchNoise ∧ r = short switchNoise := by
    refine ⟨fun h => h.unique switch_pin,?_⟩
    rintro ⟨rfl,rfl⟩
    exact switch_pin
  simp only [h,le_refl,true_and,and_or_left]

/-- In the partial case the information in the transcript about
either report is exactly the information between the reports. The
price of a full reply excludes roots on the wrong side of the budget. -/
theorem pin_iff_info (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Pin n q r ↔ side n.p q ≤ Priority.left n.p q 1 ∧
      entropy n.p q r - side n.p q = log 2 - binEntropy n.p ∧
      entropy n.p q r - Priority.left n.p q r = log 2 - binEntropy n.p := by
  constructor
  · intro h
    have k := h.residual
    rw [joint,h.equal] at k
    rw [h.equal]
    exact ⟨h.full,by linarith only [k],by linarith only [k]⟩
  rintro ⟨h,a,b⟩
  exact ⟨hq,hr,by linarith only [a,b],by unfold joint; linarith only [b],h⟩

theorem tight (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (e : Priority.cost n.p q r = value n) :
    side n.p q = value n ∧ Priority.left n.p q r = value n := by
  rcases (best_iff n hq hr).mp e with ⟨rfl,rfl,h⟩|h
  · exact ⟨h.symm,(full_eq n).symm.trans h.symm⟩
  exact ⟨h.value_eq.symm,h.equal.trans h.value_eq.symm⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
