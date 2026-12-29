/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateLimit
import Rati.Math.TentRecovery

/-!
# A sharp recovery guarantee from one fair guessing task

All binary experiments with a prescribed fair Bayes error lie
between a symmetric flip and a one-sided flip in their worst
loss against perfect information. A single binary output suffices
at either end. Use r for the total mass of the prior.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y : Type*} [Fintype Y] (K : Channel Bool Y ℝ) {r g x : ℝ}

theorem risk_id (v : x ∈ Icc 0 r) : risk Channel.id r x = 0 := by
  simp [risk,Channel.id,v.1,sub_nonneg.mpr v.2]

theorem risk_scaled (p : 0 < r) {t : ℝ} (v : t ∈ Icc 0 1) :
    r * gap K Channel.id t = risk K r (r * t) := by
  rw [gap_eq_risk,risk_id v,sub_zero,risk_eq,risk_eq,mul_sub,
    ← gain_scale _ _ _ _ p.le,mul_sub,mul_one]

theorem risk_le_recovery (p : 0 < r) (v : x ∈ Icc 0 r) :
    risk K r x ≤ r * K.deficiency Channel.id := by
  have t : x / r ∈ Icc 0 1 := ⟨div_nonneg v.1 p.le,(div_le_one p).mpr v.2⟩
  have a := mul_le_mul_of_nonneg_left (gap_le_deficiency K Channel.id t) p.le
  rwa [risk_scaled K p t,mul_div_cancel₀ _ p.ne'] at a

theorem recovery_le (p : 0 < r) (h : 0 ≤ g) (u : ∀ x ∈ Icc 0 r, risk K r x ≤ g) :
    r * K.deficiency Channel.id ≤ g := by
  rw [mul_comm,← le_div_iff₀ p]
  apply deficiency_le K Channel.id (div_nonneg h p.le)
  intro t v
  rw [le_div_iff₀ p,mul_comm,risk_scaled K p v]
  exact u _ ⟨mul_nonneg p.le v.1,mul_le_of_le_one_right p.le v.2⟩

/-- The loss on every bounded decision and every prior follows
from a single test at the midpoint. -/
theorem recovery (p : 0 < r) :
    r * K.deficiency Channel.id ∈
      Icc (risk K r (r / 2)) (Tent.meeting r (risk K r (r / 2))) := by
  have F := risk_profile K r
  exact ⟨risk_le_recovery K p ⟨by linarith only [p],by linarith only [p]⟩,
    recovery_le K p (Tent.meeting_mem p (F.middle p)).1 fun _ => F.recovery p⟩

/-- The worst readout sends false for either state with a fixed
probability. Otherwise it reports the state faithfully. -/
def oneSided (u : ℝ) (v : u ∈ Icc 0 1) : Channel Bool Bool ℝ :=
  ⟨fun i => ProbDist.mix u v.1 v.2 (ProbDist.dirac i) (ProbDist.dirac false)⟩

theorem risk_oneSided {u : ℝ} (v : u ∈ Icc 0 1) (h : x ∈ Icc 0 r) :
    risk (oneSided u v) r x = min x (u * (r - x)) := by
  have b := mul_nonneg (sub_nonneg.mpr v.2) (sub_nonneg.mpr h.2)
  simp [risk,oneSided,b]

variable (p : 0 < r) (h : g ∈ Icc 0 (r / 2))
include p h

theorem double_rate : 2 * g / r ∈ Icc 0 1 :=
  ⟨div_nonneg (mul_nonneg zero_le_two h.1) p.le,(div_le_one p).mpr (by linarith only [h.2])⟩

theorem oneSided_middle :
    risk (oneSided _ (double_rate p h)) r (r / 2) = g := by
  rw [risk_oneSided _ (show r / 2 ∈ Icc 0 r by constructor <;> linarith only [p]),
    show 2 * g / r * (r - r / 2) = g from by field_simp; ring,min_eq_right h.2]

theorem meeting_range : Tent.meeting r g ∈ Icc 0 r := by
  have v := Tent.meeting_mem p h
  exact ⟨v.1,by linarith only [p,v.2]⟩

theorem oneSided_meeting :
    risk (oneSided _ (double_rate p h)) r (Tent.meeting r g) = Tent.meeting r g := by
  rw [risk_oneSided _ (meeting_range p h),min_eq_left_iff,div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [Tent.meeting_eq p h.1]

theorem oneSided_recovery :
    r * (oneSided _ (double_rate p h)).deficiency Channel.id = Tent.meeting r g := by
  have b := (recovery (oneSided _ (double_rate p h)) p).2
  rw [oneSided_middle p h] at b
  exact b.antisymm ((oneSided_meeting p h).symm.trans_le
    (risk_le_recovery _ p (meeting_range p h)))

theorem single_rate : g / r ∈ Icc 0 (1 / 2 : ℝ) :=
  ⟨div_nonneg h.1 p.le,(div_le_iff₀ p).mpr (by linarith only [h.2])⟩

theorem symmetric_middle :
    risk (symmetric _ (single_rate p h)) r (r / 2) = g := by
  have b : g / r * (r / 2) = g / 2 := by field_simp
  have e : (1 - g / r) * (r / 2) = r / 2 - g / 2 := by linarith only [b]
  have l : g / 2 ≤ r / 2 - g / 2 := by linarith only [h.2]
  simp [risk,symmetric,show r - r / 2 = r / 2 by ring,b,e,min_eq_left l,min_eq_right l]

theorem symmetric_recovery :
    r * (symmetric _ (single_rate p h)).deficiency Channel.id = g := by
  have b := (recovery (symmetric _ (single_rate p h)) p).1
  rw [symmetric_middle p h] at b
  refine le_antisymm (recovery_le _ p h.1 fun x _ => ?_) b
  rw [risk,Fintype.sum_bool]
  refine (add_le_add (min_le_left _ _) (min_le_right _ _)).trans_eq ?_
  have v : g / r * x + g / r * (r - x) = g := by linarith only [div_mul_cancel₀ g p.ne']
  simpa [symmetric] using v

end Rati.Learning.Channel.TwoState
