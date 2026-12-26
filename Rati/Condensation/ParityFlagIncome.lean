/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSolved

/-!
# A strict test with a uniform rebate

Take the same rebate in the two orientations and no allowance for
variation. In this test the silent kink p is at or below 1 − c. The
per-row lower bound R and the two credits are all multiplied by the
marked mass. The overlap area is a separate coordinate, affine when
either width alone changes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

/-- Agreement entropy available for the rebate at a given opposite width. -/
structure Capacity (p r τ y : ℝ) : Prop where
  cap : 2 * (1 - p) * y ≤ 1
  chord : y * τ ≤ r * binEntropy (2 * (1 - p) * y)

/-- Endpoints of the three ranges of the silent probability w. At
w = 1 − c the two possible reply bounds coincide. -/
structure Income (p θ c r τ : ℝ) (X : Bid) (area R : ℝ) : Prop where
  pos : 0 < X.mass
  order : X.on ≤ X.off
  full : R ≤ p * X.off + (1 - p) * X.on
  kink : R ≤ X.mass * dominant r p + (1 - p) * X.on
  cap : R ≤ X.mass * dominant r (1 - c) + c * X.on
  all : R + area * τ ≤ X.mass * packed r c 0 + (p * X.off + (1 - p) * X.on)
  part : R + area * τ ≤ X.mass * packed r c p + (1 - p) * X.on
  edge : R + area * τ ≤ X.mass * binary r (1 - c) + c * X.on
  last : R + area * τ ≤ X.mass * binary r (1 - θ) + θ * X.on

variable {p q θ c r τ y R S u v : ℝ} {X : Bid} {A : Tariff}

private theorem unscale {k w z : ℝ} (h : 0 < X.mass)
    (e : R + X.mass * y * τ ≤ X.mass * z + (k * X.off + w * X.on)) :
    R / X.mass + y*τ ≤ z + (k*(X.off/X.mass) + w*(X.on/X.mass)) := by
  field_simp
  linarith only [e]

theorem Income.rebate (h : Income p θ c A.rate τ X (X.mass * y) R)
    (hp : p ∈ Icc (0 : ℝ) (1 - c)) (ht : θ ≤ c) (hc : 0 ≤ c) (hr : 0 ≤ A.rate) (t : 0 ≤ τ)
    (ch : Capacity p A.rate τ y) : Rebate p θ c y τ 0 (X.side A R) := by
  have l : remaining p (X.off/X.mass) (X.on/X.mass) 0 =
      p*(X.off/X.mass) + (1-p)*(X.on/X.mass) := by
    rw [remaining,sub_zero,sub_zero,max_eq_left hp.1]
    ring
  have k : remaining p (X.off/X.mass) (X.on/X.mass) p = (1-p)*(X.on/X.mass) := by
    simp [remaining]
  have m : remaining p (X.off/X.mass) (X.on/X.mass) (1-c) = c*(X.on/X.mass) := by
    rw [remaining,max_eq_right (sub_nonpos.mpr hp.2),sub_sub_cancel,zero_mul,add_zero]
  have e : remaining p (X.off/X.mass) (X.on/X.mass) (1-θ) = θ*(X.on/X.mass) := by
    rw [remaining,max_eq_right (by linarith only [hp.2,ht] : p-(1-θ) ≤ 0),
      sub_sub_cancel,zero_mul,add_zero]
  have eq : packed A.rate c (1-c) = binary A.rate (1-c) := by
    rw [packed,binary,binEntropy_eq_negMulLog_add_negMulLog_one_sub,sub_self,
      negMulLog_zero,add_zero,sub_sub_cancel]
  have g : dominant A.rate 0 = 0 := by simp [dominant]
  have pay := unscale h.pos h.all
  have pat := unscale (X := X) (k := 0) (w := 1-p) (y := y) (z := packed A.rate c p)
    (R := R) (τ := τ) h.pos (by simpa using h.part)
  have ed := unscale (X := X) (k := 0) (w := c) (y := y) (z := binary A.rate (1-c))
    (R := R) (τ := τ) h.pos (by simpa using h.edge)
  have endp := unscale (X := X) (k := 0) (w := θ) (y := y) (z := binary A.rate (1-θ))
    (R := R) (τ := τ) h.pos (by simpa using h.last)
  simp only [zero_mul,zero_add] at pat ed endp
  refine ⟨div_le_div_of_nonneg_right h.order h.pos.le,ch.cap,ch.chord,?_,by simpa using t,
    ⟨?_,?_,fun _ => ?_⟩,⟨?_,?_,fun _ => ?_⟩,⟨?_,?_,?_⟩⟩
  · change 2*0 ≤ A.rate * (2*(1-p))
    rw [mul_zero]
    exact mul_nonneg hr (mul_nonneg zero_le_two (sub_nonneg.mpr
      (by linarith only [hp.2,hc] : p ≤ 1)))
  all_goals simp only [Bid.side,l,k,m,e,g,eq,zero_add]
  · field_simp [h.pos]
    linarith only [h.full]
  · field_simp [h.pos]
    rw [mul_add,mul_div_cancel₀ _ h.pos.ne']
    exact h.cap
  · field_simp [h.pos]
    rw [mul_add,mul_div_cancel₀ _ h.pos.ne']
    exact h.kink
  · exact pay
  · exact ed
  · exact pat
  · exact ed
  · exact endp
  intro i
  rw [le_antisymm hp.2 i.1,sub_sub_cancel]
  exact ed

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
