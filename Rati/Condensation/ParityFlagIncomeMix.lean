/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagIncome

/-!
# Interpolation of the uniform rebate tests

For fixed noise all income comparisons are affine in the scaled bid,
the overlap area and the reported income. At fixed widths only the
moving kink needs concavity. The capacity test is a binary entropy
chord in either coordinate.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

variable {X W : Bid} {p q θ c r τ y v R S u w s t : ℝ}

theorem Capacity.mix (m : Mix s t) (hp : p ≤ 1) (hy : 0 ≤ y) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (a : Capacity p r τ y) (b : Capacity p r τ v) :
    Capacity p r τ (s * y + t * v) := by
  have k := mul_nonneg zero_le_two (sub_nonneg.mpr hp)
  have e := strictConcave_binEntropy.concaveOn.2 ⟨mul_nonneg k hy,a.cap⟩
    ⟨mul_nonneg k hv,b.cap⟩ m.fst m.snd m.sum
  simp only [smul_eq_mul] at e
  rw [show s * (2*(1-p)*y)+t*(2*(1-p)*v) = 2*(1-p)*(s*y+t*v) by ring] at e
  exact ⟨by linarith only [m.mono a.cap b.cap,m.sum],
    by linarith only [m.mono a.chord b.chord,mul_le_mul_of_nonneg_left e hr]⟩

theorem Capacity.noise (m : Mix s t) (hp : p ≤ 1) (hq : q ≤ 1) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (a : Capacity p r τ y) (b : Capacity q r τ y) :
    Capacity (s * p + t * q) r τ y := by
  have e := strictConcave_binEntropy.concaveOn.2
    ⟨mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hp)) hy,a.cap⟩
    ⟨mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hq)) hy,b.cap⟩ m.fst m.snd m.sum
  simp only [smul_eq_mul] at e
  have j : s*(2*(1-p)*y)+t*(2*(1-q)*y) = 2*(1-(s*p+t*q))*y := by
    linarith only [m.same y]
  rw [j] at e
  refine ⟨by rw [← j]; exact (m.mono a.cap b.cap).trans_eq (m.same _),?_⟩
  linarith only [m.mono a.chord b.chord,m.same (y*τ),mul_le_mul_of_nonneg_left e hr]

theorem Income.mix (m : Mix s t) (a : Income p θ c r τ X u R) (b : Income p θ c r τ W w S) :
    Income p θ c r τ (mix s t X W) (s*u+t*w) (s*R+t*S) := by
  constructor <;> simp only [FlagBound.mix]
  · simpa using m.strict a.pos b.pos
  · exact m.mono a.order b.order
  · linarith only [m.mono a.full b.full]
  · linarith only [m.mono a.kink b.kink]
  · linarith only [m.mono a.cap b.cap]
  · linarith only [m.mono a.all b.all]
  · linarith only [m.mono a.part b.part]
  · linarith only [m.mono a.edge b.edge]
  linarith only [m.mono a.last b.last]

theorem Income.noise (m : Mix s t) (hp : p ∈ Icc (0 : ℝ) (1 - c))
    (hq : q ∈ Icc (0 : ℝ) (1 - c)) (hr : 0 ≤ r)
    (a : Income p θ c r τ X u R) (b : Income q θ c r τ X u S) :
    Income (s*p+t*q) θ c r τ X u (s*R+t*S) := by
  have d := (dominant_concave hr).2 hp hq m.fst m.snd m.sum
  have k := (packed_concave hr).2 hp hq m.fst m.snd m.sum
  simp only [smul_eq_mul] at d k
  refine ⟨a.pos,a.order,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [m.mono a.full b.full,m.same X.on]
  · linarith only [m.mono a.kink b.kink,m.same X.on,mul_le_mul_of_nonneg_left d a.pos.le]
  · exact (m.mono a.cap b.cap).trans_eq (m.same _)
  · linarith only [m.mono a.all b.all,m.same X.on,m.same (u*τ),m.same (X.mass*packed r c 0)]
  · linarith only [m.mono a.part b.part,m.same X.on,m.same (u*τ),
      mul_le_mul_of_nonneg_left k a.pos.le]
  · linarith only [m.mono a.edge b.edge,m.same (u*τ),
      m.same (X.mass*binary r (1-c) + c*X.on)]
  linarith only [m.mono a.last b.last,m.same (u*τ),
    m.same (X.mass*binary r (1-θ) + θ*X.on)]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
