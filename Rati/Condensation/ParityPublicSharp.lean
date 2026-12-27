/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicPremium

/-!
# A flip and an erasure attain the largest additive separation

The two noise levels usually differ. The flip breakpoint is
halfway from the informative edge to the prior band. The erasure
rate is chosen so both candidate binary tests tie.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState Rati.Math

variable (n : Noise) {u v : ℝ}

/-- The readouts attaining the maximum can be Blackwell ordered. -/
theorem ordered (hu : u ∈ Icc 0 (1 / 2 : ℝ)) (hv : v ∈ Icc 0 (1 / 2 : ℝ)) (h : v ≤ u) :
    (missing n hv).BlackwellDominates (noisy n hu) := by
  rcases h.eq_or_lt with rfl|d
  · exact simulate_noisy n hu
  have p : 0 < 1 - 2 * v := by linarith only [hu.2,d]
  let t := (u - v) / (1 - 2 * v)
  have b : t ∈ Icc 0 (1 / 2 : ℝ) :=
    ⟨div_nonneg (sub_nonneg.mpr h) p.le,(div_le_iff₀ p).mpr (by linarith only [hu.2])⟩
  have e : TwoState.crossover v t = u := by
    rw [TwoState.crossover,show (1 - 2 * v) * t = _ from mul_div_cancel₀ _ p.ne']
    ring
  apply (simulate_noisy n hv).trans
  refine ⟨symmetric t b,?_⟩
  rw [noisy,← comp_assoc,cascade]
  apply congrArg (fun K : Channel Bool Bool ℝ => K.comp (bitChannel n))
  ext i j
  simp [symmetric,e]

/-- Explicit equality case for positive room. Here v denotes
half the erasure probability. -/
theorem witness (h : 0 ≤ room n) :
    let u := room n / (2 * span n)
    let v := room n / (2 * (1 + 2 * room n))
    u ∈ Icc 0 (1 / 2 : ℝ) ∧ v ∈ Icc 0 (1 / 2 : ℝ) ∧ v ≤ u ∧
      advantage n u v - binaryValue n u v = bonus n := by
  intro s t
  have p := span_pos n
  have q : 0 < 1 + 2 * room n := by positivity
  have x : s ∈ Icc 0 (1 / 2 : ℝ) :=
    ⟨div_nonneg h (by positivity),(div_le_iff₀ (by positivity : 0 < 2 * span n)).mpr
      (by linarith only [room_le n,h])⟩
  have y : t ≤ s := by
    apply div_le_div_of_nonneg_left h (by positivity)
    unfold span
    linarith only [n.pos,h]
  have a : span n * s = room n / 2 := by unfold s; field_simp
  have b : (1 + 2 * room n) * t = room n / 2 := by unfold t; field_simp
  refine ⟨x,⟨div_nonneg h (by positivity),y.trans x.2⟩,y,?_⟩
  rw [value_cut n (by linarith only [a,h] : span n * s ≤ room n) (a.trans b.symm).le,
    advantage,charge,a,bonus,max_eq_right h,Tent.premium]
  unfold t
  have j : 0 < 1 + 2 * (room n - room n / 2) := by linarith only [h]
  field_simp
  ring

theorem witness_exists :
    ∃ u v, u ∈ Icc 0 (1 / 2 : ℝ) ∧ v ∈ Icc 0 (1 / 2 : ℝ) ∧ v ≤ u ∧
      advantage n u v - binaryValue n u v = bonus n := by
  rcases le_total 0 (room n) with h|h
  · exact ⟨_,_,witness n h⟩
  have z : (0 : ℝ) ∈ Icc 0 (1 / 2 : ℝ) := by norm_num
  exact ⟨0,0,z,z,le_rfl,by simp [equal_value n z,bonus,max_eq_left h,Tent.premium,advantage]⟩

/-- All attainable losses from allowing only two actions. -/
def losses :=
  {x : ℝ | ∃ (Y Z : Type) (_ : Fintype Y) (_ : Fintype Z) (_ : Nonempty Y) (_ : Nonempty Z)
    (K : Channel (Bool × Bool) Y ℝ) (L : Channel (Bool × Bool) Z ℝ),
    Available n K ∧ Available n L ∧ ∃ b d, IsGreatest (values n Bool K L) b ∧
      IsGreatest (K.gains L (prior n).prob) d ∧ x = d - b}

/-- The additive price of the third action, maximized over both
observations and their finite alphabets. -/
theorem sharp_bonus : IsGreatest (losses n) (bonus n) := by
  constructor
  · obtain ⟨u,v,a,b,_,g⟩ := witness_exists n
    exact ⟨Bool,Option Bool,_,_,inferInstance,inferInstance,_,_,noisy_available n a,
      missing_available n b,_,_,binary n a b,full n a b,g.symm⟩
  rintro _ ⟨Y,Z,_,_,_,_,K,L,k,l,r,d,b,g,rfl⟩
  exact sub_le_iff_le_add'.mpr (bound n k l b.2 g.1)

end Rati.Condensation.NoisyParity.Words.Public
