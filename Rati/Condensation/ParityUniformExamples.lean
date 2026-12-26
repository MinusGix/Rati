/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformCut
import Rati.Condensation.ParityVetoExample

/-!
# Exact minimum sizes without searching finite encoders

Use logarithm bounds near one for the channel information. In the
largest example subtracting two rounded entropies would lose the
precision needed to distinguish neighboring integer sizes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Rati.Condensation.Bracket
namespace SizeCertificate

private def infoB (p : ℚ) :=
  add (Bracket.scale (1 - p) (directLog (2 * (1 - p))))
    (Bracket.scale p (directLog (2 * p)))

private def envelopeB (a : ℚ) := add ⟨a,a⟩ (atom a)

variable {n : Noise} {p a b : ℚ} {k : ℕ}

private theorem infoB_spec (eq : n.p = (p : ℝ)) : Holds (infoB p) (information n) := by
  have l : 0 < p := Rat.cast_pos.mp (eq ▸ n.pos)
  have u : 0 < 1 - p := Rat.cast_pos.mp (show (0 : ℝ) < ((1 - p : ℚ) : ℝ) by
    push_cast; rw [← eq]; linarith [n.small])
  have h := ((directLog_spec (show 0 < 2 * (1 - p) by positivity)).scale u.le).add
    ((directLog_spec (show 0 < 2 * p by positivity)).scale l.le)
  push_cast at h
  rw [info_eq,corr,eq,show 1 + (1 - 2 * (p : ℝ)) = 2 * (1 - p) by ring,
    show 1 - (1 - 2 * (p : ℝ)) = 2 * p by ring]
  convert h using 1
  · rfl
  ring

private theorem envelopeB_spec (ha : 0 < a) : Holds (envelopeB a) (envelope a) :=
  Holds.add (a := ⟨a,a⟩) ⟨le_rfl,le_rfl⟩ (atom_spec ha)

private theorem mono : StrictMonoOn envelope (Ioo (0:ℝ) 1) := by
  intro x hx y hy lt
  exact sub_pos.mp ((mul_pos (sub_pos.mpr lt) (neg_pos.mpr (log_neg hy.1 hy.2))).trans_le
    (envelope_gap hx.1 hy.1))

/-- The two endpoint tests use the same interval for the scale.
Compare rational quantities only after these enclosures are established. -/
private theorem certify (weak : corr n ≤ 1 / 32) (eq : n.p = (p : ℝ))
    (a b : ℚ) (ha : a ∈ Ioo (0 : ℚ) 1) (hb : b ∈ Ioo (0 : ℚ) 1)
    (left : (envelopeB a).hi < (infoB p).lo)
    (right : (infoB p).hi < (envelopeB b).lo)
    (pos : 0 < -(ln b).hi)
    (lower : (k : ℚ) ≤ 1 / (2 * b) - 3 / (-(ln b).hi))
    (upper : 1 / (2 * a) - 1 - 5 / (4 * (-(ln a).lo)) ≤ (k : ℚ)) :
    uniformSize n = k := by
  have am : (a : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by exact_mod_cast ha.1,by exact_mod_cast ha.2⟩
  have bm : (b : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2⟩
  have u := (envelopeB_spec ha.1).lt (infoB_spec eq) left
  have v := (infoB_spec eq).lt (envelopeB_spec hb.1) right
  rw [← scale_eq] at u v
  have x := (mono.lt_iff_lt am (scale_mem n)).mp u
  have y := (mono.lt_iff_lt (scale_mem n) bm).mp v
  have d : -((ln b).hi : ℝ) ≤ depth n :=
    neg_le_neg ((log_le_log (scale_mem n).1 y.le).trans (ln_spec hb.1).2)
  have e : depth n ≤ -((ln a).lo : ℝ) :=
    neg_le_neg ((ln_spec ha.1).1.trans (log_le_log am.1 x.le))
  have kl := Rat.cast_le (K := ℝ) |>.mpr lower
  have ku := Rat.cast_le (K := ℝ) |>.mpr upper
  push_cast at kl ku
  have kp : 0 < -((ln b).hi : ℝ) := by exact_mod_cast pos
  have lo : (k : ℝ) ≤ sizeCenter n - 3 / depth n :=
    kl.trans (sub_le_sub (one_div_le_one_div_of_le (by linarith only [(scale_mem n).1])
      (by linarith only [y])) (div_le_div_of_nonneg_left (by norm_num) kp d))
  have hi : vetoCut n ≤ k := by
    refine le_trans (sub_le_sub (sub_le_sub_right ?_ _) ?_) ku
    · apply one_div_le_one_div_of_le (by linarith only [am.1])
      linarith only [x]
    exact div_le_div_of_nonneg_left (by norm_num)
      (by linarith only [depth_pos n]) (by linarith only [e])
  obtain ⟨l,r⟩ := uniformSize_window weak
  have g : k < uniformSize n + 1 := by
    have z : (k : ℝ) < uniformSize n + (1 : ℝ) := by linarith only [l,lo]
    exact_mod_cast z
  exact (r.trans (Nat.ceil_le.mpr hi)).antisymm (by omega)

theorem at_484375 (hp : n.p = 0.484375) : uniformSize n = 11287 := by
  refine certify (p := 0.484375) (by norm_num [corr,hp]) (by norm_num [hp])
    (1 / (2 * 11287.34)) (1 / (2 * 11287.33)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem below (eq : n.p = (p : ℝ)) (b : ℚ) (hb : b ∈ Ioo (0 : ℚ) 1)
    (right : (infoB p).hi < (envelopeB b).lo) (pos : 0 < -(ln b).hi)
    (lo : (k : ℚ) < 1 / (2 * b) - 1 - 5 / (4 * (-(ln b).hi))) :
    k < ⌈vetoCut n⌉₊ := by
  have bm : (b : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2⟩
  have v := (infoB_spec eq).lt (envelopeB_spec hb.1) right
  rw [← scale_eq] at v
  have y := (mono.lt_iff_lt (scale_mem n) bm).mp v
  have d : -((ln b).hi : ℝ) ≤ depth n :=
    neg_le_neg ((log_le_log (scale_mem n).1 y.le).trans (ln_spec hb.1).2)
  have kp : 0 < -((ln b).hi : ℝ) := by exact_mod_cast pos
  have kl := Rat.cast_lt (K := ℝ) |>.mpr lo
  push_cast at kl
  rw [Nat.lt_ceil]
  refine kl.trans_le (sub_le_sub (sub_le_sub_right ?_ _) ?_)
  · apply one_div_le_one_div_of_le (by linarith only [(scale_mem n).1])
    linarith only [y]
  exact div_le_div_of_nonneg_left (by norm_num)
    (by linarith only [kp]) (by linarith only [d])

/-- The lower of the two candidates can occur. Here an explicit veto
beats the general sufficient bound by one whole value. -/
theorem at_4875 (hp : n.p = 0.4875) :
    uniformSize n = 18420 ∧ ⌈vetoCut n⌉₊ = 18421 := by
  have weak : corr n ≤ 1 / 32 := by norm_num [corr,hp]
  have low : 18420 < ⌈vetoCut n⌉₊ := by
    refine below (p := 0.4875) (by norm_num [hp])
      (1 / (2 * 18421.121)) ?_ ?_ ?_ ?_ <;> decide +kernel
  have h := (show Veto.Separates 0.4875 (1 / 18420) by decide +kernel).sound
  norm_num at h
  have ok : 18420 ∈ savingSizes n := by
    let U := Fin 18420
    let i : U := 0
    have m : (uniform U).mass (mark i) true = 1 / 18420 := by
      rw [mark_mass]
      simp [uniform,U]
    refine ⟨U,_,_,Fintype.card_fin _,saves _ _ weak m m ?_ ?_ ?_⟩ <;> norm_num [information,hp]
    · exact h.1
    · exact h.2.1
    exact h.2.2.1
  have u := (savingSizes_iff weak).mp ok
  have t := uniformSize_two weak
  omega

theorem at_49 (hp : n.p = 0.49) : uniformSize n = 30003 := by
  refine certify (p := 0.49) (by norm_num [corr,hp]) (by norm_num [hp])
    (1 / (2 * 30003.55)) (1 / (2 * 30003.54)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem at_492 (hp : n.p = 0.492) : uniformSize n = 48779 := by
  refine certify (p := 0.492) (by norm_num [corr,hp]) (by norm_num [hp])
    (1 / (2 * 48780.05)) (1 / (2 * 48780.04)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem at_499 (hp : n.p = 0.499) : uniformSize n = 4238195 := by
  refine certify (p := 0.499) (by norm_num [corr,hp]) (by norm_num [hp])
    (1 / (2 * 4238196.04)) (1 / (2 * 4238196.03)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem at_4999 (hp : n.p = 0.4999) : uniformSize n = 545247432 := by
  refine certify (p := 0.4999) (by norm_num [corr,hp]) (by norm_num [hp])
    (1 / (2 * 545247432.23)) (1 / (2 * 545247432.22)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem at_49999 (hp : n.p = 0.49999) : uniformSize n = 66535366627 := by
  refine certify (p := 0.49999) (by norm_num [corr,hp]) (by norm_num [hp])
    (1 / (2 * 66535366627.53)) (1 / (2 * 66535366627.52)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

end SizeCertificate

end Rati.Condensation.NoisyParity.Masks.Weak
