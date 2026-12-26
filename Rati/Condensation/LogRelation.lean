/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Transfer linear relations among logarithms of rationals to prime exponents

Clearing denominators and multiplying positive rationals suffices.
The rational coefficient attached to a logarithm need not be an integer.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.LogRelation
open Real Set

/-- A prime exponent, viewed as a rational to match the coefficients. -/
def ord (ℓ : ℕ) (q : ℚ) : ℚ := padicValRat ℓ q

/-- One common positive multiplier exhibits both values on a single base. -/
def Tracks (ℓ : ℕ) (x : ℝ) (a : ℚ) : Prop :=
  ∃ (n : ℕ) (q : ℚ), 0 < n ∧ 0 < q ∧ n * x = log (q : ℝ) ∧ n * a = ord ℓ q

namespace Tracks
variable {ℓ : ℕ} {x y : ℝ} {a b : ℚ}

theorem of_log (ℓ : ℕ) {q : ℚ} (h : 0 < q) : Tracks ℓ (log q) (ord ℓ q) :=
  ⟨1,q,one_pos,h,by simp,by simp⟩

variable [Fact ℓ.Prime]

theorem mul (h : Tracks ℓ x a) (c : ℚ) : Tracks ℓ (c * x) (c * a) := by
  obtain ⟨n,q,hn,hq,r,s⟩ := h
  refine ⟨n*c.den,q^c.num,Nat.mul_pos hn c.den_pos,zpow_pos hq _,?_,?_⟩
  · rw [Rat.cast_zpow,log_zpow,← r,Nat.cast_mul,Rat.cast_def]
    have h := c.den_pos
    field_simp
  rw [ord,padicValRat.zpow,Int.cast_mul,← ord,← s,Nat.cast_mul]
  conv_lhs => arg 2; arg 1; rw [← c.num_div_den]
  have h := c.den_pos
  field_simp

theorem add (h : Tracks ℓ x a) (k : Tracks ℓ y b) : Tracks ℓ (x+y) (a+b) := by
  obtain ⟨n,q,hn,hq,r,s⟩ := h
  obtain ⟨m,t,hm,ht,u,v⟩ := k
  refine ⟨n*m,q^m*t^n,Nat.mul_pos hn hm,by positivity,?_,?_⟩
  · push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,← r,← u]
    ring
  rw [ord,padicValRat.mul (by positivity) (by positivity),padicValRat.pow,padicValRat.pow]
  push_cast
  rw [← ord,← ord,← s,← v]
  ring

theorem sub (h : Tracks ℓ x a) (k : Tracks ℓ y b) : Tracks ℓ (x-y) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

/-- Every exact equality between such real sums gives a rational equality
of prime exponents, separately at every prime. -/
theorem eq (h : Tracks ℓ x a) (k : Tracks ℓ y b) (e : x = y) : a = b := by
  obtain ⟨n,q,hn,hq,r,s⟩ := h.sub k
  have t : log (q : ℝ) = log 1 := by rw [← r,e,sub_self,mul_zero,log_one]
  have i : (q : ℝ) = 1 := log_injOn_pos (show 0 < (q : ℝ) by exact_mod_cast hq)
    (show (0 : ℝ) < 1 by norm_num) t
  have yq : q = 1 := by exact_mod_cast i
  have z : (n : ℚ) * (a-b) = 0 := by simpa [ord,yq] using s
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by positivity))

end Tracks

/-- The image of the binary entropy under formal substitution of prime
exponents for logarithms. It need not be positive. -/
def binary (ℓ : ℕ) (p : ℚ) := -(p * ord ℓ p + (1-p) * ord ℓ (1-p))

theorem tracks_binary (ℓ : ℕ) [Fact ℓ.Prime] {p : ℚ} (h : p ∈ Ioo (0 : ℚ) 1) :
    Tracks ℓ (binEntropy p) (binary ℓ p) := by
  have b := ((Tracks.of_log ℓ h.1).mul p).add
    ((Tracks.of_log ℓ (sub_pos.mpr h.2)).mul (1-p))
  have a := b.mul (-1)
  simp only [Rat.cast_neg,Rat.cast_sub,Rat.cast_one,neg_one_mul] at a
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  simp only [neg_mul,← neg_add]
  exact a

end Rati.Condensation.LogRelation
