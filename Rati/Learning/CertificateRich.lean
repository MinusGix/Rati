/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateProfile

/-!
# Sharp leading error with at least three labels

Write q for the largest probability of missing one label
possible on false. If nq is below a half, the best uniform
square error is within an explicit factor tending to one
of 1/(4n(1-nq)), uniformly in the alphabet and floor.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

open CountSimulation
variable {Y : Type*} [Fintype Y] {d r q : ℝ} {m n : ℕ}

def ratio (n : ℕ) := (1 + 1/√n)^2

def factor (n : ℕ) := ratio n * (1 + 8/√n)

theorem ratio_eq (hn : 0 < n) : (n:ℝ) * ratio n = (1 + √n)^2 := by
  unfold ratio
  have he := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  rw [show (n:ℝ) * (1 + 1/√n)^2 = (√(n:ℝ))^2 * (1 + 1/√n)^2 by rw [he],
    ← mul_pow,mul_add,mul_one,mul_one_div_cancel (by positivity),add_comm]

theorem rich_upper (Y : Type*) [Fintype Y] (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hn : 0 < n) (hs : n * (1 - d) ^ m < 1 / 2) :
    Achievable Y d m n (peak (n*(1-d)^m) / n) := by
  have hq : 0 ≤ (1-d)^m := pow_nonneg (by linarith only [hd.2]) _
  have hm : 0 < m := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero,mul_one] at hs
    linarith only [hs,show (1:ℝ) ≤ n by exact_mod_cast hn]
  refine ⟨empirical 1,fun K h => ?_⟩
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (raw_upper K h hm hn).trans
    (below ⟨mul_nonneg (Nat.cast_nonneg _) hq,hs⟩ _)

theorem cost_bound (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (h : risk d m ≤ r) :
    (1-d)^m ≤ 4*r := by
  have hu : 0 ≤ 1-d := by linarith only [hd.2]
  have hq : (1-d)^m ≤ 1 := pow_le_one₀ hu (sub_le_self 1 hd.1.le)
  have hw : 1/2 ≤ weight d m :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [sqrt_le_one.mpr hq])
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw 2)
    (pow_nonneg hu m)
  rw [balanced (by linarith only [hd.2])] at hl
  linarith only [hl,h]

theorem inflate (hn : 0 < n) (hq : 0 ≤ q) (hr : q ≤ 4 * r) (hs : n * q < 1 / 2) :
    r + 4*q*√r ≤ r * (1 + 8/√n) := by
  have hp : 0 < √(n:ℝ) := by positivity
  have h₀ : 0 ≤ r := by linarith only [hq,hr]
  have hh : √(n:ℝ)*√q ≤ 1 := by
    rw [← sqrt_mul (Nat.cast_nonneg _),sqrt_le_one]
    linarith only [hs]
  have hu : √q ≤ 2*√r := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 2),← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt (by norm_num; exact hr)
  have ht : 4*q*√r*√n ≤ r*8 := by
    calc
      _ = 4 * (√(n:ℝ)*√q) * (√q*√r) := by
        rw [show 4 * (√(n:ℝ)*√q) * (√q*√r) =
          4*(√q)^2*√r*√n by ring,sq_sqrt hq]
      _ ≤ 4 * 1 * ((2*√r)*√r) := by gcongr
      _ = r*8 := by rw [mul_assoc 2,← sq,sq_sqrt h₀]; ring
  rw [mul_add,mul_one,← mul_div_assoc]
  exact add_le_add_right ((le_div_iff₀ hp).mpr ht) _

theorem rich_lower (hY : 3 ≤ Fintype.card Y) (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hn : 0 < n) (hs : n * (1 - d) ^ m < 1 / 2) (h : Achievable Y d m n r) :
    peak (n*(1-d)^m) / n ≤ factor n * r := by
  have hu : 0 ≤ 1-d := by linarith only [hd.2]
  let q := (1-d)^m
  have hq := pow_nonneg hu m
  have ht : n*q ∈ Ico (0:ℝ) (1/2) := ⟨mul_nonneg (Nat.cast_nonneg _) hq,hs⟩
  obtain ⟨g,hg⟩ := reduction hY hd h
  obtain ⟨Q,hQ⟩ := CoinRisk.tangent_lower g hn (center_mem ht)
  have hi := (above ht (Q true)).trans (add_le_add_left hQ _)
  have he := hg Q
  have hr : risk d m ≤ r := by
    let _ : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨f,hf⟩ := h
    exact (max_le_iff.mp (both_lower hd hn f hf)).1
  have hb := he.trans (inflate hn hq (cost_bound hd hr) hs)
  have hm : (n:ℝ) ≤ (1+√n)^2 := by
    nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),Real.sqrt_nonneg (n:ℝ)]
  have hh := mul_le_mul_of_nonneg_right hm (mul_nonneg hq (sq_nonneg (1-Q true)))
  have hc := mul_le_mul_of_nonneg_left hb (sq_nonneg (1+√(n:ℝ)))
  rw [div_le_iff₀ (by positivity),factor,show ratio n * (1 + 8/√n) * r * n =
    ((n:ℝ)*ratio n) * (r*(1 + 8/√n)) by ring,ratio_eq hn]
  unfold q at hi
  linarith only [hi,hh,hc]

end Rati.Learning.SampleConversion.BinarySource.Calibration
