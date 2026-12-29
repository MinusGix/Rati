/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateTwo

/-!
# A calibration formula uniform in the number of labels

For every pair of sample sizes the stated error is achievable
and at most a known factor above the optimum. The factor tends
to one uniformly in the mass floor, negative count and alphabet.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {Y : Type*} [Fintype Y] [Nontrivial Y] {d r : ℝ} {m n : ℕ}

def minimax (Y : Type*) [Fintype Y] (d : ℝ) (m n : ℕ) :=
  sInf {r : ℝ | Achievable Y d m n r}

def formula (k : ℕ) (d : ℝ) (m n : ℕ) :=
  let q := (1-d)^m
  if n*q < 1/2 then
    if k = 2 then max q (1/(4*n)) else peak (n*q) / n
  else risk d m

theorem ratio_one (n : ℕ) : 1 ≤ ratio n :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem factor_le (n : ℕ) : ratio n ≤ factor n :=
  le_mul_of_one_le_right (zero_le_one.trans (ratio_one n)) (le_add_of_nonneg_right (by positivity))

theorem factor_one (n : ℕ) : 1 ≤ factor n := (ratio_one n).trans (factor_le n)

theorem factor_limit : Tendsto factor atTop (𝓝 1) := by
  have hh : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  unfold factor ratio
  simpa using (((hh.const_div_atTop 1).const_add 1).pow 2).mul
    ((hh.const_div_atTop 8).const_add 1)

theorem formula_upper (Y : Type*) [Fintype Y] [Nontrivial Y]
    (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (hn : 0 < n) (m : ℕ) :
    Achievable Y d m n (formula (Fintype.card Y) d m n) := by
  unfold formula
  dsimp only
  split
  · rename_i hs
    split
    · rename_i hY
      have hm : 0 < m := by
        by_contra! he
        rw [Nat.eq_zero_of_le_zero he,pow_zero,mul_one] at hs
        linarith only [hs,show (1:ℝ) ≤ n by exact_mod_cast hn]
      exact two_upper hY hd hm hn
    exact rich_upper Y hd hn hs
  rename_i hs
  have ht : 1/(n:ℝ) ≤ 2*(1-d)^m := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [le_of_not_gt hs])
  exact (plateau_sharp Y hd hn ht).1

theorem price_bound (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (hn : 0 < n)
    (h : Achievable Y d m n r) :
    0 < r ∧ risk d m ≤ r := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨hr,hc⟩ := max_le_iff.mp (both_lower hd hn f hf)
  exact ⟨lt_of_lt_of_le (by unfold CoinRisk.price; positivity) hc,hr⟩

theorem formula_lower (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (hn : 0 < n)
    (h : Achievable Y d m n r) :
    formula (Fintype.card Y) d m n ≤ factor n * r := by
  have hp := price_bound hd hn h
  unfold formula
  dsimp only
  split
  · rename_i hs
    split
    · exact (two_lower hd hn hs h).trans (mul_le_mul_of_nonneg_right (factor_le n) hp.1.le)
    have hY : 1 < Fintype.card Y := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial Y›
    exact rich_lower (by omega) hd hn hs h
  exact hp.2.trans (le_mul_of_one_le_left hp.1.le (factor_one n))

theorem bounds (Y : Type*) [Fintype Y] [Nontrivial Y]
    (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (hn : 0 < n) (m : ℕ) :
    formula (Fintype.card Y) d m n / factor n ≤ minimax Y d m n ∧
      minimax Y d m n ≤ formula (Fintype.card Y) d m n := by
  have hu := formula_upper Y hd hn m
  have hp : 0 < factor n := zero_lt_one.trans_le (factor_one n)
  exact ⟨le_csInf ⟨_,hu⟩ fun r hr =>
    (div_le_iff₀' hp).mpr (formula_lower hd hn (show Achievable Y d m n r from hr)),
    csInf_le ⟨0,fun _ hr => (price_bound hd hn (show Achievable Y d m n _ from hr)).1.le⟩ hu⟩

/-- Both sample sizes, the floor and even the alphabet can
vary. Only the size of the true-input sample has to diverge. -/
theorem uniform (A : ℕ → Type*) [∀ i, Fintype (A i)] [∀ i, Nontrivial (A i)]
    (d : ℕ → ℝ) (M N : ℕ → ℕ) (hd : ∀ i, d i ∈ Ioc (0 : ℝ) (1 / 2))
    (hn : Tendsto N atTop atTop) :
    Tendsto (fun i => minimax (A i) (d i) (M i) (N i) /
      formula (Fintype.card (A i)) (d i) (M i) (N i)) atTop (𝓝 1) := by
  have hl : Tendsto (fun i => 1 / factor (N i)) atTop (𝓝 1) := by
    simpa using (factor_limit.comp hn).inv₀ (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    have hp := (price_bound (hd i) hi (formula_upper (A i) (hd i) hi (M i))).1
    rw [le_div_iff₀ hp,one_div,inv_mul_eq_div]
    exact (bounds (A i) (hd i) hi (M i)).1
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp := (price_bound (hd i) hi (formula_upper (A i) (hd i) hi (M i))).1
  exact (div_le_one hp).mpr (bounds (A i) (hd i) hi (M i)).2

end Rati.Learning.SampleConversion.BinarySource.Calibration
