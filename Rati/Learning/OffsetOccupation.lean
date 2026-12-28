/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.HuberLocalGrid
import Rati.Learning.RootDrift
import Rati.Learning.LocallyRare

/-! # A moving level with a bounded intercept

Uniform local estimates for bands about a√t also control thinner
bands about a√t + b. Freeze the standardized center at the start
of the interval and use the slow drift of the square root.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Real Tube Huber
open scoped Topology

variable {S T w : ℕ → ℝ} {p q : ℕ → Prop} {i n : ℕ} {a b t u B : ℝ}

theorem amount_sub_mono (hw : ∀ n, 0 ≤ w n) (hi : i ≤ n)
    (h : ∀ j ∈ Ico i n, p j → q j) :
    amount w p n - amount w p i ≤ amount w q n - amount w q i := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have he := ih (fun j hj => h j ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩)
    have hu := h n ⟨hn, Nat.lt_succ_self n⟩
    by_cases hq : q n
    · by_cases hp : p n
      · linarith only [he, amount_step w hp, amount_step w hq]
      linarith only [he, amount_idle w hp, amount_step w hq, hw n]
    linarith only [he, amount_idle w (mt hu hq), amount_idle w hq]

theorem LocallyRare.cover {A D : Type*} {E : A → ℕ → Prop} {F : D → ℕ → Prop}
    (he : LocallyRare T w E) (hw : ∀ n, 0 ≤ w n)
    (hc : ∀ C : ℕ, ∀ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C → ∀ b, ∃ a,
      ∀ j ∈ Ico i n, F b j → E a j) : LocallyRare T w F := by
  intro C ε hp
  filter_upwards [he C ε hp, hc C] with i hi hu n hn ht b
  obtain ⟨a, ha⟩ := hu n hn ht b
  exact (amount_sub_mono hw hn ha).trans_lt (hi n hn ht a)

def offsetBand (s t a b : ℝ) := log t ^ 2 * |s - a * √t - b| ≤ 1 / 2

private theorem small_intercept (B : ℝ) (C : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ u ≥ t, u ≤ t + C → ∀ b : ℝ, |b| ≤ B →
      log u ^ 2 * |b / √t * √u - b| ≤ 1 / 2 := by
  have hv := ((isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero).const_mul
    (4 * B * C)
  simp only [rpow_one, rpow_ofNat, mul_zero] at hv
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (C : ℝ),
    hv.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht hC hs u hu h b hb
  have hp := zero_lt_two.trans_le ht
  have hr := sqrt_pos.mpr hp
  have hl : log u ≤ 2 * log t := by
    rw [two_mul, ← log_mul hp.ne' hp.ne']
    exact log_le_log (hp.trans_le hu) (by nlinarith only [ht, h, hC])
  have he := pow_le_pow_left₀ (log_nonneg (one_lt_two.le.trans (ht.trans hu))) hl 2
  rw [show b / √t * √u - b = b / √t * (√u - √t) by field_simp,
    abs_mul, abs_div, abs_of_pos hr]
  have hh := mul_le_mul (div_le_div_of_nonneg_right hb hr.le) (root_increment hp hu h)
    (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans hb) hr.le)
  refine (mul_le_mul he hh (by positivity) (sq_nonneg _)).trans (le_trans ?_ hs)
  rw [div_mul_div_comm, mul_self_sqrt hp.le]
  exact le_of_eq (by ring)

theorem LocallyRare.offset (he : LocallyRare T w (fun a i => thin (S i) (T i) a))
    (ht : Clock T) (hw : ∀ n, 0 ≤ w n) (B : ℝ) :
    LocallyRare T w (fun p : ℝ × ℝ => fun i =>
      |p.2| ≤ B ∧ offsetBand (S i) (T i) p.1 p.2) := by
  apply he.cover hw
  intro C
  filter_upwards [ht.grow.eventually (small_intercept B C)] with i hi n hn hu p
  refine ⟨p.1 + p.2 / √(T i), fun j hj hh => ?_⟩
  have he' := hi (T j) (ht.mono hj.1) ((ht.mono hj.2.le).trans hu) p.2 hh.1
  have hv := hh.2
  rw [offsetBand] at hv
  rw [thin, show S j - (p.1 + p.2 / √(T i)) * √(T j) =
    (S j - p.1 * √(T j) - p.2) - (p.2 / √(T i) * √(T j) - p.2) by ring]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans
    (by linarith only [hv, he'])

end Rati.Learning.Occupation
