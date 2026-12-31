/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Exploitation

/-!
# Every Area That Can Be Described

`Exploitation` protects finitely many areas that are listed in advance. Here the list has no end,
and it may be written while the forecaster is at work.

* **`exists_unbiased_in_every_area`**: one forecaster is unbiased in all areas on an infinite list.
  An area with the share `s` pays `log (1 / s)`. If areas are described in some language, and a
  description of `l` bits gets the share `2 ^ (-l)`, this is `l * log 2`. So harm is prevented in
  proportion to how simply its area can be described.
* **`exists_unbiased_on_average`**: in every area on the list the average error goes to zero.
* **`discovered_profit_le`**: areas may be discovered. Whatever procedure proposes a new exploiter
  in every round, having looked at everything so far, from then on the exploiter gains little. Being
  discovered in round `j` costs only about `2 * log j`.

What is lost before an area is discovered is not bounded here. By `unwatched_wins` it cannot be: an
exploiter that is not on the list can win in every round.

All bounds hold for all scales `k` at once. The scale `k` with `2 ^ k` near the square root of the
volume, divided by the square root of the logarithm, gives the usual bound of that order.
-/

namespace Rati.Market

open scoped BigOperators
open Set

/-! ## §1. A share for every scale -/

section Scales

variable {J : Type*}

/-- Traders that copy every member at the scales `0, …, t`. -/
def watched (members : ℕ → Finset J) (t : ℕ) : Finset (J × ℕ) :=
  members t ×ˢ Finset.range (t + 1)

/-- The copy at scale `k` gets the part `1 / ((k + 1) * (k + 2))` of a share. -/
noncomputable def scaleShare (share : J → ℝ) (x : J × ℕ) : ℝ :=
  share x.1 * (1 / (((x.2 : ℝ) + 1) * (x.2 + 2)))

/-- It stakes the part `1 / 2 ^ (k + 1)` of its wealth on each unit. -/
noncomputable def scaleStake (x : J × ℕ) : ℝ := 1 / 2 ^ (x.2 + 1)

theorem watched_mono {members : ℕ → Finset J} (h : Monotone members) : Monotone (watched members) :=
  fun _ _ hst => Finset.product_subset_product (h hst) (Finset.range_mono (by omega))

theorem mem_watched {members : ℕ → Finset J} (hmono : Monotone members) {j : J} {m : ℕ}
    (hj : j ∈ members m) (k : ℕ) : (j, k) ∈ watched members (max m k) :=
  Finset.mem_product.mpr ⟨hmono (le_max_left m k) hj, Finset.mem_range.mpr (by
    have := le_max_right m k
    omega)⟩

theorem scaleShare_pos {share : J → ℝ} (hs : ∀ j, 0 < share j) (x : J × ℕ) :
    0 < scaleShare share x := mul_pos (hs x.1) (by positivity)

theorem scaleStake_mem (x : J × ℕ) : 0 < scaleStake x ∧ scaleStake x ≤ 1 / 2 := by
  refine ⟨by unfold scaleStake; positivity, ?_⟩
  rw [scaleStake, pow_succ]
  exact one_div_le_one_div_of_le two_pos (by linarith [one_le_pow₀ (n := x.2) one_le_two (M₀ := ℝ)])

theorem sum_reciprocal (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (((k : ℝ) + 1) * (k + 2)) = 1 - 1 / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_reciprocal_le (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (((k : ℝ) + 1) * (k + 2)) ≤ 1 := by
  rw [sum_reciprocal]
  exact sub_le_self _ (by positivity)

theorem sum_scaleShare_le {members : ℕ → Finset J} {share : J → ℝ}
    (hs : ∀ j, 0 < share j) (hs1 : ∀ t, ∑ j ∈ members t, share j ≤ 1) (t : ℕ) :
    ∑ x ∈ watched members t, scaleShare share x ≤ 1 := by
  rw [watched, Finset.sum_product]
  simp only [scaleShare, ← Finset.mul_sum]
  exact (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hs j).le
    (sum_reciprocal_le (t + 1))).trans (hs1 t)

/-- What a share at scale `k` costs. -/
theorem scale_cost (share : J → ℝ) (j : J) (k : ℕ) :
    Real.log (1 / scaleShare share (j, k)) / scaleStake (j, k) =
      2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) / share j) := by
  rw [scaleStake, div_div_eq_mul_div, div_one, mul_comm, scaleShare]
  congr 2
  rw [mul_one_div, one_div_div]

/-- The shares `1 / ((j + 1) * (j + 2))` of a list without end. -/
noncomputable def listShare (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1) * (j + 2))

theorem listShare_pos (j : ℕ) : 0 < listShare j := by unfold listShare; positivity

/-- For every `ε` there is a scale at which the stake is below `ε`. -/
theorem exists_scale {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, 1 / 2 ^ (k + 1) ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, le_trans ?_ hk.le⟩
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two k.le_succ)

end Scales

/-! ## §2. Exploiters on a list without end -/

section List

/-- The exploiter that does the same from round `k` on, and nothing before. -/
def Exploiter.since (k : ℕ) (σ : Exploiter) : Exploiter := fun t h p => if k ≤ t then σ t h p else 0

theorem Exploiter.Smooth.since {σ : Exploiter} (hσ : σ.Smooth) (k : ℕ) : (σ.since k).Smooth where
  abs_le t h p hp := by
    rw [Exploiter.since]
    split_ifs
    · exact hσ.abs_le t h p hp
    · simp
  continuous t h := by
    unfold Exploiter.since
    split_ifs
    exacts [hσ.continuous t h, continuousOn_const]

theorem profit_le_since {σ : Exploiter} (hσ : σ.Smooth) {f : Forecaster}
    (hf : ∀ t h, f t h ∈ Icc (0 : ℝ) 1) {b : ℕ → ℝ} (hb : ∀ t, b t ∈ Icc (0 : ℝ) 1) (k n : ℕ) :
    profit σ f b n ≤ k + profit (σ.since k) f b n := by
  have h : ∀ t, stake σ f b t * (b t - f t (past b t)) ≤
      (if t < k then 1 else 0) + stake (σ.since k) f b t * (b t - f t (past b t)) := fun t => by
    rcases lt_or_ge t k with ht | ht
    · have h1 := hσ.abs_le t (past b t) _ (hf t (past b t))
      have h2 : |b t - f t (past b t)| ≤ 1 := abs_le.mpr
        ⟨by linarith [(hb t).1, (hf t (past b t)).2], by linarith [(hb t).2, (hf t (past b t)).1]⟩
      have h3 : stake (σ.since k) f b t = 0 := ite_eq_right (not_le.mpr ht)
      rw [ite_eq_left ht, h3, zero_mul, add_zero]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
    · have h3 : stake (σ.since k) f b t = stake σ f b t := ite_eq_left ht
      rw [ite_eq_right (not_lt.mpr ht), h3, zero_add]
  refine (Finset.sum_le_sum fun t _ => h t).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add_left ?_ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card fun t ht => Finset.mem_range.mpr
    (Finset.mem_filter.mp ht).2).trans (Finset.card_range k).le

theorem volume_since_le (σ : Exploiter) (f : Forecaster) (b : ℕ → ℝ) (k n : ℕ) :
    volume (σ.since k) f b n ≤ volume σ f b n := by
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [stake, Exploiter.since]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]
    exact sq_nonneg _

variable {J : Type*}

/-- **Safe from Everybody on a List, at Every Scale**: exploiters may join the list over time, and
trade only once they are on it. One forecaster limits what each of them can gain, for all scales `k`
at once. -/
theorem exists_safe_at_every_scale {members : ℕ → Finset J} (hmono : Monotone members)
    {share : J → ℝ} (hs : ∀ j, 0 < share j) (hs1 : ∀ t, ∑ j ∈ members t, share j ≤ 1)
    {σ : J → Exploiter} (hσ : ∀ j, (σ j).Smooth)
    (hsilent : ∀ t, ∀ j ∉ members t, ∀ h p, σ j t h p = 0) :
    ∃ f : Forecaster, (∀ t h, f t h ∈ Icc (0 : ℝ) 1) ∧
      ∀ b : ℕ → ℝ, (∀ t, b t ∈ Icc (0 : ℝ) 1) → ∀ j m, j ∈ members m → ∀ k n : ℕ,
        profit (σ j) f b n ≤ k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) / share j) +
          1 / 2 ^ (k + 1) * volume (σ j) f b n := by
  obtain ⟨hunit, hprofit⟩ := guarded_profit_le (watched_mono hmono) (share := scaleShare share)
    (η := scaleStake) (σ := fun x : J × ℕ => (σ x.1).since x.2) (scaleShare_pos hs)
    (sum_scaleShare_le hs hs1) scaleStake_mem (fun x => (hσ x.1).since x.2) fun t x hx h p => by
      rw [Exploiter.since]
      split_ifs with hk
      · refine hsilent t x.1 (fun hj => hx ?_) h p
        exact Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr (by omega)⟩
      · rfl
  refine ⟨_, hunit, fun b hb j m hj k n => ?_⟩
  have h1 := hprofit b hb (j, k) _ (mem_watched hmono hj k) n
  rw [scale_cost] at h1
  have h2 := profit_le_since (hσ j) hunit hb k n
  have h3 := mul_le_mul_of_nonneg_left
    (volume_since_le (σ j) (guarded (watched members) (scaleShare share) scaleStake
      fun x : J × ℕ => (σ x.1).since x.2) b k n) (scaleStake_mem (j, k)).1.le
  have h4 : scaleStake (j, k) = 1 / 2 ^ (k + 1) := rfl
  rw [h4] at h1 h3
  linarith

end List

/-! ## §3. No area is sacrificed, however long the list -/

section Areas

/-- **Unbiased in Every Area That Can Be Described**: `s` lists areas without end, with positive
shares such that no finite part of them exceeds `1`. One forecaster keeps the bias small in all of
them, whatever the payoffs are. For area `j` the bias is at most
`2 ^ (k + 1) * log (2 * (k + 1) * (k + 2) / share j) + volume / 2 ^ (k + 1)`, for every scale `k`,
plus the constant `j + k` for the rounds before it is watched. -/
theorem exists_unbiased_in_every_area {share : ℕ → ℝ} (hs : ∀ j, 0 < share j)
    (hs1 : ∀ n, ∑ j ∈ Finset.range n, share j ≤ 1) {s : ℕ → Exploiter} (hsm : ∀ j, (s j).Smooth) :
    ∃ f : Forecaster, (∀ t h, f t h ∈ Icc (0 : ℝ) 1) ∧
      ∀ b : ℕ → ℝ, (∀ t, b t ∈ Icc (0 : ℝ) 1) → ∀ j k n : ℕ,
        |bias (s j) f b n| ≤ j + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) / (share j / 2)) +
          1 / 2 ^ (k + 1) * volume (s j) f b n := by
  obtain ⟨f, hf, h⟩ := exists_safe_at_every_scale
    (members := fun t => Finset.range (t + 1) ×ˢ (Finset.univ : Finset Bool))
    (fun _ _ hst => Finset.product_subset_product (Finset.range_mono (by omega)) subset_rfl)
    (share := fun x : ℕ × Bool => share x.1 / 2) (fun x => half_pos (hs x.1)) (fun t => by
      rw [Finset.sum_product]
      simp only [Fintype.sum_bool, add_halves]
      exact hs1 _)
    (σ := fun x => (bothSides s x).since x.1) (fun x => (bothSides_smooth hsm x).since x.1)
    fun t x hx h p => ite_eq_right fun hj => hx (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩)
  refine ⟨f, hf, fun b hb j k n => ?_⟩
  have hside : ∀ d, profit (bothSides s (j, d)) f b n ≤
      j + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) / (share j / 2)) +
        1 / 2 ^ (k + 1) * volume (bothSides s (j, d)) f b n := fun d => by
    have h1 := h b hb (j, d) j (by simp) k n
    have h2 := profit_le_since (bothSides_smooth hsm (j, d)) hf hb j n
    have h3 := mul_le_mul_of_nonneg_left (volume_since_le (bothSides s (j, d)) f b j n)
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (k + 1))
    linarith
  have h1 := hside true
  have h2 := hside false
  rw [bothSides_true] at h1
  rw [bothSides_false_profit, bothSides_false_volume] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **In Every Area the Average Error Goes to Zero**: for every area on the list and every `ε` the
bias is at most a constant plus `ε` times the volume of the area, whatever the payoffs are. -/
theorem exists_unbiased_on_average {s : ℕ → Exploiter} (hsm : ∀ j, (s j).Smooth) :
    ∃ f : Forecaster, (∀ t h, f t h ∈ Icc (0 : ℝ) 1) ∧
      ∀ j, ∀ ε > 0, ∃ C, ∀ b : ℕ → ℝ, (∀ t, b t ∈ Icc (0 : ℝ) 1) → ∀ n,
        |bias (s j) f b n| ≤ C + ε * volume (s j) f b n := by
  obtain ⟨f, hf, h⟩ := exists_unbiased_in_every_area listShare_pos sum_reciprocal_le hsm
  refine ⟨f, hf, fun j ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_scale hε
  refine ⟨_, fun b hb n => (h b hb j k n).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg fun t _ => sq_nonneg _)) _)⟩

end Areas

/-! ## §4. Areas that are discovered on the way -/

section Discovery

/-- The exploiter that is proposed in round `j`, after all payoffs so far have been looked at. It
trades from then on. -/
def discovered (propose : (t : ℕ) → (Fin t → ℝ) → Exploiter) (j : ℕ) : Exploiter := fun t h p =>
  if hj : j ≤ t then propose j (fun i => h (Fin.castLE hj i)) t h p else 0

/-- **Discovered Exploiters Stop Winning**: let any procedure propose a new smooth exploiter in each
round, after looking at all payoffs so far. There is a forecaster from which the exploiter proposed
in round `j` gains little from then on, whatever the payoffs are. The price for being discovered so
late is `log ((j + 1) * (j + 2))`. -/
theorem discovered_profit_le {propose : (t : ℕ) → (Fin t → ℝ) → Exploiter}
    (hsm : ∀ j h, (propose j h).Smooth) :
    ∃ f : Forecaster, (∀ t h, f t h ∈ Icc (0 : ℝ) 1) ∧
      ∀ b : ℕ → ℝ, (∀ t, b t ∈ Icc (0 : ℝ) 1) → ∀ j k n : ℕ,
        profit (discovered propose j) f b n ≤
          k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((j + 1) * (j + 2))) +
            1 / 2 ^ (k + 1) * volume (discovered propose j) f b n := by
  obtain ⟨f, hf, h⟩ := exists_safe_at_every_scale (members := fun t => Finset.range (t + 1))
    (fun _ _ hst => Finset.range_mono (by omega)) listShare_pos (fun t => sum_reciprocal_le (t + 1))
    (σ := discovered propose) (fun j => ⟨fun t h p hp => by
        rw [discovered]
        split_ifs
        · exact (hsm j _).abs_le t h p hp
        · simp, fun t h => by
        unfold discovered
        split_ifs
        exacts [(hsm j _).continuous t h, continuousOn_const]⟩)
    fun t j hj h p => dite_eq_right fun hle => hj (Finset.mem_range.mpr (by omega))
  refine ⟨f, hf, fun b hb j k n => ?_⟩
  have h1 := h b hb j j (by simp) k n
  rwa [listShare, div_div_eq_mul_div, div_one] at h1

end Discovery

end Rati.Market
