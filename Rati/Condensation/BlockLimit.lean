/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AuxiliaryMinimum

/-!
# The many-pair condensation limit

The conditional uncertainty of the shared label given both reports
is a one-shot charge. In the limit the infimum of tension alone
gives the exact excess per pair.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

open Filter Topology

private theorem overhead_bound (m : ℕ) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Law.overhead m k n ≤
      ((m:ℝ) + 1) * log n + (m * log 2 + 1 + log (k+1 : ℝ)) := by
  have p : (1:ℝ) ≤ k := by exact_mod_cast hk
  have r : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a : (0:ℝ) < n := zero_lt_one.trans_le r
  have b : (0:ℝ) < k := zero_lt_one.trans_le p
  have l : log (n+1 : ℝ) ≤ log 2 + log n := by
    rw [← log_mul two_ne_zero a.ne']
    exact log_le_log (by positivity) (by linarith)
  have h : log (1 + (k:ℝ)^n) ≤ n * ((k:ℝ) + 1) := by
    calc
      _ ≤ log (2 * (k:ℝ)^n) := log_le_log (by positivity)
        (by linarith only [one_le_pow₀ p (n := n)])
      _ = log 2 + n * log k := by rw [log_mul two_ne_zero (pow_pos b n).ne',log_pow]
      _ ≤ _ := by linarith only [log_le_sub_one_of_pos zero_lt_two,
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos b) a.le,r]
  have c := log_le_log (log_pos (lt_add_of_pos_right 1 (pow_pos b n))) h
  rw [log_mul a.ne' (by positivity)] at c
  simp only [Law.overhead,Cover.overhead,Nat.cast_pow]
  linarith only [c,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) m)]

theorem overhead_small (m : ℕ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Law.overhead m k n < ε * n := by
  have u : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have v : Tendsto (fun n : ℕ => (m * log 2 + 1 + log (k+1 : ℝ)) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := (u.const_mul ((m:ℝ)+1)).add v
  rw [mul_zero,add_zero] at t
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds e)] with n hn h
  refine (overhead_bound m hk hn).trans_lt ?_
  rw [← div_lt_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn),add_div,mul_div_assoc]
  exact h

variable {E X B C : Type} [Fintype E] (μ : Law E) (x : Bool → E → X)

/-- Tension depends only on the partition into shared labels. -/
theorem tension_congr {s : E → B} {r : E → C} (same : ∀ a b, s a = s b ↔ r a = r b) :
    tension μ x s = tension μ x r := by
  have k {A : Type} (y : E → A) : μ.given s y = μ.given r y :=
    congrArg (· - _) (μ.H_congr (by simp [same]))
  have j {A : Type} (y : E → A) : μ.given y s = μ.given y r := by
    linarith only [μ.given_swap s y,μ.given_swap r y,k y,μ.H_congr same]
  rw [tension,tension,help,help,help,help,hiddenEntropy,hiddenEntropy,
    residualInfo,residualInfo,k,k,k,j,j,j]

theorem per_pair_lower {n : ℕ} (hn : 0 < n) :
    singleRate μ x ≤ blockValue μ x n / n := by
  rw [le_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn),mul_comm]
  exact block_lower μ x n

/-- The logarithmic overhead is uniform over all positive laws on
the same source space and all pairs of observations. -/
theorem block_bounds (n : ℕ) :
    n * singleRate μ x ≤ blockValue μ x n ∧
    blockValue μ x n ≤ n * singleRate μ x +
      Law.overhead (Fintype.card E * (Fintype.card E + 2)) (Fintype.card E + 2) n := by
  obtain ⟨F,_,ν,p,q,card,push,eq⟩ := singleRate_attained x μ
  refine ⟨block_lower μ x n,(block_upper x push q n).trans ?_⟩
  rw [eq,show Fintype.card (Labels E) = Fintype.card E + 2 from Fintype.card_fin _]
  unfold Law.overhead
  have hn : 0 ≤ log (n+1 : ℝ) := log_nonneg (by simp)
  gcongr

/-- The block excess per pair tends to the minimum of the
largest tension coordinate, allowing any finite auxiliary. Decoding in the block
problem is exact at every length. -/
theorem block_limit :
    Tendsto (fun n : ℕ => blockValue μ x n / n) atTop (𝓝 (singleRate μ x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a h
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact h.trans_le (per_pair_lower μ x hn)
  intro a h
  have h0 := overhead_small (Fintype.card E * (Fintype.card E + 2))
    (Nat.succ_pos (Fintype.card E + 1)) (sub_pos.mpr h)
  filter_upwards [h0,eventually_gt_atTop 0] with n h1 hn
  rw [div_lt_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn)]
  exact (block_bounds μ x n).2.trans_lt (by linarith only [h1])

end Rati.Condensation.TwoReader
