/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Reuse

/-! # Inverting coverage through the overlaps of alternative splits

See docs/PARITY_INVERSE.md. The finite experiment uses two samplings
of the same list. The first sums over actual hits, the second chooses
the distinguished index independently of the realized list.
-/

noncomputable section
namespace Rati.Condensation.Inverse
open Finset Real

/-- Above the breakpoint the weight is 1 / (c - s). The coefficient
in front of the exponential need not equal c. -/
theorem rank_volume {s v r c a : ℝ} (ha : 0 < a)
    (hit : s ≤ c - a * exp (-v)) (start : c - r ≤ a * exp (-r)) (hr : r ≤ s) :
    r + log (c - r) - log (c - s) ≤ v := by
  have pos : 0 < a * exp (-v) := by positivity
  have lo := log_le_log pos (show a * exp (-v) ≤ c - s by linarith)
  have hi := log_le_log (show 0 < c - r by linarith) start
  rw [log_mul ha.ne' (exp_pos _).ne', log_exp] at lo hi
  linarith

/-- The central class must pay for the rank penalty. -/
theorem rank_exclusion {b s j err : ℝ}
    (hb : 95 / 100 ≤ b) (bs : b ≤ s) (cap : s ≤ 1)
    (gain : s / 2 ≤ b * log (2 * b) + (1 - b) * log (1 - b) - j + err)
    (small : err ≤ 24 / 10000)
    (cost : 197 / 1000 + (1 - b) * log (382 / 1000) ≤ j)
    (hi : log 2 ≤ 6932 / 10000) : False := by
  have p : 0 < b := by linarith
  have l := log_le_log (show 0 < 2 * b by positivity) (show 2 * b ≤ 2 by linarith)
  have low : (1 - b) * log (1 - b) ≤ (1 - b) * log (382 / 1000) := by
    rcases lt_or_eq_of_le (bs.trans cap) with h | h
    · exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by linarith)) (by linarith)
    simp [h]
  linarith only [gain, small, cost, low, bs, cap, mul_le_mul_of_nonneg_left (l.trans hi) p.le]

/-- For any hit list, the unique selected hits count at least twice
the selected hits minus the number of candidates. -/
theorem unique_count {ι : Type} (S : Finset ι) (good : Prop) [Decidable good]
    (present : good → S.Nonempty) :
    2 * (if good then (1 : ℝ) else 0) - S.card ≤
      if good ∧ S.card = 1 then 1 else 0 := by
  by_cases g : good
  · have h := card_pos.mpr (present g)
    by_cases one : S.card = 1
    · norm_num [g, one]
    have le : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    simp [g, one, le]
  · simp [g]

section Test
variable {ι : Type} [Fintype ι]

/-- True if the observed competitors of the distinguished candidate
include at least one hit. -/
def seen (obs : ι → ι → Prop) (S : Finset ι) (i : ι) : Prop :=
  ∃ j ∈ S, obs i j

open scoped Classical in
/-- A fresh candidate chosen with weights p sees at least the mass
of the cone around any selected hit. The union bound gives the other side. -/
theorem fresh_sandwich (obs : ι → ι → Prop) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (S : Finset ι) {j : ι} (hj : j ∈ S) :
    (∑ i, if obs i j then p i else 0) ≤
      (∑ i, if seen obs S i then p i else 0) ∧
    (∑ i, if seen obs S i then p i else 0) ≤
      ∑ k ∈ S, ∑ i, if obs i k then p i else 0 := by
  constructor
  · apply sum_le_sum
    intro i _
    by_cases h : obs i j
    · simp [h, show seen obs S i from ⟨j, hj, h⟩]
    · simp [h]
      split <;> simp [hp]
  · rw [Finset.sum_comm]
    apply sum_le_sum
    intro i _
    split
    · rename_i h
      obtain ⟨k, hk, h⟩ := h
      have b := single_le_sum (f := fun j => if obs i j then p i else 0)
        (fun j _ => by split <;> simp [hp]) hk
      simpa [h] using b
    · exact sum_nonneg fun _ _ => by split <;> simp [hp]

open scoped Classical in
omit [Fintype ι] in
/-- On actual hits, only lists with multiple hits can see a rival. -/
theorem hit_sandwich (obs : ι → ι → Prop) (none : ∀ i, ¬ obs i i)
    (S : Finset ι) (good : Prop) (present : good → S.Nonempty) :
    (∑ i ∈ S, if seen obs S i then (1 : ℝ) else 0) ≤
      2 * (S.card - (if good then 1 else (0 : ℝ))) := by
  have bound : (∑ i ∈ S, if seen obs S i then (1 : ℝ) else 0) ≤ S.card := by
    simpa using (sum_le_sum (s := S) (f := fun i => if seen obs S i then (1 : ℝ) else 0)
      (g := fun _ => (1 : ℝ)) (fun _ _ => by split <;> norm_num))
  by_cases g : good
  · by_cases one : S.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp one
      simp [seen, none, g]
    have h := card_pos.mpr (present g)
    have le : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    simp only [g, ↓reduceIte]
    linarith
  · simp only [g, ↓reduceIte]
    linarith [show (0 : ℝ) ≤ S.card by positivity]

end Test

/-- The fresh experiment sees a rival with probability at least
f - loss. The hit-conditioned experiment is normalized by v. -/
theorem inverse_response {f v fresh hit loss : ℝ}
    (hv : 0 < v) (base : f - loss ≤ fresh) (multi : v * hit ≤ 2 * (v - f))
    (curve : 255 / 100 * v ≤ (2 + v) * f) (miss : loss ≤ 1 / 63) :
    53 / 100 < fresh - hit := by
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [multi, curve, mul_le_mul_of_nonneg_left base hv.le,
    mul_le_mul_of_nonneg_left miss hv.le, hv]

/-- Distinguishing the hit by the rival test forces one of the two
single-part replacements to have at least half the effect. -/
theorem one_part {hit mixed fresh : ℝ} (gap : 53 / 100 < fresh - hit) :
    265 / 1000 < mixed - hit ∨ 265 / 1000 < fresh - mixed := by
  by_contra! h
  linarith [h.1, h.2]

/-- Under a common distribution of contexts, a mean advantage forces
some context to exhibit that advantage. -/
theorem context_witness {ι : Type} (s : Finset ι) (w f g : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    {d : ℝ} (h : d < ∑ i ∈ s, w i * (f i - g i)) :
    ∃ i ∈ s, d < f i - g i := by
  by_contra! no
  have le := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (no i hi) (pos i hi)
  rw [← sum_mul, mass, one_mul] at le
  exact h.not_ge le

/-- The overlap of two fixed-size subsets is centered by subtracting
the uniform-permutation expectation. Its standard deviation has order
the square root of the sample size in the balanced regime. -/
theorem overlap_variance {k l n : ℝ} (hn : 64 ≤ n) (hk : 0 ≤ k) (kl : k ≤ n)
    (hl : 0 ≤ l) (ll : l ≤ n) :
    k * (n - k) * (l * (n - l)) / (n ^ 2 * (n - 1)) ≤ 4 * n / 63 := by
  have nk := mul_nonneg hk (sub_nonneg.mpr kl)
  have nl := mul_nonneg hl (sub_nonneg.mpr ll)
  have h := mul_le_mul (show k * (n - k) ≤ n ^ 2 / 4 by nlinarith [sq_nonneg (n - 2 * k)])
    (show l * (n - l) ≤ n ^ 2 / 4 by nlinarith [sq_nonneg (n - 2 * l)]) nl
    (show 0 ≤ n ^ 2 / 4 by positivity)
  have p : 0 < n := by linarith
  rw [div_le_iff₀ (mul_pos (pow_pos p 2) (show 0 < n - 1 by linarith))]
  linarith only [h, mul_le_mul_of_nonneg_left hn (show 0 ≤ n ^ 3 by positivity)]

/-- Characteristic function on one ray of a centered Gaussian vector,
where v is the variance on that ray. -/
def gaussianRay (v t : ℝ) : ℝ := exp (-(v * t ^ 2) / 2)

/-- Conditional on a fixed overlap matrix, independent replicas and
square-root normalization fix every ray of the Gaussian law. -/
theorem pool_fixed (v t : ℝ) {m : ℕ} (hm : 0 < m) :
    gaussianRay v (t / √(m : ℝ)) ^ m = gaussianRay v t := by
  unfold gaussianRay
  rw [← Real.exp_nat_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  congr 1
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp

/-- Resampling the covariance independently across replicas changes
the fourth moment of a nonconstant variance mixture. -/
theorem mixture_gap {v w : ℝ} (ne : v ≠ w) :
    0 < (v ^ 2 + w ^ 2) / 2 - ((v + w) / 2) ^ 2 := by
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

/-- A rank charge j on weak counts discounts their share of the
independent pair budget by exp (-j). -/
theorem discounted_score {a b x y j : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    a * log (x / a) + b * log (y / b) - b * j ≤
      (a + b) * log ((x + exp (-j) * y) / (a + b)) := by
  let t := (x + exp (-j) * y) / (a + b)
  have ht : 0 < t := by unfold t; positivity
  have h (s z : ℝ) (hs : 0 < s) (hz : 0 < z) :
      s * (log (z / s) - log t) ≤ z / t - s := by
    have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (div_pos (div_pos hz hs) ht)) hs.le
    rw [log_div (div_pos hz hs).ne' ht.ne', mul_sub s (_ / t), ← mul_div_assoc,
      mul_div_cancel₀ _ hs.ne', mul_one] at l
    exact l
  have q := h b (exp (-j) * y) hb (by positivity)
  rw [mul_div_assoc, log_mul (exp_pos _).ne' (by positivity), log_exp] at q
  have total : x / t + exp (-j) * y / t = a + b := by
    rw [← add_div, div_eq_iff ht.ne']
    unfold t
    field_simp
  change _ ≤ (a + b) * log t
  linarith only [q, h a x ha hx, total]

end Rati.Condensation.Inverse
