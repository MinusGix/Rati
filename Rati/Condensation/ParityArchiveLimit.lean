/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityArchiveRate
import Rati.Condensation.ParityBlockNumbers
import Rati.Condensation.ParityPeakCertificate

/-!
# A uniform cost guarantee and a finite comparison

At every length one table works for all noises and all finite
independent mask laws. At a thousand positions the worst cost is
below 102 nats for the entire block, while even the optimal single
pair cost repeated at the crossing exceeds 218 nats.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Universal
open Real Set TwoReader Masks Rati.Learning Law
open Filter Topology CountSimulation Masks.Frozen Priority

theorem remainder_bound (n : ℕ) :
    remainder n ≤ 5 + log 2 / 2 + (9/2) * log (n+1:ℝ) := by
  have ht : 1 + (2:ℝ)^n ≤ 2^(n+1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)]
  have hv := log_le_log (by positivity) ht
  rw [log_pow,Nat.cast_add,Nat.cast_one] at hv
  have h : log (log (1 + (2:ℝ)^n)) ≤ log (n+1:ℝ) :=
    log_le_log (log_pos (by simp)) (hv.trans
      (mul_le_of_le_one_right (by positivity) (by linarith only [Weak.ln_two.2])))
  rw [remainder,surcharge,Cover.overhead,Nat.cast_pow,Nat.cast_ofNat,
    log_mul two_ne_zero (by positivity)]
  linarith only [h]

theorem negligible {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, remainder n < n * ε := by
  have u : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have v : Tendsto (fun n : ℕ => (5 + 5 * log 2) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := v.add (u.const_mul (9/2))
  rw [mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n hε h₀
  have p : (0:ℝ) < n := by positivity
  have l : log (n+1:ℝ) ≤ log 2 + log n := by
    rw [← log_mul two_ne_zero p.ne']
    exact log_le_log (by positivity) (by linarith only [show (1:ℝ) ≤ n by exact_mod_cast h₀])
  have a : 5 + 5*log 2 + 9/2 * log n < n*ε := by
    rw [mul_comm (n:ℝ),← div_lt_iff₀ p,add_div,mul_div_assoc]
    exact hε
  linarith only [remainder_bound n,l,a]

/-- The tolerance and block length come before the mask spaces
and laws and before the actual noise. -/
theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Input n → Word n,
      (∀ w i, (changes w i (s w)).card ≤ (different w).card) ∧
      ∀ {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (ν : Law B),
        Same (Block.archive μ ν (send s)) (Block.reports μ ν n) ∧
        ∀ x : Noise, expense μ ν s x / n ∈ Ico (binaryRate x.p) (binaryRate x.p + ε) := by
  filter_upwards [negligible he,eventually_gt_atTop 0] with n h hn
  obtain ⟨s,hd,hs⟩ := universal hn
  refine ⟨s,hd,fun {_ _} _ _ μ ν => ⟨(hs μ ν).1,fun x => ?_⟩⟩
  obtain ⟨a,b⟩ := (hs μ ν).2.2 x
  have p : (0:ℝ) < n := by positivity
  rw [mem_Ico,le_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith only [a,b,h]

theorem thousand_bound (x : Noise) :
    ((1000 : ℕ) : ℝ) * binaryRate x.p + remainder 1000 < 102 := by
  have h := (Words.peak x).1
  rw [← peak_value] at h
  have ht : log (1001:ℝ) ≤ log (2^10:ℝ) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at ht
  have he := remainder_bound 1000
  norm_num at ht he ⊢
  linarith only [h,peak_price_bounds.2,Weak.ln_two.2,ht,he]

/-- Test an arbitrary block length against the cost of repeating
the best one-pair scheme at its most expensive noise. -/
theorem beats_half {n : ℕ} (hn : 0 < n) {c : ℝ}
    (b : ∀ x : Noise, n * binaryRate x.p + remainder n < c)
    (l : 2*c ≤ n * optimum crossingNoise) :
    ∃ s : Input n → Word n,
      (∀ w i, (changes w i (s w)).card ≤ (different w).card) ∧
      ∀ {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (ν : Law B),
        Same (Block.archive μ ν (send s)) (Block.reports μ ν n) ∧
        (∀ x : Noise, expense μ ν s x < c) ∧
        2 * expense μ ν s crossingNoise < n * optimum crossingNoise := by
  obtain ⟨s,hd,hs⟩ := universal hn
  refine ⟨s,hd,fun {_ _} _ _ μ ν => ⟨(hs μ ν).1,?_⟩⟩
  have bound (x : Noise) : expense μ ν s x < c :=
    lt_of_le_of_lt ((hs μ ν).2.2 x).2 (b x)
  exact ⟨bound,(mul_lt_mul_of_pos_left (bound _) zero_lt_two).trans_le l⟩

theorem thousand :
    ∃ s : Input 1000 → Word 1000,
      (∀ w i, (changes w i (s w)).card ≤ (different w).card) ∧
      ∀ {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (ν : Law B),
        Same (Block.archive μ ν (send s)) (Block.reports μ ν 1000) ∧
        (∀ x : Noise, expense μ ν s x < 102) ∧
        2 * expense μ ν s crossingNoise < ((1000 : ℕ) : ℝ) * optimum crossingNoise := by
  refine beats_half (by decide) thousand_bound ?_
  rw [optimum_eq_pinScore,crossing_score]
  norm_num
  linarith only [Trial.peak_short.1.1]

end Rati.Condensation.NoisyParity.Words.Universal
