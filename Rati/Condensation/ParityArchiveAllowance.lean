/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ShellHalf
import Rati.Condensation.ParityBlockPeak

/-!
# A single bound on the agreement positions, at every noise

With k disagreements among n pairs, put half as many marks on
agreements, capped at half the agreements. A tangent at the true
noise pays for the typical count. A quadratic remainder has bounded
expectation even when the noise approaches zero.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Universal
open Real Set TwoReader Masks Rati.Learning Law
open Law.Shell

variable {p a k n t : ℝ}

def allowance (n k p : ℝ) :=
  (n-k) * level (agreementFlip p) +
    (k-n*p)/(2*(1-p)) * Shell.slope (agreementFlip p) + 4 * (k-n*p)^2 / (n*p)

theorem level_flip (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    level (agreementFlip p) = log 2 - binEntropy (agreementFlip p) := by
  have h := flip_mem hp
  have hf : 0 < 1 - agreementFlip p := by linarith only [h.2]
  rw [level,binEntropy,log_inv,log_inv,log_mul two_ne_zero h.1.ne',log_mul two_ne_zero hf.ne']
  ring

theorem low (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hn : 0 < n)
    (ha : a = n - k) (hk : k ≤ a) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (he : a * t = k / 2) :
    a * level t ≤ allowance n k p := by
  have hv := flip_mem hp
  have hu : agreementFlip p ∈ Ioo (0 : ℝ) 1 := ⟨hv.1,by linarith only [hv.2]⟩
  have hv' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,by linarith only [ht.2]⟩
  have h : 0 < a := by linarith only [ha,hk,hn]
  have b : 0 < 1-p := by linarith only [hp.2]
  have r : 0 < 2-3*p := by linarith only [hp.2]
  have e : a*t - a*agreementFlip p = (k-n*p)/(2*(1-p)) := by
    rw [he,ha,agreementFlip]
    field_simp
    ring
  have q := scaled_level hu hv' h
  rw [e] at q
  refine q.trans ?_
  unfold allowance
  rw [← ha]
  apply add_le_add le_rfl
  have hp' := hp.1
  calc
    _ = (k-n*p)^2 / (a*p*(2-3*p)) := by
      rw [agreementFlip,show 1-p/(2*(1-p)) = (2-3*p)/(2*(1-p)) by field_simp; ring]
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e' : n ≤ 4*a*(2-3*p) := by
        linarith only [ha,hk,h,mul_le_mul_of_nonneg_left hp.2.le h.le]
      linarith only [mul_le_mul_of_nonneg_right e' (mul_nonneg hp'.le (sq_nonneg (k-n*p)))]

theorem slope_lower (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    (4*p-2)/p ≤ Shell.slope (agreementFlip p) := by
  have h := flip_mem hp
  have a : 0 < 1-agreementFlip p := by linarith only [h.2]
  have b : 0 < 1-p := by linarith only [hp.2]
  have c := hp.1
  have d := h.1
  rw [Shell.slope,← log_div (by positivity) (by positivity)]
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div,agreementFlip]
  exact le_of_eq (by field_simp; ring)

theorem high (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hn : 0 < n)
    (h : n - k ≤ k) (hk : k ≤ n) : 0 ≤ allowance n k p := by
  have hp' := hp.1
  have hb : 0 < 2*(1-p) := by linarith only [hp.2]
  have hδ : 0 < k-n*p := by linarith only [h,mul_lt_mul_of_pos_left hp.2 hn]
  have h₁ : (k-n*p)/(2*(1-p)) ≤ k-n*p :=
    div_le_self hδ.le (by linarith only [hp.2])
  have h₂ : -4*(k-n*p)/(n*p) ≤ Shell.slope (agreementFlip p) := by
    refine le_trans ?_ (slope_lower hp)
    rw [div_le_div_iff₀ (by positivity) hp']
    linarith only [mul_le_mul_of_nonneg_right h hp'.le]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (div_pos hδ hb).le
  have h₄ := mul_le_mul_of_nonpos_right h₁
    (show -4*(k-n*p)/(n*p) ≤ 0 from div_nonpos_of_nonpos_of_nonneg
      (by linarith only [hδ]) (by positivity))
  have he : (k-n*p) * (-4*(k-n*p)/(n*p)) = -4*(k-n*p)^2/(n*p) := by ring
  have hl : 0 ≤ level (agreementFlip p) := by
    rw [level_flip hp]
    exact sub_nonneg.mpr binEntropy_le_log_two
  unfold allowance
  rw [add_assoc]
  refine add_nonneg (mul_nonneg (sub_nonneg.mpr hk) hl) ?_
  refine le_trans ?_ (add_le_add (h₄.trans h₃) le_rfl)
  rw [he,← add_div,← add_mul]
  norm_num

/-- Total self-information of the two level constraints. -/
def surcharge (n : ℕ) := 2 * log (n+1:ℝ) + log (2*(n+1:ℝ)) / 2

theorem two_levels (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    log (Shell.factor k (k/2)) + log (Shell.factor (n-k) (min k (n-k)/2)) ≤
      allowance n k p + surcharge n := by
  have h₁ := (center_price k).trans (log_le_log (by positivity)
    (add_le_add (Nat.cast_le.mpr hk) le_rfl))
  have h₂ : (↑(n-k) + 1:ℝ) ≤ n+1 := add_le_add (Nat.cast_le.mpr (Nat.sub_le n k)) le_rfl
  have h₃ := log_le_log (by positivity) h₂
  have h₄ := log_le_log (by positivity) (mul_le_mul_of_nonneg_left h₂ zero_le_two)
  have hn' : (0:ℝ) < n := by positivity
  unfold surcharge
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h]
    have ha : (0:ℝ) < ↑(n-k) := by exact_mod_cast (show 0 < n-k by omega)
    let t := (k:ℝ)/2 / ↑(n-k)
    have hl : (k:ℝ) ≤ ↑(n-k) := by exact_mod_cast h
    have ht : t ∈ Icc (0:ℝ) (1/2) :=
      ⟨by unfold t; positivity,(div_le_iff₀ ha).mpr (by linarith only [hl])⟩
    have he : (↑(n-k):ℝ)*t = (k:ℝ)/2 := mul_div_cancel₀ _ ha.ne'
    have he' := low hp hn' (Nat.cast_sub hk) hl ht he
    linarith only [h₁,h₃,h₄,half_price h ht he,he']
  rw [min_eq_right h]
  have h₅ : (n:ℝ)-k ≤ k := by rw [← Nat.cast_sub hk];exact_mod_cast h
  linarith only [h₁,h₃,center_price (n-k),high hp hn' h₅ (Nat.cast_le.mpr hk),
    log_nonneg (show (1:ℝ) ≤ 2*(n+1:ℝ) by linarith only [hn'])]

end Rati.Condensation.NoisyParity.Words.Universal
