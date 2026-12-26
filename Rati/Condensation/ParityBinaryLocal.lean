/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryEnds
import Rati.Condensation.ParityFlagIdentity

/-!
# Exact prices on the remaining interval
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Anchor

variable {x y g r z K L δ : ℝ}

theorem log_range {p a b : ℚ} (hp : 0 < p) (l : a ≤ (Fast.logs p).lo)
    (h : (Fast.logs p).hi ≤ b) : log p ∈ Icc (a:ℝ) b :=
  ⟨(Rat.cast_le.mpr l).trans (Fast.logs_spec hp).1,(Fast.logs_spec hp).2.trans (Rat.cast_le.mpr h)⟩

private theorem fee_top (hz : z ∈ Icc (0 : ℝ) 0.118) (l : L ≤ 0.786) :
    negMulLog (1 - z) - L * z ≤ 0.111 - L * 0.118 := by
  have b : negMulLog (0.882 : ℝ) ≤ 0.111 := by
    have a := (Fast.part_spec (show (0:ℚ) < 0.882 by decide +kernel)).2.trans
      ((Rat.cast_le (K := ℝ)).mpr (show (Fast.atomLog 0.882).hi ≤ 0.111 by decide +kernel))
    norm_num at a ⊢
    exact a
  have pos : 0 < 1 - z := by linarith only [hz.2]
  have e := sub_le_mul_log_div pos.le (by norm_num : (0:ℝ) ≤ 0.882) (by norm_num)
  rw [log_div pos.ne' (by norm_num : (0.882:ℝ) ≠ 0)] at e
  have s : L ≤ 1 + log 0.882 := by
    linarith only [l,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 0.882)]
  rw [negMulLog] at b ⊢
  linarith only [b,e,mul_le_mul_of_nonneg_left s (sub_nonneg.mpr hz.2)]

private theorem binary_top (hz : z ∈ Icc (0 : ℝ) 0.118) : binEntropy z ≤ 0.363 := by
  have c := entropy_range (p := 0.118) (l := 0) (u := 0.363)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [mem_Icc] at c
  exact (binEntropy_strictMonoOn.monotoneOn
    ⟨hz.1,by linarith only [hz.2]⟩ (by norm_num) hz.2).trans (by norm_num; exact c.2)

/-- The first reader is unpriced. The second price is chosen from a
short interval containing the two weights for the chord comparisons. -/
def Tariff (r L : ℝ) : Prop :=
  (r = 0 ∧ L = 0.614) ∨ (r ∈ Icc (0.2 : ℝ) 0.25 ∧ L = 0.786)

theorem Tariff.range (h : Tariff r L) : r ∈ Icc (0 : ℝ) 0.25 := by
  rcases h with ⟨rfl,_⟩|⟨hr,_⟩
  · norm_num
  exact ⟨by linarith only [hr.1],hr.2⟩

theorem Tariff.quiet (h : Tariff r L) (hz : z ∈ Icc (0 : ℝ) 0.118) :
    FlagBound.residual r L z ≤ FlagBound.residual r L (1 / 2) := by
  have l : L ≤ 0.786 := by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have e := fee_top hz l
  have f := mul_le_mul_of_nonneg_left (binary_top hz) h.range.1
  rw [FlagBound.residual,FlagBound.residual,payment,payment,
    show (1:ℝ)-1/2 = 2⁻¹ by norm_num,one_div,binEntropy_two_inv,
    show negMulLog (2:ℝ)⁻¹ = log 2 / 2 by rw [negMulLog,log_inv]; ring]
  rcases h with ⟨rfl,rfl⟩|⟨a,rfl⟩
  · linarith only [e,ln_two.1]
  linarith only [e,f,ln_two.1,a.1,mul_le_mul_of_nonneg_left ln_two.1 (show 0 ≤ r by
    linarith only [a.1])]

theorem Tariff.base (h : Tariff r L) : 0 ≤ FlagBound.residual r L (1 / 2) :=
  (residual_zero r L).symm.le.trans (h.quiet (by norm_num))

/-- The full-line credits which make the price of every charged
announcement exactly the cost of its opposite quiet line. -/
def rebate (K x r g : ℝ) := payment r (g*x) / (g*x) - K - log g

theorem touch (pos : 0 < g * x) : g * x * (K + log g + rebate K x r g) = payment r (g * x) := by
  unfold rebate
  linarith only [mul_div_cancel₀ (payment r (g*x)) pos.ne']

theorem quiet_touch {A : Side} (h : Tariff A.rate A.base) (hz : g * x ∈ Ioc (0 : ℝ) 0.118) :
    screen false (1 / 2) K x g (rebate K x A.rate g) A := by
  have e : x * g * (K + log g + rebate K x A.rate g - A.base) =
      FlagBound.residual A.rate A.base (g*x) := by
    rw [FlagBound.residual,← touch (K := K) hz.1]
    ring
  have mem : g*x ∈ Icc (0:ℝ) (1/2) := ⟨hz.1.le,by linarith only [hz.2]⟩
  change Quiet _ _ _ (x*g) (x*g*(K + log g + rebate K x A.rate g - A.base))
  rw [e,mul_comm x g]
  exact ⟨h.quiet (Ioc_subset_Icc_self hz),_,mem,le_rfl,le_rfl⟩

private theorem log_bottom (hz : 0.0192 ≤ z) : -4 ≤ log z := by
  have f := log_range (p := 0.0192) (a := -4) (b := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at f
  exact f.1.trans (log_le_log (by norm_num) (by norm_num at hz; exact hz))

theorem high_fee (hz : z ∈ Icc (0.0192 : ℝ) 0.118) (r0 : r ∈ Icc (0 : ℝ) 0.25) :
    payment r z ≤ 2.25*z := by
  have a : 0 < 1-z := by linarith only [hz.2]
  have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos a) a.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ a.ne'] at b
  have nn : 0 ≤ z := by linarith only [hz.1]
  have u : negMulLog (1-z) ≤ z := by rw [negMulLog]; linarith only [b]
  have d : negMulLog z ≤ 4*z := by
    rw [negMulLog]
    linarith only [mul_le_mul_of_nonneg_left (log_bottom hz.1) nn]
  rw [payment,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith only [u,mul_le_mul_of_nonneg_left (add_le_add d u) r0.1,
    mul_le_mul_of_nonneg_right r0.2 nn]

theorem low_fee (hz : z ∈ Icc (0 : ℝ) 0.118) (hr : 0 ≤ r) :
    z * 0.882 ≤ payment r z := by
  have a : 0 < 1-z := by linarith only [hz.2]
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos a) a.le
  have h := mul_nonneg hr (binEntropy_nonneg hz.1 (by linarith only [hz.2]))
  rw [payment,negMulLog]
  linarith only [b,h,mul_le_mul_of_nonneg_left hz.2 hz.1]

theorem rebate_bound (hx : x ∈ Icc (0.06 : ℝ) 0.07) (hg : g ∈ Icc (0.32 : ℝ) 1.68)
    (hr : r ∈ Icc (0 : ℝ) 0.25) (l : 0.84 ≤ K) : rebate K x r g ≤ 2.6 := by
  have a : g*x ∈ Icc (0.0192:ℝ) 0.118 :=
    ⟨(by norm_num : (0.0192:ℝ) ≤ 0.32*0.06).trans
      (mul_le_mul hg.1 hx.1 (by norm_num) (by linarith only [hg.1])),
     (mul_le_mul hg.2 hx.2 (by linarith only [hx.1]) (by norm_num)).trans (by norm_num)⟩
  have u := (div_le_iff₀ (by linarith only [a.1] : 0 < g*x)).mpr (high_fee a hr)
  have b : -1.14 ≤ log g := by
    have f := log_range (p := 0.32) (a := -1.14) (b := 0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    norm_num at f ⊢
    exact f.1.trans (log_le_log (by norm_num) (by linarith only [hg.1]))
  unfold rebate
  linarith only [b,u,l]

/-- Missing announcements on an almost full line can be charged
entirely to the entropy of its silent outcome. -/
theorem holes {w : ℝ} (lo : 0 ≤ w) (hi : w ≤ 0.06) :
    w * 2.6 ≤ negMulLog w := by
  rcases lo.eq_or_lt with eq|pos
  · simp [← eq]
  have a := log_range (p := 0.06) (a := -3) (b := -2.6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at a
  have u := (log_le_log pos (show w ≤ 3/50 by linarith)).trans a.2
  rw [negMulLog]
  linarith only [mul_le_mul_of_nonneg_left u pos.le]

end Anchor

end Rati.Condensation.NoisyParity.Masks.Binary
