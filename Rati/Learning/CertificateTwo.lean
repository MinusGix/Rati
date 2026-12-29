/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateRich
import Rati.Learning.CertificateOverlap

/-!
# Two labels prevent the simultaneous costs

If both labels can appear on false, the target vanishes.
Otherwise the first negative example identifies the whole
false-input law. Use the empirical fraction of the other label,
setting the estimate to zero if both labels have been seen.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

open CountSimulation
variable {Y : Type*} [Fintype Y] {d r : ℝ} {m n : ℕ}

theorem relabel (e : Y ≃ Bool) (h : Achievable Bool d m n r) :
    Achievable Y d m n r := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun w v => f (e ∘ w) (e ∘ v),fun K hK => ?_⟩
  let L : Channel Bool Bool ℝ := ⟨fun b => (K b).map e⟩
  have he (b i : Bool) : L b i = K b (e.symm i) := by
    change (K b).map e i = _
    rw [map_apply,Finset.sum_eq_single_of_mem (e.symm i) (Finset.mem_univ _)]
    · rw [ite_eq_left (e.apply_symm_apply _)]
    intro j _ hj
    exact ite_eq_right fun he => hj (e.injective (he.trans (e.apply_symm_apply _).symm))
  have hl : Floor (L false) d := by
    intro i
    rw [he]
    exact hK _
  have hc : certified L true = certified K true := by
    rw [certified,certified]
    simpa only [he] using (e.symm.sum_comp fun i =>
      if K (!true) i = 0 then K true i else 0)
  have hh := hf L hl
  rw [sampleLoss,hc] at hh
  simp only [L,← iid_map,expect_map] at hh
  exact hh

theorem two_upper (hY : Fintype.card Y = 2) (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hm : 0 < m) (hn : 0 < n) :
    Achievable Y d m n (max ((1-d)^m) (1/(4*n))) := by
  obtain ⟨e⟩ := Fintype.card_eq.mp (hY.trans Fintype.card_bool.symm)
  apply relabel e
  refine ⟨Binary.use (Binary.linear 0),fun K h =>
    Binary.bound hm h (fun Q => le_max_of_le_right ?_) fun p hp v => le_max_of_le_left ?_⟩
  · rw [Binary.base_error Q hn]
    have ht : coinVar (Q true) ≤ 1/4 := by
      unfold coinVar
      linarith only [sq_nonneg (Q true-1/2)]
    unfold Binary.slack
    field_simp
    linarith only [ht]
  have h₁ := pow_le_pow_left₀ (hd.1.le.trans hp.1) hp.2 m
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 1-p by linarith only [hd.1,hp.2])
    (sub_le_sub_left hp.1 1) m
  have he : Binary.linear 0 (Binary.flipWord v) = 1 - Binary.linear 0 v := by
    unfold Binary.linear
    rw [Binary.flip_count,mul_sub,div_mul_cancel₀ _ (by positivity)]
    ring
  have hu (w : Word n) : 0 ≤ Binary.linear 0 w := by
    unfold Binary.linear
    rw [count_eq]
    norm_num
    positivity
  have hl : Binary.linear 0 v ^ 2 + Binary.linear 0 (Binary.flipWord v) ^ 2 ≤ 1 := by
    have ht := mul_nonneg (hu v) (hu (Binary.flipWord v))
    rw [he] at ht ⊢
    linarith only [ht]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))).trans ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right (pow_nonneg (by linarith only [hd.2]) _) hl

theorem two_lower [Nontrivial Y] (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hn : 0 < n) (hs : n * (1 - d) ^ m < 1 / 2) (h : Achievable Y d m n r) :
    max ((1-d)^m) (1/(4*n)) ≤ ratio n * r := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (both_lower hd hn f hf)
  have hr : 0 ≤ ratio n := by unfold ratio; positivity
  have hp : 0 < (n:ℝ) := by positivity
  have hu : 0 ≤ 1-d := by linarith only [hd.2]
  have ht : √((1-d)^m) ≤ 1 / √(n:ℝ) := by
    rw [le_div_iff₀ (by positivity),← sqrt_mul (pow_nonneg hu _),sqrt_le_one,mul_comm]
    linarith only [hs]
  refine max_le (le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hr))
    (le_trans ?_ (mul_le_mul_of_nonneg_left h₂ hr))
  · rw [← balanced (by linarith only [hd.2] : d ≤ 1),← mul_assoc,ratio,← mul_pow]
    have hz : 1 ≤ (1 + 1/√(n:ℝ)) * weight d m := by
      rw [weight,← mul_div_assoc,mul_one,one_le_div (by positivity)]
      exact add_le_add_right ht _
    exact le_mul_of_one_le_left (pow_nonneg hu _) (one_le_pow₀ hz)
  rw [CoinRisk.price,← ratio_eq hn]
  apply le_of_eq
  have hz : 0 < ratio n := by unfold ratio; positivity
  field_simp

end Rati.Learning.SampleConversion.BinarySource.Calibration
