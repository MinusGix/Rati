/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordFirst

/-!
# Predicting the first winning length to within one position
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak
variable {k : ℕ} {n : Noise} {m : ℝ}

/-- An explicit cutoff is enough to make the uncertainty smaller
than the cost difference between successive word lengths. -/
private theorem tail_mass (hk : 16 ≤ k) : (k : ℝ)^2 * wordMass k ≤ 1/256 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [wordMass]
  | succ k hk ih =>
    have h : (k+1:ℝ)^2 ≤ 2*k^2 := by
      have t : (16:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [t,sq_nonneg ((k:ℝ)-2)]
    have p := (mass_range (k := k) (by omega)).1.le
    rw [Nat.cast_succ,show wordMass (k+1) = wordMass k * (1/2) by rw [wordMass,wordMass,pow_succ]]
    linarith only [ih,mul_le_mul_of_nonneg_right h p]

theorem tail_slack (hk : 16 ≤ k) (p : 0 < m) (a : m ≤ wordMass k) :
    slack k m ≤ 0.41 := by
  have h : (16:ℝ) ≤ k := by exact_mod_cast hk
  have b := mass_range (k := k) (by omega)
  have low : wordMass k ≤ 2⁻¹ := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show 1 ≤ k by omega)).trans_eq (by norm_num)
  have f := (binEntropy_strictMonoOn.monotoneOn ⟨p.le,a.trans low⟩ ⟨b.1.le,low⟩ a).trans
    (entropy_bounds (k := k) (by omega)).2
  have t : binEntropy m ≤ wordMass k * k :=
    f.trans (mul_le_mul_of_nonneg_left (by
      linarith only [h,mul_le_mul_of_nonneg_left ln_two.2 (Nat.cast_nonneg k)]) b.1.le)
  have u : k * binEntropy m ≤ 1/256 := by
    linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg k),tail_mass hk]
  have r : √(2*k*binEntropy m) ≤ 0.09 := (sqrt_le_left (by norm_num)).mpr
    (by linarith only [u])
  have s : √(√(2*k*binEntropy m)) ≤ 0.3 := (sqrt_le_left (by norm_num)).mpr
    (by linarith only [r])
  unfold slack
  dsimp
  linarith only [r,s,u,mul_le_mul_of_nonneg_right h (binEntropy_nonneg p.le (a.trans b.2.le))]

/-- Even if the report probability halves and another pair's worth
of information is available, falling short of the mark criterion
there implies that silence is optimal here. -/
theorem quiet_of_next (hk : 16 ≤ k) (p : 0 < m) (a : m ≤ wordMass k)
    (next : normalized n (k + 1) (m / 2) ≤ 1) : Quiet n k m := by
  have d : m ≤ 0.01 := by
    refine a.trans ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) hk).trans ?_)
    norm_num
  have r : m ∈ Ioo (0 : ℝ) 1 := ⟨p,by linarith only [d]⟩
  have b := log_le_log p a
  rw [log_mass] at b
  rw [normalized,log_div p.ne' two_ne_zero,← le_sub_iff_add_le,div_le_iff₀ (half_pos p),
    Nat.cast_succ] at next
  have j : k * information n < m * (1-log m)/2 := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ k+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_left next (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left b p.le,p]
  have g := log_neg p r.2
  apply quiet_of_slack n r
  linarith only [j,(small_entropy r).1,mul_le_mul_of_nonneg_left
    (tail_slack hk p a) (binEntropy_nonneg p.le r.2.le),
    mul_le_mul_of_nonneg_left d p.le,mul_neg_of_pos_of_neg p g,p]

/-- Locate the first winning length i by the first positive length
j at which the normalized budget reaches 1. For j ≥ 18 this leaves
only i = j − 1 or i = j. -/
def WithinOne (test : ℕ → ℝ) (i : ℕ) : Prop :=
  ∃ j, IsLeast {k | 0 < k ∧ 1 ≤ test k} j ∧ i ≤ j ∧ j ≤ max 17 (i+1)

private theorem locate {cost test : ℕ → ℝ} {i : ℕ} (f : First n cost i)
    (win : ∀ k, 0 < k → 1 ≤ test k → cost k < k * information n)
    (lose : ∀ k, 16 ≤ k → test (k + 1) ≤ 1 → cost k = k * information n) :
    WithinOne test i := by
  classical
  let d := max 16 i
  have t : 0 < d+1 ∧ 1 ≤ test (d+1) := by
    refine ⟨Nat.succ_pos _,le_of_not_gt fun a => ?_⟩
    exact ((f.2 d).mpr (le_max_right _ _)).ne (lose d (le_max_left _ _) a.le)
  have p : ∃ k, 0 < k ∧ 1 ≤ test k := ⟨_,t⟩
  obtain ⟨lo,hi⟩ := Nat.find_spec p
  have b : Nat.find p ≤ d+1 := Nat.find_min' p t
  refine ⟨Nat.find p,⟨⟨lo,hi⟩,fun _ h => Nat.find_min' p h⟩,
    (f.2 _).mp (win _ lo hi),?_⟩
  unfold d at b
  omega

theorem first_estimate {i : ℕ} (f : First n (blockValue (square n) read) i) :
    WithinOne (position n) i := by
  refine locate f (fun _ hk => (sharp_bracket n hk).2) ?_
  intro k hk h
  rw [position_eq,show wordMass (k+1) = wordMass k/2 by
    rw [wordMass,wordMass,pow_succ]; ring] at h
  have p : 0 < k := by omega
  exact no_gain n p (quiet_of_next hk (mass_range p).1 le_rfl h)

theorem masked_estimate {U V : Type} [Fintype U] [Fintype V] {α : Law U} {β : Law V}
    {i : ℕ} (f : First n (value n α β) i) :
    WithinOne (fun k => normalized n k (rarest α β k)) i := by
  refine locate f (fun _ hk => (masked_bracket α β n hk).2) ?_
  intro k hk h
  have p : 0 < k := by omega
  have a := rarest_range α β p
  rw [show rarest α β (k+1) = rarest α β k/2 by
    rw [rarest,rarest,wordMass,wordMass,pow_succ]; ring] at h
  refine masked_quiet n α β ⟨a.1,a.2.trans_lt (mass_range p).2⟩ ?_ ?_
    (quiet_of_next hk a.1 a.2 h)
  · exact fun u => mul_le_mul_of_nonneg_left (least_left α β u) (mass_range p).1.le
  exact fun v => mul_le_mul_of_nonneg_left (least_right α β v) (mass_range p).1.le

end Rati.Condensation.NoisyParity.Words.Silence
