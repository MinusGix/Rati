/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWindowTail

/-!
# A sharp entropy lower bound for interval coverage

Stop halving when the residual target lies in (δ, 2δ]. There
is one idle atom, one per full halving, and a final atom that
pays for the remainder.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open EventGrid Filter Topology

variable {U : Type} [Fintype U] {μ : Law U} {δ t : ℝ} {k j : ℕ}

/-- Entropy contribution of an unnormalized geometric sequence
of total mass t with successive ratio one half. -/
def geometric (t : ℝ) := negMulLog t + t * (2 * log 2)

theorem geometric_step (t : ℝ) : geometric t = negMulLog (t / 2) + geometric (t / 2) := by
  have a := negMulLog_mul (t/2) 2
  rw [div_mul_cancel₀ _ (by norm_num),show negMulLog 2 = -2 * log 2 from rfl] at a
  unfold geometric
  linarith only [a]

/-- The last split is truncated so the shortfall is exactly δ. -/
def ending (t δ : ℝ) (k : ℕ) :=
  geometric t - geometric (t / 2 ^ k) + negMulLog (t / 2 ^ k - δ)

def windowPrice (t δ : ℝ) (k : ℕ) :=
  negMulLog (1 - (t - δ)) + ending t δ k

/-- k full halvings, then one final positive atom of mass at most δ. -/
def Cut (t δ : ℝ) (k : ℕ) :=
  δ < t / 2 ^ k ∧ t / 2 ^ (k + 1) ≤ δ

theorem halving_limit (t : ℝ) :
    Tendsto (fun k : ℕ => t / 2 ^ k) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (2:ℝ)⁻¹) (by norm_num)).const_mul t

theorem cut_exists (d : 0 < δ) (h : δ < t) : ∃ k, Cut t δ k := by
  classical
  have hit : ∃ j : ℕ, t / 2 ^ j ≤ δ := ((halving_limit t).eventually_lt_const d).exists.imp
    fun _ a => a.le
  have pos : Nat.find hit ≠ 0 := fun e => h.not_ge (by simpa [e] using Nat.find_spec hit)
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  exact ⟨k,lt_of_not_ge (Nat.find_min hit (by omega : k < Nat.find hit)),
    by simpa only [e] using Nat.find_spec hit⟩

theorem halving_anti (h : 0 ≤ t) : Antitone (fun k : ℕ => t / 2 ^ k) :=
  fun _ _ le => div_le_div_of_nonneg_left h (by positivity)
    (pow_le_pow_right₀ (by norm_num) le)

theorem Cut.paid (g : Cut t δ k) (h : 0 ≤ t) (a : j ≤ k) :
    residual t δ j = t / 2 ^ j - δ :=
  max_eq_right (sub_nonneg.mpr (g.1.le.trans (halving_anti h a)))

theorem Cut.spent (g : Cut t δ k) (h : 0 ≤ t) (a : k < j) : residual t δ j = 0 :=
  max_eq_left (sub_nonpos.mpr ((halving_anti h a).trans g.2))

theorem Window.size (w : Window μ t δ) (h : t ∈ Icc (0 : ℝ) (1 / 2)) (g : Cut t δ k) :
    k + 2 ≤ Fintype.card U :=
  Nat.lt_of_not_ge fun small => g.1.not_ge (w.shortfall h small)

theorem Window.entropy (w : Window μ t δ) (h : t ∈ Icc (0 : ℝ) (1 / 2)) (g : Cut t δ k) :
    windowPrice t δ k ≤ μ.H id := by
  let F (j : ℕ) := if j ≤ k then geometric (t/2^j) - geometric (t/2^k) +
      negMulLog (t/2^k - δ) else 0
  have stop (j : ℕ) (a : residual t δ j = 0) : F j ≤ 0 := by
    rcases le_or_gt j k with le|lt
    · rw [g.paid h.1 le] at a
      exact ((sub_pos.mpr (g.1.trans_le (halving_anti h.1 le))).ne' a).elim
    simp [F,lt.not_ge]
  have step (j : ℕ) : F j ≤
      negMulLog (residual t δ j - residual t δ (j+1)) + F (j+1) := by
    rcases lt_trichotomy j k with lt|rfl|lt
    · rw [g.paid h.1 lt.le,g.paid h.1 lt]
      simp only [F,ite_eq_left lt.le,ite_eq_left (Nat.succ_le_of_lt lt)]
      rw [pow_succ,← div_div,show t / 2^j - δ - (t / 2^j / 2 - δ) = t / 2^j / 2 by ring]
      linarith only [geometric_step (t/2^j)]
    · rw [g.paid h.1 le_rfl,g.spent h.1 (Nat.lt_succ_self _)]
      simp [F]
    rw [g.spent h.1 lt,g.spent h.1 (Nat.lt_succ_of_lt lt)]
    simp [F,lt.not_ge,(Nat.lt_succ_of_lt lt).not_ge]
  have a := tail_entropy (w.tail_bound h) F stop step
  rw [g.paid h.1 (Nat.zero_le _)] at a
  simpa [F,windowPrice,ending] using a

end Rati.Condensation.NoisyParity.Masks.Stability
