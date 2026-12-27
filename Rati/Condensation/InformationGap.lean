/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DirectGap
import Rati.Condensation.InformationPin

/-!
# Information loss and the finite cost of exact inspection

A fixed loss of information incurs a uniform logarithmic lower
bound on every imperfect source. There is no limit on the target
alphabet or the two private masks.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

theorem deficit_price (no : ¬ HasPerfect x μ) {ε : ℝ}
    (a : mutualInfo μ.p K + ε ≤ singleRate μ x + info μ x) :
    singleRate μ x + retained μ x * ε ≤ directPrice μ x K := by
  have p := singleRate_pos μ x no
  have h := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr a) p.le
  have b := direct_deficit μ x K
  have y := mul_nonneg (sub_nonneg.mpr (direct_floor μ x K)) p.le
  rw [← le_sub_iff_add_le',retained,div_mul_eq_mul_div,
    div_le_iff₀ (add_pos_of_pos_of_nonneg p (privateSum_nonneg μ x))]
  linarith only [h,b,y]

theorem loss_gap (no : ¬ HasPerfect x μ) {ε : ℝ} (e : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {D : Type} [Fintype D] {K : Channel E D ℝ} {v : ℝ},
        mutualInfo μ.p K + ε ≤ singleRate μ x + info μ x → ExactCode μ x K n r v →
        singleRate μ x + c * modulus (r / (n : ℝ)) ≤ v := by
  obtain ⟨c,p,b⟩ := direct_gap no (mul_pos (retained_pos μ x no) e)
  exact ⟨c,p,fun {_ _} l k {_} _ {_ _} d => b l k (deficit_price no d)⟩

theorem loss_gap_on (no : ¬ HasPerfect x μ) {ε : ℝ} (e : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {D F Y : Type} [Fintype D] [Fintype F] {K : Channel E D ℝ} {v : ℝ}
        {ν : Law F} {z : F → Fin n → E} {h : ν.Push (μ.iid n) z} {y : Bool → F → Y},
        (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
        info ν y ≤ info (μ.iid n) (words n x) →
        mutualInfo μ.p K + ε ≤ singleRate μ x + info μ x → ExactCodeOn h y K r v →
        singleRate μ x + c * modulus (r / (n : ℝ)) ≤ v := by
  obtain ⟨c,p,b⟩ := direct_gap_on no (mul_pos (retained_pos μ x no) e)
  exact ⟨c,p,fun {_ _} l k {_ _ _} _ _ {_ _ _ _ _ _} f g d a =>
    b l k f g (deficit_price no d) a⟩

theorem entropy_pin (ν : Law F) (y : Bool → F → Y) (s : F → S) :
    singleRate ν y * (ν.H s - (singleRate ν y + info ν y)) ≤
      (objective ν y s - singleRate ν y) * (singleRate ν y + info ν y) := by
  have l : ν.given s (y false) ≤ objective ν y s := (le_max_left _ _).trans (le_max_left _ _)
  have r : ν.given s (y true) ≤ objective ν y s := (le_max_right _ _).trans (le_max_left _ _)
  have b := residual_slack ν y s (tension_le ν y s)
  have d : ν.H s - (singleRate ν y + info ν y) ≤
      (objective ν y s - residualInfo ν y s) + (objective ν y s - singleRate ν y) := by
    linarith only [joint_gap ν y s,l,r,hiddenEntropy_nonneg ν y s]
  linarith only [b,mul_le_mul_of_nonneg_left d (singleRate_nonneg ν y)]

theorem word_entropy_pin (x : Bool → E → X) (h : ν.Push (μ.iid n) z) (hn : 0 < n)
    (s : F → S) :
    singleRate μ x * (ν.H s - n * (singleRate μ x + info μ x)) ≤
      (objective ν (fun i => words n x i ∘ z) s - n * singleRate μ x) *
        (singleRate μ x + info μ x) := by
  have a := entropy_pin ν (fun i => words n x i ∘ z) s
  have d : singleRate ν (fun i => words n x i ∘ z) = n * singleRate μ x :=
    (singleRate_refinement _ (words n x) h (fun _ _ _ e => e) (info_pull h _).le).trans
      (singleRate_words μ x n)
  rw [d,info_pull h,info_words,← mul_add] at a
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  linarith only [a]

end Rati.Condensation.TwoReader.Experiment
