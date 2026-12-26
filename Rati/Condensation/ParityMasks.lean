/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOptimum

/-!
# Noisy parity with arbitrary independent private masks

The reports are (B,U) and (C,V). The fair bit B flips with probability p
to give C. U and V have independent finite laws, independent of (B,C).
An event of U can be used to disclose a rare occurrence of B = true.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real TwoReader

abbrev World (U V : Type) := (Bool × U) × (Bool × V)

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  p := Rati.Learning.ProbDist.uniform
  pos _ := by
    rw [Rati.Learning.ProbDist.uniform_apply]
    positivity

variable {U V : Type}

/-- The tags put the two report types in a common alphabet for `TwoReader`. -/
def obs (i : Bool) (w : World U V) : (Bool × U) ⊕ (Bool × V) :=
  if i then .inr w.2 else .inl w.1

/-- Disclose a positive left parity only on a designated left mask event. -/
def flag (keep : U → Bool) (w : World U V) : Bool := w.1.1 && keep w.1.2

variable [Fintype U] [Fintype V] (n : Noise) (μ : Law U) (ν : Law V)

def cell (b c : Bool) := (if b = c then 1 - n.p else n.p) / 2

private theorem sum_right (b : Bool) : (∑ c, cell n b c) = 1 / 2 := by
  cases b <;> simp [cell] <;> ring

private theorem sum_left (c : Bool) : (∑ b, cell n b c) = 1 / 2 := by
  cases c <;> simp [cell] <;> ring

private theorem cell_pos (b c : Bool) : 0 < cell n b c := by
  unfold cell
  split <;> linarith [n.pos, n.small]

private theorem row_sum (x : Bool × U) :
    (∑ y : Bool × V, cell n x.1 y.1 * μ.p x.2 * ν.p y.2) = μ.p x.2 / 2 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ν.p.sum_eq_one, mul_one, ← Finset.sum_mul, sum_right]
  ring

/-- The full positive product table. The two mask laws may differ. -/
def law : Law (World U V) where
  p := {
    prob := fun w => cell n w.1.1 w.2.1 * μ.p w.1.2 * ν.p w.2.2
    nonneg := fun w =>
      (mul_pos (mul_pos (cell_pos n _ _) (μ.pos _)) (ν.pos _)).le
    sum_eq_one := by
      rw [Fintype.sum_prod_type]
      simp_rw [row_sum]
      rw [Fintype.sum_prod_type]
      norm_num [Fintype.sum_bool, ← Finset.sum_div, μ.p.sum_eq_one] }
  pos := fun w => mul_pos (mul_pos (cell_pos n _ _) (μ.pos _)) (ν.pos _)

theorem law_apply (w : World U V) :
    (law n μ ν).p w = cell n w.1.1 w.2.1 * μ.p w.1.2 * ν.p w.2.2 := rfl

theorem left_mass (x : Bool × U) : (law n μ ν).mass Prod.fst x = μ.p x.2 / 2 := by
  rw [Law.mass, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simpa only [↓reduceIte, law_apply] using row_sum n μ ν x
  · exact fun x' _ ne => by simp [ne]
  · simp

theorem right_mass (y : Bool × V) : (law n μ ν).mass Prod.snd y = ν.p y.2 / 2 := by
  rw [Law.mass, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
  · simp only [↓reduceIte, law_apply]
    rw [← Finset.sum_mul, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, μ.p.sum_eq_one, mul_one, sum_left]
    ring
  · exact fun y' _ ne => by simp [ne]
  · simp

/-- Expectations of functions which ignore the masks. -/
theorem expect_bits (f : Bool → Bool → ℝ) :
    (law n μ ν).p.expect (fun w => f w.1.1 w.2.1) = ∑ b, ∑ c, cell n b c * f b c := by
  rw [Rati.Learning.ProbDist.expect, Fintype.sum_prod_type]
  simp_rw [law_apply, Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, ν.p.sum_eq_one, mul_one]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, μ.p.sum_eq_one, mul_one]

theorem info_eq : info (law n μ ν) obs = log 2 - binEntropy n.p := by
  let ρ := law n μ ν
  have left : ρ.H (obs false) = ρ.H Prod.fst := ρ.H_congr (by simp [obs])
  have right : ρ.H (obs true) = ρ.H Prod.snd := ρ.H_congr (by simp [obs])
  have both : ρ.joint obs Finset.univ = ρ.H id := by
    apply ρ.H_congr
    intro u v
    rw [block_eq]
    refine ⟨fun h => ?_, fun h i _ => congrArg (obs i) h⟩
    exact Prod.ext (Sum.inl.inj (h false (Finset.mem_univ _)))
      (Sum.inr.inj (h true (Finset.mem_univ _)))
  rw [info, left, right, both]
  calc
    _ = ρ.p.expect (fun w => log (4 * cell n w.1.1 w.2.1)) := by
      rw [Law.H, Law.H, Law.H, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [id_eq, ρ.push_id w, left_mass, right_mass, law_apply]
      dsimp only
      have cx := (cell_pos n w.1.1 w.2.1).ne'
      have ux := (μ.pos w.1.2).ne'
      have vy := (ν.pos w.2.2).ne'
      rw [log_div ux (by norm_num), log_div vy (by norm_num), log_mul (mul_ne_zero cx ux) vy,
        log_mul cx ux, log_mul (by norm_num) cx, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
      ring
    _ = _ := by
      rw [expect_bits n μ ν (fun b c => log (4 * cell n b c))]
      norm_num [Fintype.sum_bool, cell, ← n.binary_eq, Noise.binaryEntropy,
        show 4 * ((1 - n.p) / 2) = 2 * (1 - n.p) by ring,
        show 4 * (n.p / 2) = 2 * n.p by ring]
      rw [log_mul (by norm_num) (by linarith [n.small]), log_mul (by norm_num) n.pos.ne']
      ring

private theorem right_average (f : Bool → ℝ) :
    (∑ y, (law n μ ν).mass Prod.snd y * f y.1) = (f false + f true) / 2 := by
  rw [Fintype.sum_prod_type]
  simp only [right_mass, ← Finset.sum_mul, ← Finset.sum_div, ν.p.sum_eq_one, Fintype.sum_bool]
  ring

variable (keep : U → Bool)

/-- Joint mass of a left disclosure and a specified right report. -/
theorem flag_joint (y : Bool × V) :
    (law n μ ν).mass (fun w => (flag keep w, w.2)) (true, y) =
      (law n μ ν).mass Prod.snd y * (2 * cell n true y.1 * μ.mass keep true) := by
  rw [right_mass, Law.mass, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [flag, Bool.true_and, Prod.mk.injEq, and_true, law_apply, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, Law.mass, Finset.mul_sum,
      mul_ite, mul_zero]
    apply Finset.sum_congr rfl
    intro u _
    cases keep u <;> simp
    ring
  · exact fun y' _ ne => by simp [ne]
  · simp

theorem flag_mass : (law n μ ν).mass (flag keep) true = μ.mass keep true / 2 := by
  have total : (law n μ ν).mass (flag keep) true =
      ∑ y, (law n μ ν).mass (fun w => (flag keep w, w.2)) (true, y) := by
    unfold Law.mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single w.2]
    · by_cases h : flag keep w = true <;> simp [h]
    · exact fun y _ ne => by simp [Ne.symm ne]
    · simp
  rw [total]
  simp_rw [flag_joint]
  rw [right_average n μ ν (fun c => 2 * cell n true c * μ.mass keep true)]
  norm_num [cell]
  ring

theorem flag_left : (law n μ ν).given (flag keep) (obs false) = 0 := by
  apply (Law.given_zero_iff _ _ _).mpr
  intro w z he
  simp only [obs, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at he
  rw [flag, flag, he]

/-- Entropy of a left disclosure given the entire right report. -/
def side (p q : ℝ) := (binEntropy (p * q) + binEntropy ((1 - p) * q)) / 2

theorem flag_right :
    (law n μ ν).given (flag keep) (obs true) = side n.p (μ.mass keep true) := by
  let ρ := law n μ ν
  have eq : ρ.given (flag keep) (obs true) = ρ.given (flag keep) Prod.snd := by
    apply le_antisymm
    · exact ρ.given_le _ fun _ _ e => Sum.inr.inj e
    · exact ρ.given_le _ fun _ _ e => congrArg Sum.inr e
  rw [eq, ρ.given_binary _ _ _ (flag_joint n μ ν keep),
    right_average n μ ν (fun c => binEntropy (2 * cell n true c * μ.mass keep true))]
  norm_num [side, cell, mul_div_cancel₀]

/-- All three excesses are attained by raw private reports. -/
def cost (p q : ℝ) := max (side p q) (log 2 - binEntropy p + side p q - binEntropy (q / 2))

theorem flag_cost :
    worst (law n μ ν) obs (raw obs (flag keep)) = cost n.p (μ.mass keep true) := by
  have pos : 0 ≤ (law n μ ν).given (flag keep) (obs true) :=
    sub_nonneg.mpr ((law n μ ν).H_mono fun _ _ e => congrArg Prod.snd e)
  rw [raw_worst, objective, flag_left, max_eq_right pos, info_eq, add_zero,
    flag_right, Law.H_binary, flag_mass, cost]

end Rati.Condensation.NoisyParity.Masks
