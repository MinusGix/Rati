/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ScorePortion

/-!
# A finite succession of balanced score cutoffs

Use the first portion half of the time. Recurse on the remaining
half with a higher ceiling. Once the score cutoff covers all words,
the entire remainder is one portion. A geometric average pays for
both the layer choice and any cost affine in the layer number.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E I : Type} [Fintype E] {n r : ℕ} {η B C V : ℝ}
    {μ : Law E} {a b : (Fin n → E) → ℝ} {f : Fin n → E → ℝ}

def scoreFee (n : ℕ) (η B C V : ℝ) := cutoff n η B C V + 3 * log (2*V)

def averagePortions (d a : I → (Fin n → E) → ℝ) :=
  fun i y => (d i y + a i y) / 2

private theorem fee_step (n : ℕ) (η B C : ℝ) (h : 1 ≤ V) :
    scoreFee n η B C (4 * V) = scoreFee n η B C V +
      (n * (1+2*B^2) * (2 * log 4) * √η + 3 * log 4) := by
  have p := zero_lt_one.trans_le h
  simp only [scoreFee,cutoff,deviation,level,log_mul (by norm_num : (2:ℝ) ≠ 0)
    (show 4 * V ≠ 0 by positivity),log_mul (by norm_num : (2:ℝ) ≠ 0) p.ne',
    log_mul (by norm_num : (4:ℝ) ≠ 0) p.ne']
  ring

theorem score_layers {f : I → Fin n → E → ℝ} (s : Scale n r η)
    (c : 1 ≤ C) (u : ∀ y, 1 ≤ C * μ.p y)
    (m : ∀ i j, μ.p.expect (f i j) = 0) (b : ∀ i j x, |f i j x| ≤ B)
    (P : (I → (Fin n → E) → ℝ) → ℝ → Prop) (L : ℝ)
    (mono : ∀ {a l t}, P a l → l ≤ t → P a t)
    (mix : ∀ {a d l t}, P a l → P d t → P (averagePortions a d) (log 2 + (l + t) / 2))
    (part : ∀ V, 1 ≤ V → ∀ a, (∀ i, PortionScore μ (f i) r V (cutoff n η B C V) (a i)) →
      P a (L + scoreFee n η B C V)) :
    P (fun _ _ => 1) (L + scoreFee n η B C 4 + 2 * log 2) := by
  have p : 0 < log 4 := log_pos (by norm_num)
  have two : 0 < log 2 := log_pos (by norm_num)
  have o := sqrt_pos.mpr s.mem.1
  obtain ⟨k,l⟩ := exists_nat_gt (1 / (2 * log 4 * √η))
  suffices w : ∀ V, 1 ≤ V → ∀ a : I → (Fin n → E) → ℝ,
      (∀ i, Remainder (fun _ => μ) r V (a i)) → ∀ t : ℕ,
      1 ≤ (level C V + t * (2 * log 4)) * √η →
        P a (L + scoreFee n η B C (4*V) + 2*log 2) by
    rw [← mul_one (4:ℝ)]
    apply w 1 le_rfl _ (fun i => Remainder.one _ _) k
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2 * log 4 * √η)).mp l,
      mul_nonneg (zero_le_two.trans (level_two c le_rfl)) o.le]
  intro V h a q t
  induction t generalizing V a with
  | zero =>
    intro y
    simp only [Nat.cast_zero,zero_mul,add_zero] at y
    refine mono (part V h a (fun i => (q i).scored_all h y (b i))) ?_
    rw [fee_step n η B C h]
    exact le_trans (le_add_of_nonneg_right (by positivity) : L + scoreFee n η B C V ≤
      L + scoreFee n η B C V + (n * (1+2*B^2) * (2 * log 4) * √η + 3 * log 4))
      (by linarith only [two])
  | succ t ih =>
    intro y
    choose d layer rest using fun i => (q i).scored s h c u (m i) (b i)
    have h' : 1 ≤ 4*V := by linarith only [h]
    have k' : 1 ≤ (level C (4*V) + t * (2 * log 4)) * √η := by
      unfold level at y ⊢
      rw [log_mul (by norm_num) (zero_lt_one.trans_le h).ne']
      push_cast at y
      linarith only [y]
    have b' := ih (V := 4*V) h' (a := fun i x => 2*a i x - d i x) rest k'
    have z := mix (part V h d layer) b'
    rw [show averagePortions d (fun i x => 2*a i x - d i x) = a by
      funext i x; unfold averagePortions; ring] at z
    refine mono z ?_
    rw [fee_step n η B C h',fee_step n η B C h]
    linarith only

end Rati.Condensation.Law.Marginal
