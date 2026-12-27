/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityShellLaw
import Rati.Condensation.Capped

/-!
# A mixture of bounded word laws with exact spike marginals

Averaging over the hidden orientations restores the source at
each individual word. The density bound is only a polynomial
factor above the exponential of the one-letter information.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Counts
open Real Set TwoReader Masks Rati.Learning Law Law.Shell Words.Order

open Marginal

variable (p : Noise) {n : ℕ}
variable {R : ℝ} {d : ℕ → ℕ → ℝ}
    {h : Fin n → Bool} {w : Fin n → State}

def mass (d : ℕ → ℕ → ℝ) (h : Fin n → Bool) (w : Fin n → State) :=
  ((square p).iid n).p w * weights d (agree w) (favor h w)

theorem mass_source (b : Bounded (uniform Bool) n R d) (w : Fin n → State) :
    ((uniform Bool).iid n).p.expect (fun h => mass p d h w) = ((square p).iid n).p w := by
  unfold mass
  rw [ProbDist.expect_const_mul]
  have l : ((uniform Bool).iid n).p.expect (fun h => weights d (agree w) (favor h w)) = 1 :=
    ((favor_law w).expect (weights d (agree w))).trans (b.normalized _)
  rw [l,mul_one]

theorem mass_letter (b : Bounded (uniform Bool) n R d)
    (e : reward (flag p) (uniform Bool) n d = n * ((flag p).p true * bias p))
    (h : Fin n → Bool) (i : Fin n) (g : State → ℝ) :
    (∑ w, mass p d h w * g (w i)) = (raised p (h i)).p.expect g := by
  have l := square_mean p h (fun w => weights d (agree w) (favor h w) * g (w i))
  simp only [agree_make,favor_make] at l
  simp only [mass,mul_assoc]
  exact l.trans ((b.letter fair e i (fun z x => g (letter (h i) z x))).trans
    (raised_formula p (h i) g))

theorem mass_bound (b : Bounded (uniform Bool) n R d)
    (h : Fin n → Bool) (w : Fin n → State) :
    mass p d h w ∈ Icc 0 (R * ((square p).iid n).p w) := by
  obtain ⟨v,y⟩ := b.mem _ (active_bound (agree w)) (count (active (agree w)) (favor h w))
  have l := ((square p).iid n).p.nonneg w
  exact ⟨mul_nonneg l v,(mul_le_mul_of_nonneg_left y l).trans_eq (mul_comm _ _)⟩

theorem capped (b : Ready ((flag p).p true) (bias p) n) :
    ∃ q : (Fin n → Bool) → (Fin n → State) → ℝ,
      Capped (uniform Bool) (raised p) (square p) 1
        (exp (n * common p + Shell.fee (1-p.p) (bias p) * logSize n)) q := by
  obtain ⟨d,v,t⟩ := exists_weights (parameters p) b (bias_mem p).1 fair
  rw [budget,flag_true,level_eq] at v
  refine ⟨mass p d, mass_bound p v, fun h => ?_,mass_source p v⟩
  exact Agree.of_letters (p := raised p ∘ h) b.pos (mass_letter p v t h)

end Rati.Condensation.NoisyParity.Words.Counts
