/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWeakSignal
import Rati.Condensation.ParitySpectrum

/-!
# A rare event in a noisy parity table

Rows and columns can be split arbitrarily. Only the fair bit carried by
each report enters the likelihood ratio. The rare event will be every
label other than a chosen frequent label.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning

section

variable {A : Type} [Fintype A] (μ : ProbDist A ℝ)

theorem mean_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ μ.expect f :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (μ.nonneg a) (h a))

theorem mean_abs {f g : A → ℝ} (h : ∀ a, |f a| ≤ g a) : |μ.expect f| ≤ μ.expect g := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul, abs_of_nonneg (μ.nonneg a)]
  exact mul_le_mul_of_nonneg_left (h a) (μ.nonneg a)

theorem fair_mean (x : Axis A) (f : Bool → ℝ) :
    x.marginal.p.expect (fun i => f (x.bit i)) = (f false + f true) / 2 := by
  rw [ProbDist.expect, ← x.marginal.group_on x.bit Finset.univ (fun _ => Finset.mem_univ _) f,
    Fintype.sum_bool, x.fair, x.fair]
  ring

end

structure RareEvent (n : Noise) (I J : Type) [Fintype I] [Fintype J] where
  x : Axis I
  y : Axis J
  d : I × J → ℝ
  binary : ∀ w, d w = 0 ∨ d w = 1

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

def swap : RareEvent n J I := ⟨E.y, E.x, fun w => E.d w.swap, fun w => E.binary w.swap⟩

abbrev P := (Axis.table n E.x E.y).p

def spin (i : I) := NoisyParity.sign (E.x.bit i)

def ratio (w : I × J) := 4 * cell n (E.x.bit w.1) (E.y.bit w.2)

theorem unit_spin (i : I) : |E.spin i| = 1 := by
  simp only [spin, NoisyParity.sign]
  split <;> norm_num

theorem spin_sq (i : I) : E.spin i * E.spin i = 1 := by
  simp only [spin, NoisyParity.sign]
  split <;> norm_num

theorem spin_mean : E.x.marginal.p.expect E.spin = 0 := by
  refine (fair_mean E.x NoisyParity.sign).trans ?_
  norm_num [NoisyParity.sign]

theorem ratio_eq (w : I × J) :
    E.ratio w = 1 + corr n * E.spin w.1 * E.swap.spin w.2 := by
  suffices ∀ a b : Bool, 4 * cell n a b =
      1 + corr n * NoisyParity.sign a * NoisyParity.sign b from this _ _
  rintro (_|_) (_|_) <;> norm_num [cell, corr, NoisyParity.sign] <;> ring

theorem ratio_mem (w : I × J) : E.ratio w ∈ Icc (1 - corr n) (1 + corr n) := by
  simp only [ratio, cell, corr, mem_Icc]
  split <;> constructor <;> linarith [n.small]

theorem ratio_pos (w : I × J) : 0 < E.ratio w :=
  (sub_pos.mpr (corr_lt n)).trans_le (E.ratio_mem w).1

theorem ratio_swap (w : I × J) : E.swap.ratio w.swap = E.ratio w := by
  simp [ratio, swap, cell, eq_comm]

theorem P_eq (w : I × J) :
    E.P w = E.x.marginal.p w.1 * E.y.marginal.p w.2 * E.ratio w := rfl

/-- The conditional law of the column given one row. -/
def cond (i : I) : ProbDist J ℝ where
  prob := fun j => E.y.marginal.p j * E.ratio (i,j)
  nonneg j := mul_nonneg (E.y.marginal.p.nonneg _) (E.ratio_pos _).le
  sum_eq_one := by
    change E.y.marginal.p.expect (fun j => E.ratio (i,j)) = 1
    simp only [ratio_eq, ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul]
    rw [show E.y.marginal.p.expect E.swap.spin = 0 from E.swap.spin_mean, mul_zero, add_zero]

theorem cond_eq (i : I) (j : J) : E.cond i j = E.y.marginal.p j * E.ratio (i,j) := rfl

theorem mean_swap (f : J × I → ℝ) :
    E.swap.P.expect f = E.P.expect (fun w => f w.swap) :=
  ((Axis.swap n E.x E.y).expect f).symm

theorem mean_row (f : I × J → ℝ) : E.P.expect f =
    E.x.marginal.p.expect (fun i => (E.cond i).expect (fun j => f (i,j))) := by
  simp only [ProbDist.expect, Fintype.sum_prod_type, P_eq, cond_eq, Finset.mul_sum, mul_assoc]

theorem mean_fst (f : I → ℝ) :
    E.P.expect (fun w => f w.1) = E.x.marginal.p.expect f :=
  (Axis.fst n E.x E.y).expect f

theorem mean_snd (f : J → ℝ) :
    E.P.expect (fun w => f w.2) = E.y.marginal.p.expect f :=
  (Axis.snd n E.x E.y).expect f

theorem cond_upper (i : I) {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) :
    (E.cond i).expect f ≤ 2 * E.y.marginal.p.expect f := by
  rw [← ProbDist.expect_const_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [cond_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((E.ratio_mem (i,j)).2.trans (by linarith [corr_lt n])) (hf j)) (E.y.marginal.p.nonneg j)

theorem cond_eq_mean (i : I) (f : J → ℝ) :
    (E.cond i).expect f = E.y.marginal.p.expect f +
      corr n * E.spin i * E.y.marginal.p.expect (fun j => E.swap.spin j * f j) := by
  simp only [ProbDist.expect, cond_eq, ratio_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem cond_info (i : I) :
    (E.cond i).expect (fun j => log (E.ratio (i,j))) = information n := by
  simp only [ProbDist.expect, cond_eq, mul_assoc]
  let f := fun b => 4 * cell n (E.x.bit i) b * log (4 * cell n (E.x.bit i) b)
  change E.y.marginal.p.expect (fun j => f (E.y.bit j)) = _
  rw [fair_mean, info_eq]
  dsimp [f, cell]
  cases E.x.bit i <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    show 4 * ((1-n.p) / 2) = 1 + corr n by unfold corr; ring,
    show 4 * (n.p / 2) = 1 - corr n by unfold corr; ring]
  ring

theorem mean_info : E.P.expect (fun w => log (E.ratio w)) = information n := by
  simp only [mean_row, cond_info, ProbDist.expect_const]

def mass := E.P.expect E.d

/-- Conditional probability of the rare event in row i. -/
def freq (i : I) := (E.cond i).expect (fun j => E.d (i,j))

theorem d_mem (w : I × J) : E.d w ∈ Icc (0 : ℝ) 1 := by
  rcases E.binary w with h | h <;> simp [h]

theorem freq_mem (i : I) : E.freq i ∈ Icc (0 : ℝ) 1 :=
  ⟨mean_nonneg _ (fun j => (E.d_mem (i,j)).1),
    ((E.cond i).expect_mono (fun j => (E.d_mem (i,j)).2)).trans_eq ((E.cond i).expect_const 1)⟩

theorem mass_nonneg : 0 ≤ E.mass := mean_nonneg _ (fun w => (E.d_mem w).1)

theorem mass_swap : E.swap.mass = E.mass := by rw [mass, mean_swap]; rfl

theorem mean_freq : E.x.marginal.p.expect E.freq = E.mass := (E.mean_row E.d).symm

theorem mean_d (f : I → ℝ) : E.P.expect (fun w => E.d w * f w.1) =
    E.x.marginal.p.expect (fun i => E.freq i * f i) := by
  rw [mean_row]
  simp only [ProbDist.expect_mul_const, freq]

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
