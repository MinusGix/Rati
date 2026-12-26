/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityValue

/-! # The sharp spectral gap of the masked parity experiment -/

noncomputable section
namespace Rati.Condensation.NoisyParity
open Rati.Learning

def sign (b : Bool) : ℝ := if b then -1 else 1
def signal (w : World) := sign (left w)
def consensus (w : World) := sign (left w) + sign (right w)

def readers : Law Bool :=
  ⟨⟨fun _ => 1 / 2, by intro; norm_num, by rw [Fintype.sum_bool]; norm_num⟩,
    by intro; norm_num⟩

namespace Noise
variable (n : Noise)

/-- One step keeps either full two-bit report with equal probability. -/
def step (f : World → ℝ) (w : World) :=
  (n.law.predict Prod.fst f w.1 + n.law.predict Prod.snd f w.2) / 2

def graph := n.law.conductance obs readers

theorem graph_apply (f : World → ℝ) (x : World) :
    ∑ y, n.graph x y * f y = n.law.p x * n.step f x := by
  unfold graph Law.conductance
  simp only [Fintype.sum_bool, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, Law.flow_apply]
  change 1 / 2 * (n.law.p x * n.law.predict Prod.snd f x.2) +
    1 / 2 * (n.law.p x * n.law.predict Prod.fst f x.1) = _
  unfold step
  ring

theorem energy_step (f : World → ℝ) :
    energy n.graph f = 2 * n.law.p.expect (fun x => f x ^ 2 - n.step f x * f x) := by
  have h : energy n.graph f =
      (energy (n.law.flow Prod.snd) f + energy (n.law.flow Prod.fst) f) / 2 := by
    simp only [energy, graph, Law.conductance, Fintype.sum_bool, ← Finset.sum_add_distrib,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    rintro ⟨x,y⟩ _
    change (1 / 2 * n.law.flow Prod.snd x y + 1 / 2 * n.law.flow Prod.fst x y) *
      (f x - f y) ^ 2 = _
    ring
  rw [h, Law.flow_energy, Law.flow_energy, ← mul_add, ← ProbDist.expect_add,
    mul_div_assoc, div_eq_mul_inv]
  simp only [ProbDist.expect, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  unfold step
  ring

theorem eigen (w : World) : n.step consensus w = (1 - n.p) * consensus w := by
  have l (a : Report) :
      n.law.predict Prod.fst consensus a = 2 * (1 - n.p) * sign (bit a) := by
    rw [Law.predict, n.left_mass]
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;>
      norm_num [law, weight, consensus, sign, left, right, bit,
        Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  have r (a : Report) :
      n.law.predict Prod.snd consensus a = 2 * (1 - n.p) * sign (bit a) := by
    rw [Law.predict, n.right_mass]
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;>
      norm_num [law, weight, consensus, sign, left, right, bit,
        Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  rw [step, l, r, consensus, left, right]
  ring

theorem signal_energy : energy n.graph signal = 4 * n.p * (1 - n.p) := by
  have h : energy (n.law.flow Prod.fst) signal = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨x,y⟩ _
    by_cases he : y.1 = x.1 <;> simp [Law.flow, signal, left, he]
  have r : energy (n.law.flow Prod.snd) signal = 4 * n.law.disagreement left Prod.snd := by
    rw [energy, Fintype.sum_prod_type, Law.disagreement_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [signal]
    cases left x <;> cases left y <;> norm_num [sign] <;> ring
  have avg := n.law.conductance_energy obs readers signal
  simp only [Law.predict_loss] at avg
  simp only [ProbDist.expect, Fintype.sum_bool] at avg
  change energy n.graph signal / 2 = 1 / 2 * (energy (n.law.flow Prod.snd) signal / 2) +
    1 / 2 * (energy (n.law.flow Prod.fst) signal / 2) at avg
  rw [h, r, disagreement] at avg
  linarith


theorem losses (f : World → ℝ) :
    energy n.graph f =
      n.law.p.expect (fun x => (f x - n.law.predict Prod.fst f x.1) ^ 2 +
        (f x - n.law.predict Prod.snd f x.2) ^ 2) := by
  have avg := n.law.conductance_energy obs readers f
  rw [ProbDist.expect, Fintype.sum_bool] at avg
  change energy n.graph f / 2 = 1 / 2 * n.law.p.expect
    (fun x => (f x - n.law.predict Prod.snd f x.2) ^ 2) + 1 / 2 * n.law.p.expect
    (fun x => (f x - n.law.predict Prod.fst f x.1) ^ 2) at avg
  rw [ProbDist.expect_add]
  linarith

theorem marginal (i : Bool) (g : Report → ℝ) :
    n.law.p.expect (fun x => g (obs i x)) = (∑ a, g a) / 4 := by
  rw [ProbDist.expect, ← n.law.group_on (obs i) Finset.univ (fun _ => Finset.mem_univ _) g]
  have m (a : Report) : n.law.mass (obs i) a = 1 / 4 := by
    cases i
    · exact n.left_mass _
    · exact n.right_mass _
  simp only [m, ← Finset.mul_sum]
  ring

/-- A uniform product component of mass 2p controls the contrast between
any two centered functions of the reports, including mask-dependent ones. -/
theorem contrast (l r : Report → ℝ) (hl : ∑ a, l a = 0) :
    2 * n.p * n.law.p.expect (fun w => (l w.1) ^ 2 + (r w.2) ^ 2) ≤
      n.law.p.expect (fun w => (l w.1 - r w.2) ^ 2) := by
  have lm : n.law.p.expect (fun w => (l w.1) ^ 2) = (∑ a, (l a) ^ 2) / 4 :=
    n.marginal false (fun a => (l a) ^ 2)
  have rm : n.law.p.expect (fun w => (r w.2) ^ 2) = (∑ a, (r a) ^ 2) / 4 :=
    n.marginal true (fun a => (r a) ^ 2)
  rw [ProbDist.expect_add, lm, rm]
  calc
    _ = ∑ w : World, n.p / 8 * (l w.1 - r w.2) ^ 2 := by
      rw [← Finset.mul_sum,
        Fintype.sum_prod_type (fun w : World => (l w.1 - r w.2) ^ 2)]
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        ← Finset.mul_sum, ← Finset.sum_mul, hl, nsmul_eq_mul]
      norm_num [Report, Fintype.card_prod]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      change n.p / 8 ≤ n.weight w
      unfold weight
      split <;> linarith [n.small]

/-- Poincaré inequality for all centered functions on the sixteen worlds. -/
theorem gap_lower (f : World → ℝ) (hf : n.law.p.expect f = 0) :
    n.p * n.law.p.expect (fun w => (f w) ^ 2) ≤ energy n.graph f / 2 := by
  let l := n.law.predict Prod.fst f
  let r := n.law.predict Prod.snd f
  have hl : ∑ a, l a = 0 := by
    have h := n.law.predict_mul Prod.fst f (fun _ => 1)
    simp only [mul_one, hf] at h
    have m := n.marginal false l
    change n.law.p.expect (fun x => n.law.predict Prod.fst f x.1) = _ at m
    linarith
  have low := n.contrast l r hl
  have bound : n.law.p.expect (fun w => (l w.1 - r w.2) ^ 2) ≤
      (2 * (1 - n.p)) * energy n.graph f -
        (4 * (1 - n.p) * n.p) * n.law.p.expect (fun w => (f w) ^ 2) +
        2 * n.p * n.law.p.expect (fun w => (l w.1) ^ 2 + (r w.2) ^ 2) := by
    rw [n.losses, ← ProbDist.expect_const_mul, ← ProbDist.expect_const_mul,
      ← ProbDist.expect_const_mul, ← ProbDist.expect_sub, ← ProbDist.expect_add]
    apply ProbDist.expect_mono
    intro w
    dsimp only [l, r]
    linarith only [sq_nonneg (2 * (1 - n.p) * f w -
      n.law.predict Prod.fst f w.1 - n.law.predict Prod.snd f w.2)]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (1 - n.p) by linarith [n.small])
  linarith only [low, bound]

theorem centered : n.law.p.expect consensus = 0 := by
  norm_num [ProbDist.expect, consensus, law, weight, sign, left, right, bit,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem norm_consensus : n.law.p.expect (fun w => (consensus w) ^ 2) = 4 * (1 - n.p) := by
  calc
    _ = n.law.p.expect (fun w => if left w = right w then (4:ℝ) else 0) := by
      apply ProbDist.expect_congr
      intro w
      unfold consensus
      cases left w <;> cases right w <;> norm_num [sign]
    _ = _ := by rw [expect_flip]; ring

/-- The bound is sharp. The consensus mode wins over every centered signal. -/
theorem gap_attained :
    0 < n.law.p.expect (fun w => (consensus w) ^ 2) ∧
    energy n.graph consensus / 2 = n.p * n.law.p.expect (fun w => (consensus w) ^ 2) := by
  constructor
  · rw [n.norm_consensus]
    linarith [n.small]
  · rw [n.energy_step, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← ProbDist.expect_const_mul]
    apply ProbDist.expect_congr
    intro w
    rw [n.eigen]
    ring

end Noise
end Rati.Condensation.NoisyParity
