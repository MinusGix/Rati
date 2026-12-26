/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformPrice

/-!
# The conditional chance of silence at a unique mark

A mass of missed announcements costs its own surprise. Inverting
that price bounds the miss probability on the scale of one report.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E] {n : Noise}

namespace UniformModel
variable (T : UniformModel n U E S)

theorem markedCost_nonneg : 0 ≤ T.markedCost :=
  T.nonneg fun e => mul_nonneg (T.active_mem e).1
    (binEntropy_nonneg (T.freq_mem _).1 (T.freq_mem _).2)

theorem single_values {j} (k : T.Single j) :
    let u := 1 - T.freq j
    T.miss = reportMass U * u ∧ T.penalty = reportMass U * negMulLog u ∧
      T.markedCost = reportMass U * binEntropy u := by
  rw [T.miss_eq]
  dsimp only
  rw [binEntropy_one_sub]
  exact ⟨T.single_average k (fun i => 1 - T.freq i),
    T.single_average k (fun i => negMulLog (1 - T.freq i)),
    T.single_average k (fun i => binEntropy (T.freq i))⟩

omit [Fintype U] [Nonempty U] [Fintype E] in
private theorem invert {a u b l : ℝ}
    (pos : 0 < a) (small : u ≤ 1 / 32) (bp : 0 < b) (logb : log b ≤ l)
    (price : negMulLog u - u / 30 < b * a * (unitPrice a - 1 - l - 1 / 30)) :
    u ≤ b * a := by
  by_contra! gt
  have p := mul_pos bp pos
  have q := p.trans gt
  have k := envelope_gap p q
  rw [envelope_eq (b * a),envelope,log_mul bp.ne' pos.ne'] at k
  have z := log_le_log q (small.trans (by norm_num : (1 : ℝ) / 32 ≤ (2 ^ 2)⁻¹))
  rw [log_inv,log_pow] at z
  norm_num at z
  have r := mul_le_mul_of_nonneg_left (show (1:ℝ) + 1 / 30 ≤ -log u by
    linarith only [z,ln_two.1]) (sub_nonneg.mpr gt.le)
  unfold unitPrice at price
  linarith only [k,r,price,mul_le_mul_of_nonneg_left logb p.le]

theorem miss_price (h : MarkRange n (reportMass U)) (ok : T.Eligible) {j} (k : T.Single j)
    (le : T.swap.size ≤ reportMass U) {b l : ℝ}
    (bp : 0 < b) (upper : b ≤ 4) (logb : log b ≤ l)
    (price : T.penalty - T.miss / 30 <
      b * reportMass U ^ 2 * (unitPrice (reportMass U) - 1 - l - 1 / 30)) :
    T.miss ≤ b * reportMass U ^ 2 ∧
    T.miss * (unitPrice (reportMass U) - 1 - l) ≤ T.penalty ∧
    T.miss * (unitPrice (reportMass U) - l - 0.001) ≤ T.markedCost := by
  let u := 1 - T.freq j
  have nonneg : 0 ≤ u := sub_nonneg.mpr (T.freq_mem j).2
  obtain ⟨m,p,c⟩ := T.single_values k
  rw [p,m] at price
  have small : u ≤ 1 / 32 := by
    have z := ok.miss_small
    rw [m,T.single_size k] at z
    apply le_of_mul_le_mul_left _ h.pos
    linarith only [z,le]
  have bound : u ≤ b * reportMass U := by
    apply invert h.pos small bp logb
    apply lt_of_mul_lt_mul_left _ h.pos.le
    linarith only [price]
  have v : negMulLog u ≥ u * (unitPrice (reportMass U) - 1 - l) := by
    rcases nonneg.eq_or_lt with z|pu
    · simp [← z]
    have t := log_le_log pu bound
    rw [log_mul bp.ne' h.pos.ne'] at t
    rw [negMulLog,unitPrice]
    linarith only [mul_le_mul_of_nonneg_left (show log u ≤ l + log (reportMass U) by
      linarith only [t,logb]) nonneg]
  have q := (entropy_bounds ⟨nonneg,show u ≤ 1 by linarith only [small]⟩).1
  rw [envelope] at q
  have tiny : u ≤ 0.001 := by
    linarith only [bound,mul_le_mul_of_nonneg_right upper h.pos.le,h.small]
  rw [m,p,c]
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left bound h.pos.le],?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left v h.pos.le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  linarith only [q,v,mul_le_mul_of_nonneg_left tiny nonneg]

theorem one_price (h : MarkRange n (reportMass U)) (ok : T.Eligible) {j} (k : T.Single j)
    (zero : T.swap.size = 0) :
    T.miss * (unitPrice (reportMass U) + 1 / 30) ≤
      reportMass U ^ 2 * (unitPrice (reportMass U) + 3.1) := by
  have a := ok.budget
  rw [zero,T.single_size k] at a
  have u : T.penalty - T.miss / 30 ≤ reportMass U ^ 2 * (unitPrice (reportMass U) + 1) := by
    linarith only [a,T.swap.penalty_least,T.swap.miss_nonneg,T.stray_nonneg,
      mul_le_mul_of_nonneg_left h.cost h.pos.le]
  have b : log 1.4 ≤ 0.4 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.4)]
  obtain ⟨m,v,_⟩ := T.miss_price h ok k (zero.trans_le h.pos.le) (by norm_num) (by norm_num) b
    (by linarith only [u,mul_le_mul_of_nonneg_left h.deep (sq_nonneg (reportMass U)),
      pow_pos h.pos 2])
  linarith only [m,v,u,sq_nonneg (reportMass U)]

private theorem two_price (h : MarkRange n (reportMass U)) (ok : T.Eligible) {j} (k : T.Single j)
    (other : T.swap.size = reportMass U) :
    T.miss * (unitPrice (reportMass U) - 2.4) ≤ T.penalty ∧
    T.miss * (unitPrice (reportMass U) - 1.401) ≤ T.markedCost := by
  have a := ok.budget
  rw [other,T.single_size k] at a
  have b : log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num,log_pow]
    norm_num
    linarith only [ln_two.2]
  obtain ⟨_,v,w⟩ := T.miss_price h ok k other.le (by norm_num) le_rfl b
    (by linarith only [a,T.swap.penalty_least,T.swap.miss_nonneg,T.stray_nonneg,
      mul_le_mul_of_nonneg_left h.cost h.pos.le,
      mul_le_mul_of_nonneg_left h.deep (sq_nonneg (reportMass U)),pow_pos h.pos 2])
  constructor <;> linarith only [v,w]

/-- With two marks, most of the reduction in the opposite singleton
is offset by entropy on the marked reports themselves. -/
theorem two_recovery (h : MarkRange n (reportMass U)) (ok : T.Eligible)
    {i j} (left : T.Single i) (right : T.swap.Single j) :
    (T.miss + T.swap.miss) * (unitPrice (reportMass U) + 1 / 30) ≤
      T.markedCost + T.swap.markedCost + 5 * reportMass U ^ 2 := by
  have f := T.single_size left
  have g := T.swap.single_size right
  have a := ok.budget
  rw [f,g] at a
  obtain ⟨u,v⟩ := T.two_price h ok left g
  obtain ⟨s,t⟩ := T.swap.two_price h ok.swap right f
  have l : T.miss + T.swap.miss ≤ 3.4 * reportMass U ^ 2 := by
    by_contra! gt
    have step := mul_lt_mul_of_pos_left gt
      (show 0 < unitPrice (reportMass U) - 2.4 - 1 / 30 by linarith only [h.deep])
    linarith only [a,u,s,step,T.stray_nonneg,
      mul_le_mul_of_nonneg_left h.cost h.pos.le,
      mul_le_mul_of_nonneg_left h.deep (sq_nonneg (reportMass U)),sq_nonneg (reportMass U)]
  linarith only [v,t,l,sq_nonneg (reportMass U)]

end UniformModel
end Rati.Condensation.NoisyParity.Masks.Weak
