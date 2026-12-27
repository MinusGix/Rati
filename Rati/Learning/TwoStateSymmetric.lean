/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateBinaryTests

/-!
# Flips and erasures with the same guessing accuracy

Consider a symmetric binary signal of crossover c. Either flip it
with probability u or erase it with probability 2u. The erasure
dominates the flip. Their guessing curves agree at the fair prior,
yet separate as soon as the prior can vary.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {c u : ℝ}

def symmetric (c : ℝ) (hc : c ∈ Icc 0 (1 / 2 : ℝ)) : Channel Bool Bool ℝ :=
  ⟨fun i => ProbDist.mix c hc.1 (hc.2.trans (by norm_num))
    (ProbDist.dirac i) (ProbDist.dirac (!i))⟩

def erase (u : ℝ) (hu : u ∈ Icc 0 (1 / 2 : ℝ)) : Channel Bool (Option Bool) ℝ :=
  disclosure (fun _ => 2 * u) (fun _ => ⟨mul_nonneg zero_le_two hu.1,by linarith only [hu.2]⟩)

theorem erase_none (hu : u ∈ Icc 0 (1 / 2 : ℝ)) (i) : erase u hu i none = 2 * u :=
  disclosure_none _ _ i

theorem erase_some (hu : u ∈ Icc 0 (1 / 2 : ℝ)) (i j) :
    erase u hu i (some j) = if j = i then 1 - 2 * u else 0 := disclosure_some _ _ i j

/-- Replace each erasure with a fair guess. -/
def fairFill : Channel (Option Bool) Bool ℝ :=
  ⟨fun z => z.elim ProbDist.uniform ProbDist.dirac⟩

theorem fill (hu : u ∈ Icc 0 (1 / 2 : ℝ)) :
    fairFill.comp (erase u hu) = symmetric u hu := by
  ext x y
  cases x <;> cases y <;>
    simp [Channel.comp_apply,Fintype.sum_option,fairFill,erase_none,erase_some,
      symmetric,ProbDist.uniform_apply] <;> ring

theorem cut_false (hc : c ∈ Icc 0 (1 / 2 : ℝ)) : cut (symmetric c hc) false = c := by
  simp [cut,symmetric]

theorem cut_true (hc : c ∈ Icc 0 (1 / 2 : ℝ)) : cut (symmetric c hc) true = 1 - c := by
  simp [cut,symmetric,add_comm]

theorem curve_symmetric (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (t : ℝ) :
    curve (symmetric c hc) t = max (t - (1 - c)) 0 + max (t - c) 0 := by
  rw [curve_value,Fintype.sum_bool,cut_true,cut_false]
  simp [symmetric,add_comm]

theorem curve_erased (hu : u ∈ Icc 0 (1 / 2 : ℝ)) (K : Channel Bool Bool ℝ) (t : ℝ) :
    curve ((erase u hu).comp K) t =
      2 * u * max (2 * t - 1) 0 + (1 - 2 * u) * curve K t := by
  have s (x) : (erase u hu).comp K x none = 2 * u := by
    simp only [Channel.comp_apply,erase_none,← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]
  have f (x i) : (erase u hu).comp K x (some i) = (1 - 2 * u) * K x i := by
    simp [Channel.comp_apply,erase_some,mul_comm]
  have p : 0 ≤ 1 - 2 * u := by linarith only [hu.2]
  rw [curve,gain,Fintype.sum_option,s,s,curve,gain,Finset.mul_sum]
  congr 1
  · rw [mul_max_of_nonneg _ _ (mul_nonneg zero_le_two hu.1),mul_zero]
    congr 1
    ring
  apply Finset.sum_congr rfl
  intro i _
  rw [f,f,mul_max_of_nonneg _ _ p,mul_zero]
  congr 1
  ring

/-- Crossover of two successive independent flips. -/
def crossover (c u : ℝ) := c + (1 - 2 * c) * u

theorem crossover_le (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (hu : u ∈ Icc 0 (1 / 2 : ℝ)) :
    c ≤ crossover c u ∧ crossover c u ≤ 1 / 2 := by
  have p : 0 ≤ 1 - 2 * c := by linarith only [hc.2]
  unfold crossover
  exact ⟨le_add_of_nonneg_right (mul_nonneg p hu.1),
    by linarith only [mul_le_mul_of_nonneg_left hu.2 p]⟩

theorem crossover_mem (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (hu : u ∈ Icc 0 (1 / 2 : ℝ)) :
    crossover c u ∈ Icc 0 (1 / 2 : ℝ) :=
  ⟨hc.1.trans (crossover_le hc hu).1,(crossover_le hc hu).2⟩

theorem cascade (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (hu : u ∈ Icc 0 (1 / 2 : ℝ)) :
    (symmetric u hu).comp (symmetric c hc) = symmetric (crossover c u) (crossover_mem hc hu) := by
  ext i j
  cases i <;> cases j <;> simp [Channel.comp_apply,symmetric,crossover] <;> ring

variable (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (hu : u ∈ Icc 0 (1 / 2 : ℝ))

abbrev flipped := (symmetric u hu).comp (symmetric c hc)
abbrev erased := (erase u hu).comp (symmetric c hc)

theorem erased_dominates : (erased hc hu).BlackwellDominates (flipped hc hu) :=
  ⟨fairFill,by rw [erased,← Channel.comp_assoc,fill]⟩

/-- Amount by which a flip can hurt relative to an erasure at
identical accuracy on a fair bit. -/
def loss (c u : ℝ) := (1 - 2 * u) * (crossover c u - c)

include hc hu in
theorem loss_nonneg : 0 ≤ loss c u :=
  mul_nonneg (by linarith only [hu.2]) (sub_nonneg.mpr (crossover_le hc hu).1)

theorem fair_tie : gap (flipped hc hu) (erased hc hu) (1 / 2) = 0 := by
  have g := (crossover_le hc hu).2
  rw [gap,erased,flipped,cascade,curve_erased,curve_symmetric,curve_symmetric]
  rw [max_eq_right (by norm_num : (2:ℝ) * (1 / 2) - 1 ≤ 0),
    max_eq_right (by linarith only [hc.2] : 1 / 2 - (1 - c) ≤ 0),
    max_eq_left (sub_nonneg.mpr hc.2),
    max_eq_right (by linarith only [g] : 1 / 2 - (1 - crossover c u) ≤ 0),
    max_eq_left (sub_nonneg.mpr g)]
  unfold crossover
  ring

theorem left_gap :
    gap (flipped hc hu) (erased hc hu) (crossover c u) = loss c u := by
  obtain ⟨l,r⟩ := crossover_le hc hu
  rw [gap,erased,flipped,cascade,curve_erased,curve_symmetric,curve_symmetric]
  rw [max_eq_right (by linarith only [r] : 2 * crossover c u - 1 ≤ 0),
    max_eq_right (by linarith only [r,hc.2] : crossover c u - (1 - c) ≤ 0),
    max_eq_left (sub_nonneg.mpr l),
    max_eq_right (by linarith only [r] : crossover c u - (1 - crossover c u) ≤ 0)]
  simp [loss]

theorem right_gap :
    gap (flipped hc hu) (erased hc hu) (1 - crossover c u) = loss c u := by
  obtain ⟨l,r⟩ := crossover_le hc hu
  rw [gap,erased,flipped,cascade,curve_erased,curve_symmetric,curve_symmetric]
  rw [max_eq_left (by linarith only [r] : 0 ≤ 2 * (1 - crossover c u) - 1),
    max_eq_right (by linarith only [l] : 1 - crossover c u - (1 - c) ≤ 0),
    max_eq_left (by linarith only [r,hc.2] : 0 ≤ 1 - crossover c u - c),
    sub_self,max_self,
    max_eq_left (by linarith only [r] : 0 ≤ 1 - crossover c u - crossover c u)]
  unfold loss crossover
  ring

theorem uniform_loss : (flipped hc hu).deficiency (erased hc hu) = loss c u := by
  have f (y) : gap (flipped hc hu) (erased hc hu) (cut (flipped hc hu) y) = loss c u := by
    have eq : flipped hc hu = symmetric _ (crossover_mem hc hu) := cascade hc hu
    cases y
    · rw [show cut (flipped hc hu) false = _ from
        (congrArg (cut · false) eq).trans (cut_false _),left_gap]
    rw [show cut (flipped hc hu) true = _ from
      (congrArg (cut · true) eq).trans (cut_true _),right_gap]
  simp only [TwoState.exact,f,finMax_const,max_eq_right (loss_nonneg hc hu)]

end Rati.Learning.Channel.TwoState
