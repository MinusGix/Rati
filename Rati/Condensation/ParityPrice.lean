/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySymmetry

/-! # The exact cost of reader exchange and parity complement for a bit -/

noncomputable section
namespace Rati.Condensation.NoisyParity.SymmetricBit
open Real TwoReader Rati.Learning

variable (n : Noise) (k : SymmetricBit)

def price := (binEntropy (n.p / 4) + binEntropy (3 * n.p / 4)) / 2

private theorem between {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) (hi : y ≤ 1 - x) :
    binEntropy x ≤ binEntropy y := by
  rcases le_total y (1 / 2) with a | a
  · exact binEntropy_strictMonoOn.monotoneOn ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩ le
  · rw [← binEntropy_one_sub y]
    exact binEntropy_strictMonoOn.monotoneOn ⟨hx, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)

private theorem spread {x y : ℝ} (hx : n.p / 4 ≤ x) (hx' : x ≤ 1 - n.p / 4)
    (hy : n.p / 4 ≤ y) (hy' : y ≤ 1 - n.p / 4)
    (total : n.p ≤ x + y) (total' : x + y ≤ 2 - n.p)
    (diff : x - y ≤ 1 - n.p) (diff' : y - x ≤ 1 - n.p) :
    price n ≤ (binEntropy x + binEntropy y) / 2 := by
  have pos := n.pos
  have small := n.small
  let z := min (3 * n.p / 4) (min x (1-x))
  have hz : z ∈ segment ℝ (n.p / 4) (3 * n.p / 4) := by
    rw [segment_eq_Icc (by linarith)]
    exact ⟨le_min (by linarith) (le_min hx (by linarith)), min_le_left _ _⟩
  have low : n.p / 4 ≤ z := le_min (by linarith) (le_min hx (by linarith))
  have high : z ≤ 3 * n.p / 4 := min_le_left _ _
  have xle := between (show 0 ≤ z by linarith)
    ((min_le_right _ _).trans (min_le_left x (1-x)) : z ≤ x)
    (show x ≤ 1 - z by linarith [show z ≤ 1-x from (min_le_right _ _).trans (min_le_right x (1-x))])
  have yle := between (show 0 ≤ n.p - z by linarith)
    (show n.p - z ≤ y by
      rw [sub_le_comm]
      exact le_min (by linarith) (le_min (by linarith) (by linarith)))
    (show y ≤ 1 - (n.p - z) by
      have : n.p + y - 1 ≤ z := le_min (by linarith) (le_min (by linarith) (by linarith))
      linarith)
  obtain ⟨a,b,ha,hb,hab,eq⟩ := hz
  have l : n.p / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have u : 3 * n.p / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c := strictConcave_binEntropy.concaveOn.2 l u ha hb hab
  have d := strictConcave_binEntropy.concaveOn.2 u l ha hb hab
  rw [eq] at c
  rw [show a • (3*n.p/4) + b • (n.p/4) = n.p - z by
    simp only [smul_eq_mul] at eq ⊢
    linarith only [eq, congrArg (· * n.p) hab]] at d
  simp only [smul_eq_mul] at c d
  unfold price
  linarith only [xle, yle, c, d,
    congrArg (· * binEntropy (n.p/4)) hab, congrArg (· * binEntropy (3*n.p/4)) hab]

theorem lower_side : price n ≤ k.side n := by
  have v (i j : Bool) : 0 ≤ (1-n.p) * k.agree i j ∧
      (1-n.p) * k.agree i j ≤ 1-n.p :=
    ⟨mul_nonneg (by linarith [n.small]) (k.valid i j).1,
      mul_le_of_le_one_right (by linarith [n.small]) (k.valid i j).2⟩
  have t := mul_nonneg n.pos.le (k.prob false true).1
  have t' := mul_le_of_le_one_right n.pos.le (k.prob false true).2
  have rev : k.lose true false = 1 - k.lose false true := by
    linarith only [k.balance false true]
  apply spread
  all_goals
    simp only [err, k.diagonal, k.exchange true false, rev]
    linarith only [v false false, v false true, v true true, t, t', n.small, n.pos]

/-- A rule which ignores masks on ties must pay the fair-coin price,
even if it can inspect masks on agreements. -/
theorem blind_side (blind : k.lose false true = 1 / 2) :
    binEntropy (n.p / 2) ≤ k.side n := by
  have rev : k.lose true false = 1 / 2 := by linarith only [blind, k.balance false true]
  have le (i : Bool) : binEntropy (n.p / 2) ≤ binEntropy (k.err n i) := by
    have v (j : Bool) : 0 ≤ (1-n.p) * k.agree i j ∧ (1-n.p) * k.agree i j ≤ 1-n.p :=
      ⟨mul_nonneg (by linarith [n.small]) (k.valid i j).1,
        mul_le_of_le_one_right (by linarith [n.small]) (k.valid i j).2⟩
    have a := v false
    have b := v true
    apply between (by linarith [n.pos])
    all_goals
      cases i <;> simp only [err, k.diagonal, blind, rev] <;> linarith
  unfold side
  linarith only [le false, le true]


/-- With priority enabled, use the parity of the mask-false reader when
the masks differ. Otherwise fall back to the symmetric fair tie. -/
def policy (priority : Bool) : SymmetricBit where
  agree := fun _ _ => 0
  lose := fun i j => if priority && (i != j) then (if i then 1 else 0) else 1 / 2
  valid := by simp
  prob := by
    intro i j
    cases priority <;> cases i <;> cases j <;> norm_num
  exchange := by simp
  balance := by
    intro i j
    cases priority <;> cases i <;> cases j <;> norm_num

def select (priority : Bool) (w : World) (fallback : Bool) : Bool :=
  if priority && (w.1.1 != w.2.1) then (if w.1.1 then right w else left w) else fallback

theorem implement (priority : Bool) :
    ∃ μ : Law (World × Bool), (policy priority).Realizes n μ Prod.fst
      (fun e => select priority e.1 (tie e.1 e.2)) := by
  obtain ⟨μ,h⟩ := n.randomized (1/2) (by norm_num) (by norm_num)
  refine ⟨μ,h.push,fun f => ?_⟩
  let fixed := fun w : World => if select priority w false then f w else 0
  let random := fun w : World => if priority && (w.1.1 != w.2.1) then 0 else f w
  calc
    _ = μ.p.expect (fun e => fixed e.1 + (if tie e.1 e.2 then random e.1 else 0)) := by
      apply ProbDist.expect_congr
      intro e
      simp only [select, fixed, random]
      split_ifs <;> simp_all
    _ = n.law.p.expect (fun w => fixed w + chance (1/2) w * random w) := by
      rw [ProbDist.expect_add, h.moment, ProbDist.expect_add]
      exact congrArg (· + n.law.p.expect (fun w => chance (1/2) w * random w)) (h.push.expect fixed)
    _ = _ := by
      apply ProbDist.expect_congr
      rintro ⟨⟨a,b⟩,c,d⟩
      cases priority <;> cases a <;> cases b <;> cases c <;> cases d <;>
        norm_num [fixed, random, select, rate, policy, chance, left, right, bit]

theorem policy_side (priority : Bool) :
    (policy priority).side n = if priority then price n else binEntropy (n.p / 2) := by
  cases priority <;> norm_num [side, price, policy, err]
  ring_nf

theorem strict_saving : price n < binEntropy (n.p / 2) := by
  have pos := n.pos
  have small := n.small
  have c := strictConcave_binEntropy.2
    (show n.p/4 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
    (show 3*n.p/4 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
    (by linarith) (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at c
  rw [show 1/2 * (n.p/4) + 1/2 * (3*n.p/4) = n.p/2 by ring] at c
  unfold price
  linarith only [c]

theorem strict_premium : binEntropy n.p / 2 < price n := by
  have chord (a : ℝ) (ha : 0 < a) (hu : a < 1) :
      a * binEntropy n.p < binEntropy (a * n.p) := by
    have h := strictConcave_binEntropy.2
      (show n.p ∈ Set.Icc (0 : ℝ) 1 from ⟨n.pos.le, by linarith [n.small]⟩)
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp) n.pos.ne'
      ha (sub_pos.mpr hu) (by ring)
    simpa [smul_eq_mul] using h
  have a := chord (1/4) (by norm_num) (by norm_num)
  have b := chord (3/4) (by norm_num) (by norm_num)
  rw [show 1/4 * n.p = n.p/4 by ring] at a
  rw [show 3/4 * n.p = 3*n.p/4 by ring] at b
  unfold price
  linarith only [a,b]


def optimum (priority : Bool) := if priority then price n else binEntropy (n.p / 2)

/-- Any decoding model with this bit readable from the shared slot pays
at least the corresponding price, even with additional shared labels. -/
theorem converse {E : Type} [Fintype E] {μ : Law E} {proj : E → World} {s : E → Bool}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (h : k.Realizes n μ proj s) (priority : Bool)
    (allowed : priority = true ∨ k.lose false true = 1 / 2)
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (read : Function.FactorsThrough s (a Finset.univ)) :
    optimum n priority ≤ worst μ (fun i => obs i ∘ proj) a := by
  have le : optimum n priority ≤ k.side n := by
    cases priority
    · exact blind_side n k (allowed.resolve_left (by decide))
    · exact lower_side n k
  apply le_trans _ (lower μ dec)
  apply le_max_of_le_left
  apply le_max_of_le_left
  rw [← h.conditional false] at le
  refine le.trans (sub_le_sub (μ.H_mono ?_) le_rfl)
  intro u v e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  exact Prod.ext (read h₁) h₂

theorem attainable (priority : Bool) :
    ∃ μ : Law (World × Bool),
      let x := fun i => obs i ∘ (Prod.fst : World × Bool → World)
      let s := fun e : World × Bool => select priority e.1 (tie e.1 e.2)
      (policy priority).Realizes n μ Prod.fst s ∧
      Decodes x (raw x s) ∧ worst μ x (raw x s) = optimum n priority := by
  obtain ⟨μ,h⟩ := implement n priority
  refine ⟨μ,h,raw_decodes _ _,?_⟩
  rw [h.cost, policy_side, optimum]
  have mono := between (show 0 ≤ n.p / 2 by linarith [n.pos])
    (show n.p / 2 ≤ n.p by linarith [n.pos]) (by linarith [n.small])
  apply max_eq_left
  split <;> linarith [strict_saving n]

end Rati.Condensation.NoisyParity.SymmetricBit
