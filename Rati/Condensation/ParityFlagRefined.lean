/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagIntersection

/-!
# A collision-sensitive converse for noisy parity

The estimate applies to arbitrary finite labels and nonuniform
independent private masks. All the remaining hypotheses are scalar
inequalities in the two flag widths. A strict reserve ε also records
the equality conditions needed to recognize a priority table.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

/-- The scalar parameters of the two tangents. -/
structure Fund where
  M : ℝ
  k : ℝ
  μ : ℝ
  ζ : ℝ
  d : ℝ
  ν : ℝ

structure Fund.Valid (f : Fund) (p c cap x y K D Q L : ℝ) : Prop where
  cap_lt : cap < 1
  mass : f.M ∈ Ioc (0 : ℝ) 1
  slope : f.k ≤ 1 + log f.M
  price : 0 ≤ f.μ
  silent : D ≤ f.k - f.M - f.μ * cap
  linear : f.k - f.μ ≤ K
  tangent : 0 < f.ζ
  density : f.d = c * c / (2 * f.ζ ^ 2)
  extra : 0 ≤ f.ν
  stray : x * y * f.ν ≤ L
  fee : Q ≤ 2 * f.ζ * f.d - 0.6932 * (2 * (1 - p)) - f.d * (1 - f.M) -
    f.ν * (x + y - (1 - f.M)) - x * y * (f.d - f.ν) ^ 2 / 2

/-- ε = 0 suffices for lower bounds. A positive ε lets us recover the
assignment of every collision from equality in the bound. -/
structure Refined (p θ c cap x y K D U τ δ Q L ε : ℝ) (A B : Side) (f : Fund) : Prop where
  threshold : θ ∈ Icc p (1 - p)
  limit : c ∈ Icc (1 / 2 : ℝ) 1
  slack : 0 ≤ ε
  var : 0 ≤ δ
  triple : 3 * δ ≤ τ
  left : QuietSide p θ K y A B
  right : QuietSide p θ K x B A
  rows : Rebate p θ c y (τ - δ + ε) δ A
  cols : Rebate p θ c x τ δ B
  both : Intersection p K U τ (2 * δ + ε) Q (L + ε) A B
  funds : f.Valid p c cap x y K D Q L

namespace Marked

open Cells

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] {θ c : ℝ}
    (F : Marked n I J S θ c)
    {cap K D U τ δ Q L ε : ℝ} {A B : Side} {f : Fund}

/-- Either orient the two axes by their bill, or use equal rates
when δ = 0. -/
def Order (δ : ℝ) := F.billed ≤ F.swap.billed ∨ δ = 0

theorem balance_price (order : F.Order δ) (hd : 0 ≤ δ) (triple : 3 * δ ≤ τ) :
    F.x * F.y * τ + ε * F.billed ≤
    (τ - δ + ε) * F.billed + 2 * δ * F.spread +
      (τ * F.swap.billed + 2 * δ * F.swap.spread) + (τ + 2 * δ) * F.missed := by
  have e := congrArg (τ * ·) F.total
  have pos := mul_le_mul_of_nonneg_right triple F.twice_nonneg
  rcases order with o|o
  · linarith only [e,pos,mul_le_mul_of_nonneg_left (F.balance o) hd]
  subst δ
  linarith only [e,pos]

variable [Finite S]

theorem joint_fund (fund : f.Valid n.p c cap F.x F.y K D Q L)
    (hc : 0 < c) (hm : F.E.mass ≤ cap) :
    contribution F.E.retained + D + Q * F.unpaid +
      squareCost F.E.mass f.M F.unpaid F.x F.y f.d f.ν ≤
    information n + F.T.law.given F.T.s Prod.fst + F.T.law.given F.T.s Prod.snd -
      F.T.law.H F.T.s + K * F.E.mass - negMulLog (1 - F.E.mass) + L * F.stray := by
  have pos : 0 < F.E.mass := by
    have h : 0 < F.E.size := F.T.posX
    linarith only [h,F.E.size_le]
  have r := reserve ⟨pos.le,hm⟩ fund.cap_lt fund.mass fund.slope fund.price F.unpaid_bound
    F.stray_nn F.stray_le fund.extra fund.fee
  linarith only [r,F.joint hc pos fund.tangent fund.density,fund.silent,
    mul_le_mul_of_nonneg_right fund.linear pos.le,mul_le_mul_of_nonneg_right fund.stray F.stray_nn]

/-- The three actual costs on the right, with a unit price for
conditional dependence. -/
def weighted (A B : Side) := information n + F.T.law.given F.T.s Prod.fst +
    F.T.law.given F.T.s Prod.snd - F.T.law.H F.T.s +
    A.rate * F.T.law.given F.T.s Prod.fst + B.rate * F.T.law.given F.T.s Prod.snd

def penalty (ε : ℝ) (f : Fund) :=
  ε * (F.billed + F.missed + F.stray) + squareCost F.E.mass f.M F.unpaid F.x F.y f.d f.ν

omit [Finite S] in
theorem penalty_nn (he : 0 ≤ ε) (f : Fund) : 0 ≤ F.penalty ε f :=
  add_nonneg (mul_nonneg he (add_nonneg (add_nonneg F.billed_nonneg F.missed_nonneg)
    F.stray_nn)) (square_nonneg F.unpaid_bound)

/-- The gap in a single reader's inequality, kept for the equality case. -/
def gap (K τ δ : ℝ) (A B : Side) :=
  F.E.rowEntropy + A.rate * F.T.law.given F.T.s Prod.fst -
    (F.x * A.lower + (τ * F.billed + 2 * δ * F.spread) + F.E.P.expect (paid F.E θ K A B))

theorem gap_nn (ht : θ ∈ Icc n.p (1 - n.p)) (hc : c ∈ Icc (1 / 2 : ℝ) 1)
    (hd : 0 ≤ δ) (quiet : QuietSide n.p θ K F.y A B) (h : Rebate n.p θ c F.y τ δ A) :
    0 ≤ F.gap K τ δ A B := sub_nonneg.mpr (F.axis ht hc hd quiet h)

/-- The refined lower bound, including a nonnegative penalty. -/
theorem refined (h : Refined n.p θ c cap F.x F.y K D U τ δ Q L ε A B f)
    (hm : F.E.mass ≤ cap) (order : F.Order δ) :
    information n + D + F.x * A.lower + F.y * B.lower - F.x * F.y * U +
      F.penalty ε f + F.gap K (τ - δ + ε) δ A B + F.swap.gap K τ δ B A ≤ F.weighted A B := by
  have b : F.swap.gap K τ δ B A = F.E.swap.rowEntropy + B.rate * F.T.law.given F.T.s Prod.snd -
      (F.y * B.lower + (τ * F.swap.billed + 2 * δ * F.swap.spread) +
        F.E.swap.P.expect (paid F.E.swap θ K B A)) := by
    rw [← F.T.swap_given]
    rfl
  have g := F.joint_fund h.funds (by linarith only [h.limit.1]) hm
  rw [RareEvent.retained_entropy] at g
  rw [b,gap]
  unfold penalty weighted
  linarith only [g,F.price h.both,F.balance_price (ε := ε) order h.var h.triple]

omit [Finite S] in
theorem exact_of_tight (he : 0 < ε) (h : F.penalty ε f ≤ 0) :
    F.billed = 0 ∧ F.missed = 0 ∧ F.stray = 0 ∧ F.E.mass = 1 - f.M := by
  unfold penalty at h
  have q : 0 ≤ squareCost F.E.mass f.M F.unpaid F.x F.y f.d f.ν := square_nonneg F.unpaid_bound
  have a : F.billed + F.missed + F.stray ≤ 0 := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h,q]
  have b := F.billed_nonneg
  have m := F.missed_nonneg
  have s := F.stray_nn
  have z : F.missed = 0 := by linarith only [a,b,m,s]
  refine ⟨by linarith only [a,b,m,s],z,by linarith only [a,b,m,s],?_⟩
  have u : F.unpaid = 0 := by linarith only [F.unpaid_mem.1,F.unpaid_mem.2,z]
  rw [u] at h
  apply square_exact (d := f.d) (ν := f.ν) (x := F.x) (y := F.y)
  linarith only [h,mul_nonneg he.le (add_nonneg (add_nonneg b m) s)]

end Marked

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
