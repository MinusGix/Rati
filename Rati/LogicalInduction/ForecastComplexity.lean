/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastReduction
import Rati.LogicalInduction.BitArithmetic

/-!
# Polynomial-time compilation of wagers and forecasts

These reductions use the concrete finite instruction set in `BitProgram`.
In particular they are uniform over histories. No advice sequence, unit
cost operation on unbounded fractions or oracle for the future book is
used.
-/

namespace Rati.LogicalInduction.Forecast

open BitCost

variable {p d f q : Rule} {F : Desk}

theorem fast_coin : Fast coin := Fast.const _

theorem fast_bit : Fast bit := Fast.id.choose (Fast.const 1) (Fast.const 0)

theorem fast_read : Fast (fun z : Word × ℕ => read z.1 z.2) :=
  Fast.fst.readBit Fast.snd

theorem fast_mass : Fast (fun z : ℚ × Bool => mass z.1 z.2) :=
  Fast.snd.choose Fast.fst ((Fast.const 1).sub Fast.fst)

theorem fast_balance (hp : Fast p) (hq : Fast q) : Fast (balance p q) := by
  have h : Fast (fun z : Word × ℕ =>
      q (z.1.take z.2) * edge (p (z.1.take z.2)) (read z.1 z.2)) := by
    have t : Fast (fun z : Word × ℕ => z.1.take z.2) := Fast.fst.take Fast.snd
    exact (hq.comp t).mul ((fast_bit.comp fast_read).sub (hp.comp t))
  unfold balance
  simpa only [sum_range_eq] using (Fast.id.range.map h).sum

theorem fast_capital (hp : Fast p) (hf : Fast f) : Fast (capital p f) := by
  have t : Fast (fun z : Word × ℕ => z.1.take z.2) := Fast.fst.take Fast.snd
  have h : Fast (fun z : Word × ℕ => mass (f (z.1.take z.2)) (read z.1 z.2) /
      mass (p (z.1.take z.2)) (read z.1 z.2)) :=
    (fast_mass.comp ((hf.comp t).pair fast_read)).div
      (fast_mass.comp ((hp.comp t).pair fast_read))
  unfold capital
  simpa only [prod_range_eq] using (Fast.id.range.map h).prod

theorem fast_invest (hp : Fast p) (hf : Fast f) : Fast (invest p f) :=
  ((fast_capital hp hf).mul (hf.sub hp)).div (hp.mul ((Fast.const 1).sub hp))

theorem fast_account (hp : Fast p) (hq : Fast q) (B : ℚ) : Fast (account p q B) :=
  (Fast.const B).add (fast_balance hp hq)

theorem fast_clip : Fast clip := (Fast.const 0).max ((Fast.const 1).min Fast.id)

theorem fast_predict (hp : Fast p) (hd : Fast d) : Fast (predict p d) :=
  fast_clip.comp ((hp.mul (hd.comp (Fast.id.append (Fast.const [true])))).div hd)

theorem fast_place (hq : Fast q) : Fast (place q) := (Fast.id.length.pair hq).single

theorem fast_quantity : Fast (fun z : Orders × ℕ => quantity z.1 z.2) := by
  have h : Fast (fun u : (Orders × ℕ) × (ℕ × ℚ) => if u.2.1 = u.1.2 then u.2.2 else 0) :=
    Fast.ite (P := fun u : (Orders × ℕ) × (ℕ × ℚ) => u.2.1 = u.1.2)
      ((Fast.fst.comp Fast.snd).eqNat (Fast.snd.comp Fast.fst))
      (Fast.snd.comp Fast.snd) (Fast.const _)
  exact (Fast.fst.map h).sum

theorem fast_settle (hF : Fast F) : Fast (settle F) := by
  have h : Fast (fun z : Word × ℕ => quantity (F (z.1.take z.2)) z.1.length) :=
    fast_quantity.comp ((hF.comp (Fast.fst.take Fast.snd)).pair Fast.fst.length)
  unfold settle
  simpa only [sum_range_eq] using (Fast.id.range_succ.map h).sum

theorem fast_recover (hF : Fast F) (B : ℚ) : Fast (recover F B) :=
  fast_predict fast_coin (fast_account fast_coin (fast_settle hF) B)

end Rati.LogicalInduction.Forecast
