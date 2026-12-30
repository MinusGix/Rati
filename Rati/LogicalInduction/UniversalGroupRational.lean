/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.UniversalGroupRationalCode

/-!
# Primitive recursive arithmetic on rational program data

Carry out signed integer arithmetic with pairs of natural numbers.
Normalization divides numerator and denominator by their gcd. The
integer division used here is exact, so division on the two natural
parts suffices. The final pair is the standard reduced rational code.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Groups.Program

open Encodable (encode)
open Primrec

private theorem pos_part : Primrec Int.toNat := by
  have even : PrimrecPred fun z : ℤ => encode z % 2 = 0 :=
    Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0)
  refine (Primrec.ite even natAbs_prim (const 0)).of_eq ?_
  rintro (n | n)
  · change (if (2 * n) % 2 = 0 then n else 0) = n
    split <;> omega
  change (if (2 * n + 1) % 2 = 0 then n + 1 else 0) = 0
  split <;> omega

private theorem neg_part : Primrec (fun z : ℤ => (-z).toNat) :=
  (nat_sub.comp natAbs_prim pos_part).of_eq fun z => by omega

private theorem from_nat : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.mp nat_double

private theorem difference : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  apply Primrec₂.encode_iff.mp
  refine (nat_add.comp₂ (nat_double.comp₂ nat_sub)
    (Primrec.pred.comp₂ (nat_double.comp₂ nat_sub.swap))).of_eq ?_
  intro a b
  change 2 * (a - b) + (2 * (b - a)).pred = encode ((a : ℤ) - b)
  rw [Nat.pred_eq_sub_one]
  generalize eq : (a : ℤ) - b = z
  cases z with
  | ofNat n =>
    change _ = 2 * n
    change (a : ℤ) - b = (n : ℤ) at eq
    have le : b ≤ a := by omega
    rw [Nat.sub_eq_zero_of_le le]
    omega
  | negSucc n =>
    change _ = 2 * n + 1
    omega

private theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (difference.comp (nat_add.comp (pos_part.comp fst) (pos_part.comp snd))
    (nat_add.comp (neg_part.comp fst) (neg_part.comp snd))).to₂.of_eq ?_
  intro a b
  dsimp
  omega

private theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  refine (difference.comp (nat_add.comp (pos_part.comp fst) (neg_part.comp snd))
    (nat_add.comp (neg_part.comp fst) (pos_part.comp snd))).to₂.of_eq ?_
  intro a b
  dsimp
  omega

private theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  refine (difference.comp
    (nat_add.comp (nat_mul.comp (pos_part.comp fst) (pos_part.comp snd))
      (nat_mul.comp (neg_part.comp fst) (neg_part.comp snd)))
    (nat_add.comp (nat_mul.comp (pos_part.comp fst) (neg_part.comp snd))
      (nat_mul.comp (neg_part.comp fst) (pos_part.comp snd)))).to₂.of_eq ?_
  intro a b
  have parts (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  refine Eq.trans ?_ (congrArg₂ (· * ·) (parts a) (parts b))
  simp only [Int.sub_mul, Int.mul_sub, Int.natCast_add, Int.natCast_mul]
  omega

private theorem int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) := by
  refine (nat_le.comp₂ (pos_part.comp₂ int_sub) (Primrec₂.const 0)).of_eq ?_
  intro a b
  omega

private theorem common : Primrec₂ fun z : ℤ => fun d : ℕ => d.gcd z.natAbs :=
  gcd_prim.comp snd (natAbs_prim.comp fst)

private theorem exact_div (z : ℤ) (d : ℕ) (dvd : (d : ℤ) ∣ z) :
    ((z.toNat / d : ℕ) : ℤ) - ((-z).toNat / d : ℕ) = z / (d : ℤ) := by
  rw [Int.natCast_ediv, Int.natCast_ediv]
  rcases le_total 0 z with pos | neg
  · rw [Int.toNat_of_nonneg pos, Int.toNat_of_nonpos (by omega : -z ≤ 0)]
    simp
  rw [Int.toNat_of_nonpos neg, Int.toNat_of_nonneg (by omega : 0 ≤ -z), Int.neg_ediv_of_dvd dvd]
  simp

private theorem reduce_num :
    Primrec₂ fun z : ℤ => fun d : ℕ => z / (d.gcd z.natAbs : ℤ) := by
  refine (difference.comp₂
    (nat_div.comp₂ (pos_part.comp₂ Primrec₂.left) common)
    (nat_div.comp₂ (neg_part.comp₂ Primrec₂.left) common)).of_eq ?_
  exact fun z d => exact_div z _ (Int.natCast_dvd.mpr (Nat.gcd_dvd_right d z.natAbs))

/-- Build the reduced rational from an arbitrary signed numerator and
a natural denominator, returning zero at denominator zero. -/
theorem mkRat_prim : Primrec₂ mkRat := by
  have pn : Primrec₂ fun z d => (mkRat z d).num := by
    refine (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 0) reduce_num).to₂.of_eq ?_
    exact fun z d => (Rat.num_mkRat z d).symm
  have pd : Primrec₂ fun z d => (mkRat z d).den := by
    refine (Primrec.ite (Primrec.eq.comp snd (const 0)) (const 1)
      (nat_div.comp snd common)).to₂.of_eq ?_
    exact fun z d => (Rat.den_mkRat z d).symm
  exact Primrec₂.encode_iff.mp ((Primrec₂.natPair.comp₂ (Primrec.encode.comp₂ pn) pd).of_eq
    fun z d => (encode_rat _).symm)

private theorem cross : Primrec₂ fun a b : ℚ => a.num * (b.den : ℤ) :=
  int_mul.comp (num_prim.comp fst) (from_nat.comp (den_prim.comp snd))

private theorem product : Primrec₂ fun a b : ℚ => a.den * b.den :=
  nat_mul.comp (den_prim.comp fst) (den_prim.comp snd)

theorem add_prim : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  refine (mkRat_prim.comp₂ (int_add.comp₂ cross cross.swap) product).of_eq ?_
  intro a b
  rw [Rat.add_def, Rat.mkRat_def, dite_eq_right (Nat.mul_ne_zero a.den_nz b.den_nz)]

theorem sub_prim : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) := by
  refine (mkRat_prim.comp₂ (int_sub.comp₂ cross cross.swap) product).of_eq ?_
  intro a b
  rw [Rat.sub_def, Rat.mkRat_def, dite_eq_right (Nat.mul_ne_zero a.den_nz b.den_nz)]

theorem mul_prim : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  have num : Primrec₂ fun a b : ℚ => a.num * b.num :=
    int_mul.comp (num_prim.comp fst) (num_prim.comp snd)
  refine (mkRat_prim.comp₂ num product).of_eq ?_
  intro a b
  rw [Rat.mul_def, Rat.mkRat_def, dite_eq_right (Nat.mul_ne_zero a.den_nz b.den_nz)]

theorem le_prim : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) :=
  (int_le.comp₂ cross cross.swap).of_eq fun a b => (Rat.le_iff a b).symm

end Rati.LogicalInduction.Universal.Groups.Program
