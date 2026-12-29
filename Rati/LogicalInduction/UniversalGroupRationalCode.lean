/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Rat.Encodable

/-!
# Primitive recursive rational codes in Mathlib's encoding

The numerator and denominator are paired with the standard integer
and natural encodings. Reject a zero denominator or a nonreduced pair.
A bounded search for the greatest common divisor makes this check
primitive recursive without changing the original decoder.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Groups.Program

open Encodable (encode decode)
open Primrec

/-- Nonnegative integers use even codes, negative integers odd ones. -/
theorem natAbs_prim : Primrec Int.natAbs := by
  refine (nat_div.comp (Primrec.succ.comp Primrec.encode) (const 2)).of_eq ?_
  rintro (n | n)
  · change (2 * n + 1) / 2 = n
    omega
  change (2 * n + 1 + 1) / 2 = n + 1
  omega

private theorem divides_prim : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) :=
  (Primrec.eq.comp₂ nat_mod.swap (Primrec₂.const 0)).of_eq fun _ _ =>
    Nat.dvd_iff_mod_eq_zero.symm

/-- The sum of the input numbers bounds their gcd, including at zero. -/
theorem gcd_prim : Primrec₂ Nat.gcd := by
  have test : PrimrecRel fun p : ℕ × ℕ => fun k : ℕ => k ∣ p.1 ∧ k ∣ p.2 :=
    PrimrecPred.and (divides_prim.comp snd (fst.comp fst))
      (divides_prim.comp snd (snd.comp fst))
  refine ((nat_findGreatest (nat_add.comp fst snd) test).to₂).of_eq ?_
  intro a b
  have le : a.gcd b ≤ a + b := by
    by_cases h : b = 0
    · simp [h]
    exact (Nat.gcd_le_right a (Nat.pos_of_ne_zero h)).trans (Nat.le_add_left ..)
  have hit : a.gcd b ∣ a ∧ a.gcd b ∣ b := ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have best := Nat.findGreatest_spec (P := fun k => k ∣ a ∧ k ∣ b) le hit
  refine le_antisymm ?_ (Nat.le_findGreatest le hit)
  by_cases h : a.gcd b = 0
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp h
    exact Nat.findGreatest_le 0
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.dvd_gcd best.1 best.2)

private theorem decode_pair (a : ℤ) (d : ℕ) :
    encode (decode (Nat.pair (encode a) d) : Option ℚ) =
      if 0 < d ∧ a.natAbs.Coprime d then Nat.pair (encode a) d + 1 else 0 := by
  by_cases ok : 0 < d ∧ a.natAbs.Coprime d
  · let q : ℚ := ⟨a, d, ok.1.ne', ok.2⟩
    have eq : encode q = Nat.pair (encode a) d := rfl
    rw [← eq, Encodable.encodek, Encodable.encode_some, ite_eq_left ok]
  have invalid : (decode d : Option {v : ℕ // 0 < v ∧ a.natAbs.Coprime v}) = none := by
    change Encodable.decodeSubtype d = _
    simp [Encodable.decodeSubtype, ok]
  rw [ite_eq_right ok]
  rw [Encodable.decode_ofEquiv, Encodable.decode_sigma_val, Nat.unpair_pair]
  simp only [Encodable.encodek, Option.bind_some, invalid, Option.map_none, Encodable.encode_none]

/-- The underlying encoding is definitionally the one in
`Mathlib.Data.Rat.Encodable`. -/
scoped instance rationalPrimcodable : Primcodable ℚ where
  toEncodable := Rat.instEncodable
  prim := by
    let num (n : ℕ) := Denumerable.ofNat ℤ n.unpair.1
    let den (n : ℕ) := n.unpair.2
    have num_ok : Primrec num := (Primrec.ofNat ℤ).comp (fst.comp unpair)
    have den_ok : Primrec den := snd.comp unpair
    have valid : PrimrecPred fun n => 0 < den n ∧ (num n).natAbs.Coprime (den n) :=
      (nat_lt.comp (const 0) den_ok).and
        (Primrec.eq.comp (gcd_prim.comp (natAbs_prim.comp num_ok) den_ok) (const 1))
    refine Primrec.nat_iff.mp ((Primrec.ite valid Primrec.succ (const 0)).of_eq ?_)
    intro n
    have eq : Nat.pair (encode (num n)) (den n) = n := by
      simp only [num, den, Denumerable.encode_ofNat, Nat.pair_unpair]
    simpa only [eq, Nat.succ_eq_add_one] using (decode_pair (num n) (den n)).symm

theorem encode_rat (q : ℚ) : encode q = Nat.pair (encode q.num) q.den := by
  cases q
  rfl

theorem num_prim : Primrec Rat.num := by
  apply Primrec.encode_iff.mp
  exact (fst.comp (unpair.comp Primrec.encode)).of_eq fun q => by simp [encode_rat]

theorem den_prim : Primrec Rat.den :=
  (snd.comp (unpair.comp Primrec.encode)).of_eq fun q => by simp [encode_rat]

end Rati.LogicalInduction.Universal.Groups.Program
