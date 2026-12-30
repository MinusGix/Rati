/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveTrial

/-!
# An effective test for retiring one member of a pair

All witnesses can be checked by bounded computation. Retirement depends
on the smaller squared coefficient in the last order, including any
repeated entries. The programs being inspected need no time bounds.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

open Inspection

/-- The aggregate holding at one coordinate, computed directly on the order list. -/
def coefficient (s j : ℕ) : ℚ := price (fun x => if x = j then 1 else 0) (order s)

theorem coefficient_eq (s j : ℕ) : coefficient s j = shares (order s) j := by
  have eq : (fun x => if x = j then (1 : ℚ) else 0) = Pi.single j 1 := by
    funext x
    by_cases hx : x = j
    · simp [hx]
    simp [hx]
  rw [coefficient, eq, price_eq, value_single_left, mul_one]

/-- Retire the less heavily weighted coordinate, breaking ties to the left. -/
def retire (a s : ℕ) : ℕ :=
  if coefficient s (left a) * coefficient s (left a) ≤
      coefficient s (right a) * coefficient s (right a) then left a else right a

/-- The test for retirement has one unbounded search parameter, the certificate code. -/
def Excludes (i j s : ℕ) : Prop :=
  Fires (j / 2) s ∧ day (j / 2) s ≤ i ∧ retire (j / 2) s = j

section Tests

open Primrec

theorem job_prim : Primrec job := option_getD.comp Primrec.decode (.const _)
private theorem ticket_prim : Primrec ticket := option_getD.comp Primrec.decode (.const _)
theorem first_prim : Primrec left := nat_mul.comp (.const 2) .id
theorem second_prim : Primrec right := Primrec.succ.comp first_prim
theorem half_prim : Primrec fun j : ℕ => j / 2 := nat_div.comp .id (.const 2)
private theorem order_prim : Primrec order := fst.comp (snd.comp ticket_prim)
theorem start_prim : Primrec start := list_length.comp (fst.comp (snd.comp job_prim))

theorem day_prim : Primrec₂ day :=
  nat_add.comp (start_prim.comp fst) (fst.comp (fst.comp (fst.comp (ticket_prim.comp snd))))

private theorem header_prim : Primrec fun xs : List ℕ => xs.getD 0 0 :=
  (list_getD 0).comp .id (.const 0)

private theorem box_prim : Primrec fun x : ℕ => [x] := list_cons.comp .id (.const [])

private theorem baseline_prim : Primrec₂ fun xs : List ℕ => baseline (xs.getD 0 0) :=
  Primrec.ite (Primrec.eq.comp (half_prim.comp snd) (header_prim.comp fst))
    (snd.comp (snd.comp (job_prim.comp (header_prim.comp fst)))) (.const 0)

theorem coefficient_prim : Primrec₂ coefficient := by
  have sample : Primrec₂ fun (xs : List ℕ) (j : ℕ) => if j = xs.getD 0 0 then (1 : ℚ) else 0 :=
    Primrec.ite (Primrec.eq.comp .snd (header_prim.comp fst)) (.const 1) (.const 0)
  exact (price_prim sample).comp (box_prim.comp snd) (order_prim.comp fst)

theorem retire_prim : Primrec₂ retire := by
  have l := coefficient_prim.comp (α := ℕ × ℕ) .snd (first_prim.comp fst)
  have r := coefficient_prim.comp (α := ℕ × ℕ) .snd (second_prim.comp fst)
  exact Primrec.ite (le_prim.comp (mul_prim.comp l l) (mul_prim.comp r r))
    (first_prim.comp fst) (second_prim.comp fst)

theorem updated_prim : Primrec₂ updated :=
  list_concat.comp (snd.comp (snd.comp (fst.comp (ticket_prim.comp snd))))
    ((price_prim baseline_prim).comp (box_prim.comp fst) (order_prim.comp snd))

private theorem previous_prim {α : Type*} [Primcodable α] {a t k : α → ℕ}
    (ha : Primrec a) (ht : Primrec t) (hk : Primrec k) :
    Primrec fun x => previous (a x) (t x) (k x) := by
  have key := job_prim.comp ha
  have init : Primrec fun x => some ((0 : ℕ), (job (a x)).2.1) :=
    option_some.comp ((const 0).pair (fst.comp (snd.comp key)))
  have step : Primrec₂ fun x => advance (job (a x)).1.1 (baseline (a x)) (t x) :=
    advance_prim (fst.comp (fst.comp key)) baseline_prim (box_prim.comp ha) ht
  exact nat_iterate hk init step

theorem verified_prim : PrimrecRel Verified := by
  have key : Primrec fun x : ℕ × ℕ => job x.1 := job_prim.comp fst
  have info : Primrec fun x : ℕ × ℕ => ticket x.2 := ticket_prim.comp snd
  have t := snd.comp (fst.comp (fst.comp info))
  have state := snd.comp (fst.comp info)
  have prog := snd.comp (fst.comp key)
  have first := fst.comp (snd.comp (snd.comp info))
  have second := snd.comp (snd.comp (snd.comp info))
  have more : Primrec fun x : ℕ × ℕ => updated x.1 x.2 := updated_prim
  have calls := attempt_prim (γ := Order) (fst.comp (fst.comp key)) t (snd.comp state)
  have quoteL := attempt_prim (γ := ℚ) prog t (more.pair (first_prim.comp fst))
  have quoteR := attempt_prim (γ := ℚ) prog t (more.pair (second_prim.comp fst))
  have past := previous_prim fst t (fst.comp (fst.comp (fst.comp info)))
  exact (Primrec.eq.comp past (option_some.comp state)).and <|
    (Primrec.eq.comp calls (option_some.comp (order_prim.comp snd))).and <|
    (Primrec.eq.comp quoteL (option_some.comp first)).and <|
    (Primrec.eq.comp quoteR (option_some.comp second)).and <|
    (Primrec.eq.comp first (.const 0)).not.and (Primrec.eq.comp second (.const 0)).not

theorem fires_prim : PrimrecRel Fires :=
  (verified_prim.comp .fst .snd).and (verified_prim.not.swap.forall_lt.comp .snd .fst)

theorem excludes_prim : PrimrecRel fun j (p : ℕ × ℕ) => Excludes p.1 j p.2 :=
  (fires_prim.comp (half_prim.comp fst) (snd.comp snd)).and <|
    (nat_le.comp (day_prim.comp (half_prim.comp fst) (snd.comp snd)) (fst.comp snd)).and
      (Primrec.eq.comp (retire_prim.comp (half_prim.comp fst) (snd.comp snd)) .fst)

end Tests

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal
