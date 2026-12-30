/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileRows
import Rati.LogicalInduction.CompactPulseCode
import Rati.LogicalInduction.CompactSeparation

/-!
# Executing orders from the chronological price prefix

Both the countable row family and the single diagonal detector
have primitive recursive implementations taking just a list of
rational prices through today. No oracle for the tape is given.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier Universal.Effective
open scoped Universal.Groups.Program

variable {α : Type*} [Primcodable α] {P Q : Path} {u v : Bits} {n : ℕ}

def pad (xs : List ℚ) : Path := fun i _ => xs.getD i 0

def history (P : Path) (n : ℕ) := (List.range (n + 1)).map fun i => P i i

theorem readback (P : Path) {i n : ℕ} (le : i ≤ n) :
    pad (history P n) i i = P i i := by
  have lt : i < (history P n).length := by simpa [history]
  rw [pad, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  simp [history]

def emit (f : Bits → Bits) (xs : List ℚ) : Order ℕ :=
  Pulse.order (f (tape (pad xs))) (pad xs) (xs.length - 1)

theorem Past.emit_eq {f : Bits → Bits} (p : Past f) (P : Path) (n : ℕ) :
    shares (emit f (history P n)) = run f P n := by
  have length : (history P n).length - 1 = n := by simp [history]
  rw [emit, length, Pulse.shares_order]
  exact p.agree (P := pad (history P n)) fun _ le => readback P le

theorem bit_prim : Primrec bit := (Primrec.eq.comp .id (.const _)).decide

theorem padded : Primrec₂ fun xs i => tape (pad xs) i :=
  bit_prim.comp (Primrec.list_getD 0)

open Primrec in
theorem emit_prim {f : α → Bits → Bits}
    (on : Primrec₂ fun (z : α × List ℚ) i => f z.1 (tape (pad z.2)) i) :
    Primrec₂ fun a => emit (f a) := by
  let M (z : α × List ℚ) := pad z.2
  have diag : Primrec₂ fun z i => M z i i := (list_getD 0).comp (snd.comp fst) snd
  have ok := Pulse.order_prim (M := M) on diag
  exact ok.comp Primrec.id (nat_sub.comp (list_length.comp snd) (const 1))

open Primrec in
theorem rows_prim : Primrec₂ fun i => emit (tick i) := by
  apply emit_prim
  have prev : Primrec fun z : (ℕ × List ℚ) × ℕ => z.2 - 1 := nat_sub.comp snd (.const 1)
  have positive : Primrec fun z : (ℕ × List ℚ) × ℕ => decide (0 < z.2) :=
    (nat_lt.comp (const 0) snd).decide
  exact Primrec.and.comp (Primrec.and.comp positive
    (Primrec.eq.comp (fst.comp (unpair.comp prev)) (fst.comp fst)).decide)
    (padded.comp (snd.comp fst) prev)

theorem rows_order (i : ℕ) (P : Path) (n : ℕ) :
    shares (emit (tick i) (history P n)) = rows i P n :=
  (tick_past i).emit_eq P n

open Primrec in
theorem detector_prim : Primrec (emit Separation.fire) := by
  have on : Primrec₂ fun (z : Unit × List ℚ) i => Separation.fire (tape (pad z.2)) i := by
    have xs := list_map (g := fun z : (Unit × List ℚ) × ℕ => tape (pad z.1.2))
      (list_range.comp snd) (Primrec₂.mk (padded.comp (snd.comp (fst.comp fst)) snd))
    exact (Separation.check_prim.comp xs).of_eq fun z => Separation.check_range _ _
  exact (emit_prim (f := fun _ : Unit => Separation.fire) on).comp (.const ()) .id

end Rati.LogicalInduction.Compact.Profile
