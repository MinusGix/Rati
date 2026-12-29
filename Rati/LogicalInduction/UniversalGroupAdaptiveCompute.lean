/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptivePath
import Rati.LogicalInduction.UniversalGroupAdaptiveCode

/-!
# Computing the adversarial moving market

The state is one natural number encoding the programs, past replies and
amplitude. Given a certificate, the next state is primitive recursive.
The unbounded search for that certificate always succeeds on the path
forced by the programs' agreement on eventually constant targets.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

variable {ask publish : Code} (ok : Prepared ask publish)

private def successor (a s : ℕ) :=
  encode ((job a).1, updated a s, amount (day a s + 1))

private theorem Past.row_extend (h : Past) :
    (h.extend ok).row ask publish = successor (h.row ask publish) (h.choice ok) := by
  have same := (h.outcome ok (P := (h.extend ok).market) (fun _ _ => rfl)).1
  change encode ((ask, publish), history (transcript ask (h.extend ok).market)
    (h.finish ok + 1), amount (h.finish ok + 1)) = _
  rw [same, successor, h.data]
  rfl

section Calculations

open Primrec

private theorem amount_prim : Primrec amount := by
  have pow : Primrec fun n : ℕ => (1 / 4 : ℚ) ^ n := by
    refine (nat_rec₁ (1 : ℚ) (mul_prim.comp₂ Primrec₂.right (Primrec₂.const (1 / 4)))).of_eq ?_
    intro n
    induction n with
    | zero => exact (pow_zero _).symm
    | succ n ih => rw [pow_succ, ← ih]
  exact pow.comp (nat_add.comp .id (.const 2))

private theorem successor_prim : Primrec₂ successor :=
  Primrec.encode.comp <| (fst.comp (job_prim.comp fst)).pair <|
    (updated_prim.comp .fst .snd).pair (amount_prim.comp (Primrec.succ.comp day_prim))

private theorem survivor_prim : Primrec₂ survivor :=
  Primrec.ite (Primrec.eq.comp retire_prim (first_prim.comp fst))
    (second_prim.comp fst) (first_prim.comp fst)

private theorem adjusted_prim {α : Type*} [Primcodable α] {a s j : α → ℕ}
    (ha : Primrec a) (hs : Primrec s) (hj : Primrec j) :
    Primrec fun z => adjusted (a z) (s z) (j z) := by
  have lo := coefficient_prim.comp (α := ℕ × ℕ) .snd retire_prim
  have hi := coefficient_prim.comp (α := ℕ × ℕ) .snd survivor_prim
  have ratio := div_prim.comp lo hi
  have frac := div_prim.comp (add_prim.comp (.const 1) ratio) (.const 2)
  have amp := mul_prim.comp (α := ℕ × ℕ) (.const 2) (snd.comp (snd.comp (job_prim.comp fst)))
  have equal : PrimrecPred fun z => j z = survivor (a z) (s z) :=
    Primrec.eq.comp hj (survivor_prim.comp ha hs)
  refine (Primrec.ite equal ((mul_prim.comp amp frac).comp (ha.pair hs)) (.const 0)).of_eq ?_
  intro z
  by_cases h : j z = survivor (a z) (s z)
  · simp [h, adjusted, response, coefficient_eq]
  simp [h, adjusted, response]

private abbrev Data := (ℕ × ℕ) × ℕ × ℕ

private theorem select {c : Data → Prop} [DecidablePred c] {f g : Data → ℕ → ℚ}
    (test : PrimrecPred c) (a : Primrec fun z => f z z.2.2) (b : Primrec fun z => g z z.2.2) :
    Primrec fun z : Data => (if c z then f z else g z) z.2.2 :=
  (Primrec.ite test a b).of_eq fun z => (ite_apply (c z) (f z) (g z) z.2.2).symm

private noncomputable def prices (p : ℕ × ℕ) (i : ℕ) :=
  if i < day p.1 p.2 then baseline p.1 else adjusted p.1 p.2

private theorem quote_prim : Primrec fun z : Data => prices z.1 z.2.1 z.2.2 := by
  have early : PrimrecPred fun z : Data => z.2.1 < day z.1.1 z.1.2 :=
    nat_lt.comp (fst.comp snd) (day_prim.comp (fst.comp fst) (snd.comp fst))
  have standard : Primrec fun z : Data => baseline z.1.1 z.2.2 :=
    baseline_primrec.comp (fst.comp fst) (snd.comp snd)
  have last : Primrec fun z : Data => adjusted z.1.1 z.1.2 z.2.2 :=
    adjusted_prim (fst.comp fst) (snd.comp fst) (snd.comp snd)
  exact select (f := fun z => baseline z.1.1) (g := fun z => adjusted z.1.1 z.1.2)
    early standard last

end Calculations

private theorem evaluate {f : ℕ → ℕ × ℕ} (pr : Computable f)
    {g : ℕ × ℕ → ℕ → ℕ → ℚ} (sel : Primrec fun z : Data => g z.1 z.2.1 z.2.2) :
    Computable₂ fun i => g (f i) i :=
  sel.to_comp.comp ((pr.comp Computable.fst).pair Computable.id)

noncomputable def certificates (k : ℕ) :=
  let h := stage ok k
  (h.row ask publish, h.choice ok)

theorem certificates_computable : Computable (certificates ok) := by
  let x k := (stage ok k).row ask publish
  let y k := (stage ok k).choice ok
  obtain ⟨rows, certs⟩ := sequence_computable (x := x) (y := y) successor_prim.to_comp
    (fun k => (stage ok k).fires ok) (fun k => (stage ok k).row_extend ok)
  exact rows.pair certs

theorem owner_computable : Computable (owner ok) := by
  have code := certificates_computable ok
  exact intervalIndex_computable (ends ok) <|
    Computable.succ.comp <| day_prim.to_comp.comp
      (Computable.fst.comp code) (Computable.snd.comp code)

/-- A single algorithm on date and coordinate returns every input price.
There is no computable time bound required for the learner's simulations. -/
theorem market_computable : Computable₂ (market ok) := by
  have eq : market ok = fun i => prices (certificates ok (owner ok i)) i := rfl
  rw [eq]
  exact evaluate ((certificates_computable ok).comp (owner_computable ok))
    (g := prices) quote_prim

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal
