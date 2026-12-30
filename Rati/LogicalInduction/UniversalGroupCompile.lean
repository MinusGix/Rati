/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupProgram
import Rati.LogicalInduction.UniversalGroupRational

/-!
# Compiling computable grouping schedules into rational programs

A single program asks for the next coordinate in the scan. The publishing
program uses one call to the schedule on the requested coordinate. All
remaining operations are primitive recursive. A finite history is enough
because the mathematical decoder is causal. Both programs work on every
transcript, independently of whether the answers are accurate.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program

open Nat.Partrec (Code)
open Encodable (encode)
open Primrec

/-- Agreement with the mathematical observer and decoder on all
finite histories, with the current reply included for publication. -/
def Implements (ask publish : Code) (observer : Probe ℕ ℚ)
    (D : (ℕ → ℚ) → Market ℕ ℚ) : Prop :=
  (∀ y i, ∃ order : Order, encode order ∈ ask.eval (encode (history y i)) ∧
    shares order = observer.questions y i) ∧ ∀ y, Quotes publish y (D y)

/-- Truthful replies provide the run required by the success criterion. -/
theorem Implements.succeedsOn {ask publish : Code} {observer : Probe ℕ ℚ}
    {D : (ℕ → ℚ) → Market ℕ ℚ} {W : WorldStream (ℕ → ℚ)}
    (impl : Implements ask publish observer D) (valid : observer.Valid)
    (dec : observer.Decodes W eval D) : SucceedsOn W ask publish := by
  intro p safe
  let y := observer.truthful (fun _ => p)
  refine ⟨y, D y, ?_, impl.2 y, dec.2 _ safe _ (valid.accepts _)⟩
  intro i
  obtain ⟨order, out, matchOrder⟩ := impl.1 y i
  refine ⟨order, out, ?_⟩
  rw [matchOrder]
  exact observer.truthful_eq _ i

theorem Implements.succeeds {ask publish : Code} {observer : Probe ℕ ℚ}
    {D : (ℕ → ℚ) → Market ℕ ℚ} {S : Set (Finset ℕ)}
    (impl : Implements ask publish observer D) (valid : observer.Valid)
    (dec : observer.Decodes (stream ℚ S) eval D) : Succeeds S ask publish :=
  impl.succeedsOn valid dec

private theorem code_of_computable {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    ∃ c : Code, ∀ a, encode (f a) ∈ c.eval (encode a) := by
  unfold Computable Partrec at hf
  obtain ⟨c, eq⟩ := Code.exists_code.mp hf
  refine ⟨c, fun a => ?_⟩
  rw [eq]
  simp

private def request (xs : List ℚ) : Order := [(Refresh.slot xs.length, 1)]

private theorem request_prim : Primrec request :=
  list_cons.comp ((fst.comp (unpair.comp list_length)).pair (const 1)) (const [])

private theorem sqrt_prim : Primrec Nat.sqrt := by
  have test : PrimrecRel fun n k : ℕ => k * k ≤ n :=
    nat_le.comp₂ (nat_mul.comp₂ Primrec₂.right Primrec₂.right) Primrec₂.left
  refine (nat_findGreatest Primrec.id test).of_eq fun n => ?_
  have ok := Nat.sqrt_le n
  have le := Nat.sqrt_le_self n
  exact le_antisymm
    (Nat.le_sqrt.mpr (Nat.findGreatest_spec (P := fun k => k * k ≤ n) le ok))
    (Nat.le_findGreatest le ok)

private theorem half_pow : Primrec fun n : ℕ => (1 / 2 : ℚ) ^ n := by
  refine (nat_rec₁ (1 : ℚ) (mul_prim.comp₂ Primrec₂.right (Primrec₂.const (1 / 2)))).of_eq ?_
  intro n
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [pow_succ, ← ih]

private theorem magnitude : Primrec (fun q : ℚ => |q|) := by
  refine (Primrec.ite (le_prim.comp (const 0) Primrec.id) Primrec.id
    (sub_prim.comp (const 0) Primrec.id)).of_eq fun q => ?_
  by_cases pos : 0 ≤ q
  · simp [pos, abs_of_nonneg pos]
  simp [pos, abs_of_neg (lt_of_not_ge pos)]

/-- The supplied activation date is the only place the schedule enters. -/
private def answer (u : List ℚ × ℕ) (enable : ℕ) : ℚ :=
  let k := last (u.1.length - 1)
  if enable ≤ k then clip (fun i => u.1.getD i 0) (readDate k u.2) else 0

private theorem answer_prim : Primrec₂ answer := by
  have xs : Primrec fun v : (List ℚ × ℕ) × ℕ => v.1.1 := fst.comp fst
  have j : Primrec fun v : (List ℚ × ℕ) × ℕ => v.1.2 := snd.comp fst
  have round : Primrec fun v : (List ℚ × ℕ) × ℕ => last (v.1.1.length - 1) :=
    nat_sub.comp (sqrt_prim.comp (nat_sub.comp (list_length.comp xs) (const 1))) (const 1)
  have t := Primrec₂.natPair.comp j round
  have price := (list_getD (0 : ℚ)).comp xs t
  have close := le_prim.comp (magnitude.comp price) (half_pow.comp t)
  exact Primrec.ite (nat_le.comp snd round)
    (Primrec.ite close (const 0) price) (const 0)

private theorem answer_eq {block : ℕ → ℕ} (late : ∀ j, j < block j)
    (y : ℕ → ℚ) (i j : ℕ) :
    answer (history y (i + 1), j) (block j) = decode block y i j := by
  let xs := history y (i + 1)
  have len : xs.length = i + 1 := List.length_ofFn
  have same (k : ℕ) (hk : k ≤ i) : xs.getD k 0 = y k := by
    have lt : k < xs.length := len.symm ▸ Nat.lt_succ_of_le hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    simp only [xs, history, Option.getD_some, List.getElem_ofFn]
  change answer (xs, j) (block j) = _
  simp only [answer, len, Nat.add_sub_cancel]
  exact congrFun (Groups.causal late _ y i same) j

/-- Attach the schedule's answer to the original input, leaving both
the finite history and the coordinate available to the final step. -/
private def attach (out schedule : Code) : Code :=
  out.comp (Code.id.pair (schedule.comp Code.right))

private theorem attach_eval (out schedule : Code) (xs : List ℚ) (j k : ℕ)
    (run : k ∈ schedule.eval j) :
    (attach out schedule).eval (encode (xs, j)) = out.eval (encode ((xs, j), k)) := by
  have eq := Part.eq_some_iff.mpr run
  simp only [attach, Code.eval, Seq.seq, Encodable.encode_prod_val, Encodable.encode_nat,
    Code.eval_id, PFun.coe_val, Nat.unpair_pair, Part.map_eq_map, Part.map_some, Part.bind_some]
  erw [Part.bind_eq_bind, Part.bind_eq_bind, Part.bind_some, eq, Part.map_some, Part.bind_some]

/-- One fixed question program works for all schedules. A primitive
recursive transformation of the schedule program produces the other
program, which reads the history and returns the requested forecast. -/
theorem compile_uniform :
    ∃ (ask : Code) (publish : Code → Code), Primrec publish ∧
      ∀ (c : Code) (block : ℕ → ℕ), (∀ j, block j ∈ c.eval j) → (∀ j, j < block j) →
        Implements ask (publish c) (Refresh.coordinates ℚ) (decode block) := by
  obtain ⟨ask, asks⟩ := code_of_computable request_prim.to_comp
  have output : Computable fun v : (List ℚ × ℕ) × ℕ => answer v.1 v.2 := answer_prim.to_comp
  obtain ⟨out, returns⟩ := code_of_computable output
  refine ⟨ask, attach out, ?_, fun c block run late => ⟨?_, ?_⟩⟩
  · exact Code.primrec₂_comp.comp (const out) (Code.primrec₂_pair.comp (const Code.id)
      (Code.primrec₂_comp.comp Primrec.id (const Code.right)))
  · intro y i
    refine ⟨request (history y i), asks _, ?_⟩
    simp [request, history, shares, Refresh.coordinates, Probe.questions, Probe.scan, Refresh.slot]
  intro y i j
  rw [← answer_eq late y i j, attach_eval _ _ _ _ _ (run j)]
  exact returns ((history y (i + 1), j), block j)

/-- A computable activation schedule can be implemented by a pair of
programs that terminate on every well-formed input. -/
theorem compile {block : ℕ → ℕ} (comp : Computable block) (late : ∀ j, j < block j) :
    ∃ ask publish, Implements ask publish (Refresh.coordinates ℚ) (decode block) := by
  obtain ⟨ask, publish, _, works⟩ := compile_uniform
  obtain ⟨c, run⟩ := code_of_computable comp
  exact ⟨ask, publish c, works c block run late⟩

end Rati.LogicalInduction.Universal.Groups.Program
