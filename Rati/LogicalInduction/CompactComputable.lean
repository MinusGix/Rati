/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactComputableBarrier

/-!
# No computable opening choice even with two candidate prices

For every instance there is a constant safe price from the same
two-element set. Nevertheless, no computable function can choose
a valid opening quote, even with all unit rationals available and
arbitrary continuation prices. A computable selector would yield a
computable path through the binary separation tree.
-/

namespace Rati.LogicalInduction.Compact.ComputableSearch

open Encodable (encode)
open OpenFrontier Universal.Effective
open Profile (Path Strategy)
open scoped Universal.Groups.Program

/-- Decode the first digit to a single bit. At stage s, test that
program i running on i has not guessed this bit in s steps. -/
def avoid (i : ℕ) (ds : ℕ × ℕ) : Bool :=
  !decide (Separation.run ds.2 i = some (encode (decide (ds.1 = 0))))

def binary : ℕ → Strategy := judge avoid

open Primrec in
theorem avoid_prim : Primrec₂ avoid := by
  open Nat.Partrec in
    have run : Primrec₂ Separation.run :=
      Code.primrec_evaln.comp (Primrec.pair (fst.pair ((Primrec.ofNat Code).comp snd)) snd)
    have bit : Primrec fun p : ℕ × ℕ × ℕ => decide (p.2.1 = 0) :=
      (Primrec.eq.comp (fst.comp snd) (const 0)).decide
    exact Primrec.not.comp (Primrec.eq.comp (run.comp (snd.comp snd) fst)
      (option_some.comp (Primrec.encode.comp bit))).decide

theorem binary_exists (i : ℕ) :
    ∃ p ∈ ({1, 1 / 2} : Finset ℚ), Solves (binary i) (fun _ _ => p) := by
  obtain ⟨u, quiet⟩ := Separation.exists_quiet
  let d : ℕ := if u i then 0 else 1
  have bit : decide (d = 0) = u i := by cases b : u i <;> simp [d, b]
  refine ⟨((d + 1 : ℕ) : ℚ)⁻¹, ?_, Existence.proposal (fun _ => d),
    (judge_safe avoid i (Existence.propose fun _ => d)).mpr ?_⟩
  · unfold d
    split <;> norm_num
  rw [Existence.digits_propose]
  intro s
  simp only [avoid, bit, Bool.not_eq_true', decide_eq_false_iff_not]
  intro hit
  have lit := Option.mem_def.mpr hit
  exact Bool.eq_false_iff.mp (quiet s) ((Separation.fire_iff u s).mpr
    ⟨i, Nat.Partrec.Code.evaln_bound lit, lit⟩)

theorem binary_no_selector :
    Primitive binary ∧ (∀ i, ∃ p ∈ ({1, 1 / 2} : Finset ℚ), Solves (binary i) (fun _ _ => p)) ∧
    ¬ ∃ f : ℕ → ℚ, Computable f ∧ ∀ i, ∃ P : Path, P 0 0 = f i ∧ Solves (binary i) P := by
  refine ⟨judge_primitive avoid_prim, binary_exists, ?_⟩
  intro sel
  obtain ⟨d, comp, good⟩ := (selector_iff avoid).mp sel
  let u (i : ℕ) := decide (d i = 0)
  have calcBit : Computable u :=
    (Primrec.eq.decide.to_comp.comp comp (.const 0))
  obtain ⟨s, _, hit⟩ := Separation.no_computable calcBit 0
  obtain ⟨i, _, bad⟩ := (Separation.fire_iff u s).mp hit
  have eq : Separation.run s i = some (encode (u i)) := Option.mem_def.mp bad
  have pass := good i s
  simp only [avoid, ← show u i = decide (d i = 0) from rfl, eq, decide_true,
    Bool.not_true, Bool.false_eq_true] at pass

end Rati.LogicalInduction.Compact.ComputableSearch
