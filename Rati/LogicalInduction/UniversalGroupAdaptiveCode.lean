/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveCheck

/-!
# Computing successive retirement certificates

Search can diverge on arbitrary rows. Along any sequence of rows with
a verified certificate and a computable update, iteration of that partial
search computes the entire sequence. Rational division, including its
value at zero, is primitive recursive in the standard coding.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

private theorem iterate {f : ℕ →. ℕ} (eff : Partrec f) {x : ℕ → ℕ}
    (step : ∀ k, x (k + 1) ∈ f (x k)) : Computable x := by
  let g (n : ℕ) := n.rec (motive := fun _ => Part ℕ) (Part.some (x 0)) (fun _ z => z.bind f)
  have inc : Partrec₂ fun (_ : ℕ) (s : ℕ × ℕ) => f s.2 :=
    eff.comp (Computable.snd.comp Computable.snd)
  have run : Partrec g := Partrec.nat_rec Computable.id (Partrec.const' _) inc
  refine run.of_eq fun n => ?_
  change g n = Part.some (x n)
  induction n with
  | zero => rfl
  | succ n ih =>
    change (g n).bind f = Part.some (x (n + 1))
    rw [ih]
    exact (Part.bind_some _ (fun s => f s)).trans (Part.eq_some_iff.mpr (step n))

private theorem search : ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ a s, Fires a s → s ∈ f a := by
  classical
  have test : PrimrecPred fun z : ℕ × ℕ => Fires z.1 z.2 := fires_prim
  let f (a : ℕ) := Nat.rfind fun s => Part.some (decide (Fires a s))
  have run : Partrec f := Partrec.rfind test.decide.to_comp.partrec
  refine ⟨f, run, fun a s hit => Nat.mem_rfind.mpr ⟨?_, ?_⟩⟩
  · simp [hit]
  intro u lt
  have no : ¬ Fires a u := fun h => hit.2 _ lt h.1
  simp [no]

/-- Search only needs to terminate on the rows actually reached. -/
theorem sequence_computable {x y : ℕ → ℕ} {next : ℕ → ℕ → ℕ} (comp : Computable₂ next)
    (fires : ∀ n, Fires (x n) (y n)) (update : ∀ n, x (n + 1) = next (x n) (y n)) :
    Computable x ∧ Computable y := by
  obtain ⟨f, eff, good⟩ := search
  have first : Computable x := by
    apply iterate (eff.map comp)
    intro n
    rw [update]
    exact Part.mem_map _ (good _ _ (fires n))
  exact ⟨first, (eff.comp first).of_eq fun n => Part.eq_some_iff.mpr (good _ _ (fires n))⟩

open Primrec

private theorem inverse_prim : Primrec ((·⁻¹) : ℚ → ℚ) := by
  have cast : Primrec fun n : ℕ => (n : ℤ) := Primrec.encode_iff.mp nat_double
  have mag := mkRat_prim.comp (cast.comp den_prim) (natAbs_prim.comp num_prim)
  refine (Primrec.ite (le_prim.comp (.const 0) .id) mag
    (sub_prim.comp (.const 0) mag)).of_eq fun q => ?_
  have abs : (q.num.natAbs : ℚ) = |(q.num : ℚ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [Rat.inv_def, Rat.divInt_eq_div, Int.cast_natCast]
  by_cases h : 0 ≤ q
  · have pos : (0 : ℚ) ≤ q.num := by exact_mod_cast Rat.num_nonneg.mpr h
    simp [h, Rat.mkRat_eq_div, abs, abs_of_nonneg pos]
  have neg : (q.num : ℚ) < 0 := by exact_mod_cast Rat.num_neg.mpr (lt_of_not_ge h)
  simp [h, Rat.mkRat_eq_div, abs, abs_of_neg neg, div_neg]

theorem div_prim : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  (mul_prim.comp₂ Primrec₂.left (inverse_prim.comp₂ Primrec₂.right)).of_eq
    fun _ _ => (div_eq_mul_inv ..).symm

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal
