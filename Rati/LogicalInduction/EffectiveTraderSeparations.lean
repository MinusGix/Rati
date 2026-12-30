/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderBridge
import Rati.LogicalInduction.EffectiveTraderCopies
import Rati.LogicalInduction.EffectiveTraderFrontierTests
import Rati.LogicalInduction.EffectiveTraderHidden
import Rati.LogicalInduction.EffectiveTraderPulseCriterion

/-!
# Three ways the effective comparison can fail

The Boolean examples omit exactly one of the two recognition tests.
In the last example evidence is fixed and admits computable finite
projections. The price table is the noncomputable object.
-/

namespace Rati.LogicalInduction.Universal.Effective

open scoped Groups.Program

namespace Copies

theorem no_floors : ¬ Floors worlds payoff :=
  fun h => not_unrestricted ((schedules_iff price_prim.to_comp h attainable).mp safe)

/-- Realizable finite assignments can be enumerated. Impossible
assignments cannot, even though the worlds themselves form a simple list. -/
theorem separation :
    (REPred fun x : ℕ × List (Claim × Bool) => Fits worlds payoff x.1 x.2) ∧
    (¬ REPred fun x : ℕ × List (Claim × Bool) => ¬ Fits worlds payoff x.1 x.2) ∧
    IsLogicalInductorStream worlds payoff (schedules Claim) price ∧
    ¬ IsLogicalInductorStream worlds payoff Set.univ price :=
  ⟨attainable.fits (fun w _ => binary w),
    fun h => no_floors ((floors_iff_exclusions (fun w _ => binary w)).mpr h),
    safe, not_unrestricted⟩

end Copies

namespace Hidden

theorem no_floors : ¬ Floors worlds payoff := by
  have free : Computable₂ (0 : Market Claim ℚ) := Computable.const (0 : ℚ)
  exact fun h => not_unrestricted ((schedules_iff free h attainable).mp safe)

end Hidden

namespace Frontier

/-- Here precisely the negative finite information is enumerable. -/
theorem assignments :
    let W := worlds barrier_strict.monotone
    (REPred fun x : ℕ × Row => ¬ Fits W payoff x.1 x.2) ∧
    ¬ REPred fun x : ℕ × Row => Fits W payoff x.1 x.2 :=
  ⟨one_sided.1.exclusions (fun w _ => binary w),
    fun h => one_sided.2 ((winners_iff_fits (fun w _ => binary w)).mpr h)⟩

end Frontier


namespace Pulse

private def panel (xs : List ℕ) (b : Bool) :=
  (List.range (xs.sum + 2)).map fun i => xs.map (payoff (i, b))

open Primrec in
private theorem panel_prim (b : Bool) : Primrec fun xs => panel xs b := by
  have ids : Primrec fun xs : List ℕ => List.range (xs.sum + 2) :=
    list_range.comp (nat_add.comp (list_sum Primrec.id) (const 2))
  have one : Primrec₂ fun p : List ℕ × ℕ => fun j => payoff (p.2, b) j :=
    payoff_prim.comp ((snd.comp fst).pair (const b)) snd
  exact list_map ids (list_map fst one).to₂

private theorem below (xs : List ℕ) (i) (hi : i ∈ xs) : i < xs.sum + 1 := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | tail
    · omega
    have lt := ih tail
    omega

/-- The tables for all queried lists are even primitive recursive. -/
theorem projections : Projections worlds payoff := by
  let rows (_ : ℕ) (xs : List ℕ) := panel xs true ++ panel xs false
  have comp : Primrec₂ rows :=
    Primrec.list_append.comp ((panel_prim true).comp Primrec.snd)
      ((panel_prim false).comp Primrec.snd)
  refine ⟨rows, comp.to_comp, fun n xs ys => ?_⟩
  simp only [rows, panel, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
    · exact ⟨(i, true), trivial, rfl⟩
    exact ⟨(i, false), trivial, rfl⟩
  rintro ⟨w, _, rfl⟩
  obtain ⟨⟨i, b⟩, small, agrees⟩ := projection (xs.sum + 1) w
  have eq : xs.map (payoff (i, b)) = xs.map (payoff w) :=
    List.map_congr_left fun j hj => (agrees j (below xs j hj)).symm
  have hi : i < xs.sum + 2 := Nat.lt_succ_of_le small
  cases b
  · exact Or.inr ⟨i, hi, eq⟩
  exact Or.inl ⟨i, hi, eq⟩

end Pulse

end Rati.LogicalInduction.Universal.Effective
