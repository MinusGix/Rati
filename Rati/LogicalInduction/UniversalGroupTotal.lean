/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupWait
import Rati.LogicalInduction.UniversalGroupRates
import Rati.LogicalInduction.UniversalGroupTotalLists

/-!
# Effective waiting and publication

If the forbidden lists are recognizable, a wait program gives a total
computable rate bounding all the successful tests on a finite window.
The map from any computable rate to a grouped publication schedule
preserves computability.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Nat.Partrec (Code)
open Encodable (encode)

namespace Trial

variable {R : Type*} [Field R] [LinearOrder R]
  {S : Set (Finset ℕ)} {D : (ℕ → R) → Market ℕ R} {a : Trial} {c : Code}

/-- On a forbidden list the program might return a number, diverge or
fail the test. Only the value on an allowed list is used. -/
theorem Waits.total (wait : a.Waits D S c)
    (enum : REPred fun xs : List ℕ => ¬ Allowed S xs.toFinset) :
    ∃ h : List ℕ → ℕ, Computable h ∧
      ∀ xs : List ℕ, Allowed S xs.toFinset → ∃ i, a.Ready D xs i (h xs) := by
  have program : Partrec (fun xs : List ℕ => c.eval (encode xs)) :=
    Code.eval_part.comp (Computable.const c) Computable.encode
  have halts (xs : List ℕ) (ok : Allowed S xs.toFinset) : (c.eval (encode xs)).Dom := by
    obtain ⟨n, hn, _⟩ := wait xs ok
    exact Part.dom_iff_mem.mpr ⟨n, hn⟩
  obtain ⟨h, comp, agrees⟩ := total_on_promise program halts enum
  refine ⟨h, comp, fun xs ok => ?_⟩
  obtain ⟨n, hn, ready⟩ := wait xs ok
  rw [Part.mem_unique (agrees xs ok) hn]
  exact ready

/-- The same computable bound is valid for every allowed list with
length at most m and entries strictly below m. -/
theorem Waits.bound (wait : a.Waits D S c)
    (enum : REPred fun xs : List ℕ => ¬ Allowed S xs.toFinset) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ m (xs : List ℕ), xs.length ≤ m →
      (∀ j ∈ xs, j < m) → Allowed S xs.toFinset → ∃ n ≤ g m, ∃ i, a.Ready D xs i n := by
  obtain ⟨h, comp, ready⟩ := wait.total enum
  obtain ⟨g, eff, bound⟩ := computable_list_bound comp
  exact ⟨g, eff, fun m xs len small ok => ⟨h xs, bound m xs len small, ready xs ok⟩⟩

end Trial

open Computable

theorem releaseCuts_computable {g : ℕ → ℕ} (comp : Computable g) :
    Computable (releaseCuts g) := by
  let step (_ : ℕ) (v : ℕ × ℕ) := v.2 + 1 + (Finset.range v.2).sup g
  have largest : Computable (fun m => (Finset.range m).sup g) :=
    range_sup_computable (f := fun _ j => g j) (comp.comp snd) Computable.id
  have op : Computable₂ step :=
    Primrec.nat_add.to_comp.comp (succ.comp (snd.comp snd)) (largest.comp (snd.comp snd))
  refine (nat_rec Computable.id (const 1) op).of_eq ?_
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [releaseCuts]
    exact congrArg (fun p => p + 1 + (Finset.range p).sup g) ih

theorem intervalIndex_computable {b : ℕ → ℕ} (inc : StrictMono b) (comp : Computable b) :
    Computable (intervalIndex inc) := by
  have lt : Computable (fun v : ℕ × ℕ => decide (v.1 < v.2)) :=
    (PrimrecPred.decide Primrec.nat_lt).to_comp
  have test : ComputablePred (fun v : ℕ × ℕ => v.1 < b v.2) :=
    (lt.comp (fst.pair (comp.comp snd))).computablePred
  exact Computable.find (P := fun j k => j < b k) test
    (fun j => ⟨j + 1, (Nat.lt_succ_self _).trans_le (inc.id_le _)⟩)

/-- The grouping construction from numerical advice is effective. -/
theorem release_computable {g : ℕ → ℕ} (comp : Computable g) : Computable (release g) := by
  have cuts := releaseCuts_computable comp
  exact cuts.comp (succ.comp (intervalIndex_computable (releaseCuts_strict g) cuts))

end Rati.LogicalInduction.Universal.Groups
