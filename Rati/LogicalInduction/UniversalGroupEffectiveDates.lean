/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupEffective

/-!
# Computable dates for settling finite support patterns

An exclusion on any date rules out persistence. Search over dates and
running times together to find such an exclusion. If persistent patterns
are also recognizable, the search can be made total. A finite maximum
then bounds the waiting time for all patterns in a given window.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset
open Nat.Partrec (Code)
open Encodable (encode)

variable {W : WorldStream (ℕ → ℚ)}

/-- A bound for every support contained in the first `m` claims. -/
def SettlesBy (W : WorldStream (ℕ → ℚ)) (wait : ℕ → ℕ) : Prop :=
  ∀ m, ∀ i ≥ wait m, ∀ F ⊆ range m, Together W i F → F ∈ persistent W

/-- Each search step tries one date with one time allowance. Repeating
each date with arbitrarily large allowances prevents a divergent
recognizer from blocking the search. -/
private theorem exclusion_search
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset) :
    ∃ f : List ℕ →. ℕ, Partrec f ∧
      (∀ xs, (f xs).Dom ↔ xs.toFinset ∉ persistent W) ∧
      ∀ xs, ∀ i ∈ f xs, ¬ Together W i xs.toFinset := by
  unfold REPred Partrec at drop
  obtain ⟨c, run⟩ := Code.exists_code.mp drop
  have halted (i : ℕ) (xs : List ℕ) :
      (c.eval (encode (i, xs))).Dom ↔ ¬ Together W i xs.toFinset := by
    rw [run]
    simp [Part.assert]
  let test (xs : List ℕ) (n : ℕ) :=
    (Code.evaln n.unpair.2 c (encode (n.unpair.1, xs))).map (fun _ => n.unpair.1)
  have step : Primrec₂ test := by
    have date : Primrec fun z : List ℕ × ℕ => z.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have budget : Primrec fun z : List ℕ × ℕ => z.2.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have check := Code.primrec_evaln.comp <|
      (budget.pair (.const c)).pair (Primrec.encode.comp (date.pair .fst))
    exact check.option_map (date.comp Primrec.fst)
  have sound (xs) (i) (hi : i ∈ Nat.rfindOpt (test xs)) : ¬ Together W i xs.toFinset := by
    obtain ⟨n, hit⟩ := Nat.rfindOpt_spec hi
    unfold test at hit
    obtain ⟨v, mem, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact (halted _ xs).mp (Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound mem⟩)
  refine ⟨_, Partrec.rfindOpt step.to_comp, fun xs => ⟨?_, ?_⟩, sound⟩
  · intro dom permanent
    obtain ⟨i, hi⟩ := Part.dom_iff_mem.mp dom
    exact sound xs i hi (permanent i)
  intro miss
  obtain ⟨i, hi⟩ := not_forall.mp miss
  obtain ⟨v, mem⟩ := Part.dom_iff_mem.mp ((halted i xs).mpr hi)
  obtain ⟨k, hit⟩ := Code.evaln_complete.mp mem
  refine Nat.rfindOpt_dom.mpr ⟨Nat.pair i k, i, ?_⟩
  simp only [test, Nat.unpair_pair, Option.mem_def, Option.map_eq_some_iff]
  exact ⟨v, hit, trivial⟩

theorem allowed_persistent (W : WorldStream (ℕ → ℚ)) (F : Finset ℕ) :
    Allowed (persistent W) F ↔ F ∈ persistent W := by
  refine ⟨?_, fun ok => ⟨F, ok, Subset.rfl⟩⟩
  rintro ⟨A, forever, sub⟩ i
  obtain ⟨w, hw, active⟩ := forever i
  exact ⟨w, hw, fun j hj => active j (sub hj)⟩

/-- Recognizing daily exclusions suffices to recognize all exclusions
from the persistent support law. -/
theorem exclusions_of_daily
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset) :
    Exclusions (persistent W) := by
  obtain ⟨_, program, dom, _⟩ := exclusion_search drop
  exact program.dom_re.of_eq fun xs => (dom xs).trans (not_congr (allowed_persistent W _).symm)

/-- One need only recognize a family containing all persistent supports
to compute dates after which each visible pattern belongs to that family. -/
theorem computable_settles_of_superset {S : Set (Finset ℕ)} (sub : persistent W ⊆ S)
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset)
    (keep : REPred fun xs : List ℕ => xs.toFinset ∈ S) :
    ∃ wait : ℕ → ℕ, Computable wait ∧
      ∀ m, ∀ i ≥ wait m, ∀ F ⊆ range m, Together W i F → F ∈ S := by
  obtain ⟨f, program, dom, sound⟩ := exclusion_search drop
  obtain ⟨h, comp, hit⟩ := total_on_promise (p := fun xs => xs.toFinset ∉ S)
    program (fun xs miss => (dom xs).mpr fun hx => miss (sub hx)) (keep.of_eq fun _ => not_not.symm)
  obtain ⟨g, eff, bound⟩ := computable_list_bound comp
  refine ⟨g, eff, fun m i hi F sub on => ?_⟩
  have len : F.toList.length ≤ m := by simpa using card_le_card sub
  have small (j) (hj : j ∈ F.toList) : j < m := mem_range.mp (sub (mem_toList.mp hj))
  have earlier := on.earlier ((bound m F.toList len small).trans hi)
  by_contra gone
  have miss := sound F.toList _ (hit F.toList (by simpa using gone))
  exact miss (by simpa using earlier)

/-- An exclusion witness on each transient pattern, with arbitrary
output on permanent ones, yields a computable settlement date for
each window of coordinates. -/
theorem computable_settles
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset)
    (keep : REPred fun xs : List ℕ => xs.toFinset ∈ persistent W) :
    ∃ wait, Computable wait ∧ SettlesBy W wait :=
  computable_settles_of_superset Set.Subset.rfl drop keep

/-- With decidable daily evidence, deciding permanence and giving
a computable settlement bound on each finite window are equivalent. -/
theorem computable_persistent_iff
    (daily : ComputablePred fun u : ℕ × List ℕ => Together W u.1 u.2.toFinset) :
    (ComputablePred fun xs : List ℕ => xs.toFinset ∈ persistent W) ↔
      ∃ wait, Computable wait ∧ SettlesBy W wait := by
  classical
  refine ⟨fun keep => computable_settles daily.not.to_re keep.to_re, ?_⟩
  rintro ⟨wait, comp, done⟩
  let width (xs : List ℕ) := xs.foldr (fun j m => max (j + 1) m) 0
  have step : Primrec₂ fun (_ : List ℕ) (p : ℕ × ℕ) => max (p.1 + 1) p.2 :=
    Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)
  have size : Primrec width := Primrec.list_foldr Primrec.id (.const 0) step
  have sub (xs : List ℕ) : xs.toFinset ⊆ range (width xs) := by
    induction xs with
    | nil => simp
    | cons j ys ih =>
      change (j :: ys).toFinset ⊆ range (max (j + 1) (width ys))
      rw [List.toFinset_cons]
      exact insert_subset (mem_range.mpr ((Nat.lt_succ_self _).trans_le (le_max_left ..)))
        (ih.trans (range_mono (le_max_right ..)))
  have test : ComputablePred fun xs => Together W (wait (width xs)) xs.toFinset :=
    (daily.decide.comp ((comp.comp size.to_comp).pair Computable.id)).computablePred
  exact test.of_eq fun xs => ⟨done _ _ le_rfl _ (sub xs), fun ok => ok _⟩

end Rati.LogicalInduction.Universal.Groups
