/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupScanExampleWindow
import Rati.LogicalInduction.UniversalGroupConstant

/-!
# Decidable daily supports with no computable scan

At most one coordinate can be active. Coordinate `j` becomes silent once
program `j` on input `j` has returned a number strictly below today's date.
This rule is decidable by bounded simulation, yet each proposed computable
deadline function has its own coordinate still alive at the deadline and
silent later. The obstruction persists for exact replies.
-/

namespace Rati.LogicalInduction.Universal.Groups.ScanExample

open Finset Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_mono evaln_sound evaln_complete)

/-- A completed computation retires its coordinate after the date it names. -/
def Pending (i j : ℕ) : Prop := ∀ x ∈ evaln i (ofNat Code j) j, i ≤ x

theorem pending_prim : PrimrecRel Pending := by
  have sim : Primrec fun p : ℕ × ℕ => evaln p.1 (ofNat Code p.2) p.2 :=
    Code.primrec_evaln.comp (Primrec.pair (Primrec.pair .fst ((Primrec.ofNat Code).comp .snd)) .snd)
  have test : PrimrecRel (fun i j => i ≤ (evaln i (ofNat Code j) j).getD i) :=
    Primrec.nat_le.comp .fst (Primrec.option_getD.comp sim .fst)
  refine test.of_eq fun i j => ?_
  unfold Pending
  cases evaln i (ofNat Code j) j <;> simp

private theorem earlier {m n j : ℕ} (le : m ≤ n) (on : Pending n j) : Pending m j :=
  fun _ h => le.trans (on _ (evaln_mono le h))

/-- Any as yet pending coordinate can carry the full signed unit interval. -/
def supports (i : ℕ) : Set (Finset ℕ) :=
  {F | F.card ≤ 1 ∧ ∀ j ∈ F, Pending i j}

def worlds : WorldStream (ℕ → ℚ) where
  atDay i := (stream ℚ (supports i)).atDay i
  anti _ _ le := by
    rintro w ⟨cube, F, hF, off⟩
    exact ⟨cube, F, ⟨hF.1, fun j hj => earlier le (hF.2 j hj)⟩, off⟩

theorem boxes : Boxes worlds :=
  ⟨fun _ _ hw => hw.1, fun i => (Groups.boxes (R := ℚ) (supports i)).fill i⟩

theorem together (i : ℕ) (F : Finset ℕ) : Together worlds i F ↔ F ∈ supports i := by
  have static : Together worlds i F ↔ F ∈ persistent (stream ℚ (supports i)) :=
    ⟨fun h _ => h, fun h => h i⟩
  rw [static, persistent_static]
  refine ⟨?_, fun mem => ⟨F, mem, Subset.rfl⟩⟩
  rintro ⟨A, mem, sub⟩
  exact ⟨(card_le_card sub).trans mem.1, fun j hj => mem.2 _ (sub hj)⟩

theorem singleton (i j : ℕ) : Together worlds i {j} ↔ Pending i j := by
  simp [together, supports]

/-- Uniform decidability covers arbitrary finite inputs, including repeated labels. -/
theorem daily_prim : PrimrecPred (fun u : ℕ × List ℕ => Together worlds u.1 u.2.toFinset) := by
  have small : PrimrecPred (fun ys : List ℕ => ∀ j ∈ ys, ∀ k ∈ ys, k = j) :=
    Primrec.eq.forall_mem_list.swap.forall_mem_list.comp .id .id
  have test : PrimrecPred (fun u : ℕ × List ℕ =>
      (∀ j ∈ u.2, ∀ k ∈ u.2, k = j) ∧ ∀ j ∈ u.2, Pending u.1 j) :=
    (small.comp .snd).and (pending_prim.swap.forall_mem_list.comp .snd .fst)
  refine test.of_eq fun u => ?_
  simp only [together, supports, Set.mem_ofPred_eq, card_le_one, List.mem_toFinset]
  exact and_congr ⟨fun h j hj k hk => h k hk j hj, fun h j hj k hk => h k hk j hj⟩ Iff.rfl

theorem daily : ComputablePred (fun u : ℕ × List ℕ => Together worlds u.1 u.2.toFinset) := by
  classical
  exact daily_prim.decide.to_comp.computablePred

/-- At every date there are still infinitely many possible singleton supports. -/
theorem fresh {i j : ℕ} (le : i ≤ j) : Together worlds i {j} :=
  (singleton i j).mpr fun _ hit => ((Code.evaln_bound hit).not_ge le).elim

theorem base : (persistent worlds).Nonempty :=
  ⟨∅, fun i => (together i _).mpr (by simp [supports])⟩

theorem sparse (F : Finset ℕ) (h : F ∈ persistent worlds) : F.card ≤ 1 :=
  ((together _ _).mp (h 0)).1

theorem grouping : EffectiveGrouping (persistent worlds) :=
  EffectiveGrouping.of_bounded_size sparse

/-- Every computable deadline fails at the index of a program for that function. -/
theorem late_death (f : ℕ → ℕ) (comp : Computable f) :
    ∃ j, Together worlds (f j) {j} ∧ {j} ∉ persistent worlds := by
  obtain ⟨c, run⟩ := Code.exists_code.mp (Partrec.nat_iff.mp comp)
  let j := encode c
  have returned : f j ∈ (ofNat Code j).eval j := by
    rw [show ofNat Code j = c from ofNat_encode c, run]
    simp
  refine ⟨j, (singleton _ _).mpr ?_, ?_⟩
  · intro x hx
    exact (Part.mem_unique returned (evaln_sound hx)).le
  obtain ⟨k, hit⟩ := evaln_complete.mp returned
  intro permanent
  let n := max k (f j + 1)
  have on := (singleton n j).mp (permanent n)
  exact (Nat.lt_of_succ_le (le_max_right k (f j + 1))).not_ge
    (on _ (evaln_mono (le_max_left ..) hit))

theorem no_deadlines : ¬ SingletonDeadlines worlds := by
  rintro ⟨f, comp, done⟩
  obtain ⟨j, active, gone⟩ := late_death f comp
  exact gone (done j active)

theorem no_window : ¬ WindowBound worlds :=
  fun window => no_deadlines (window.singleton_deadlines boxes)

/-- The truthful constant-target task has computable solutions. -/
theorem constants : ∃ ask publish, Program.SucceedsOn worlds ask publish :=
  (Program.succeedsOn_iff boxes (exclusions_of_daily daily.not.to_re)).mpr ⟨base, grouping⟩

/-- With unrestricted schedules, even the full moving-target task is solvable. -/
theorem decoder : HasDecoder worlds :=
  boxes.possible_iff.mpr ⟨base, grouping.grouped⟩

/-- No computable monotone release schedule works on all safe moving targets. -/
theorem no_scan : ¬ Program.Scan worlds :=
  fun scan => no_window (scan.window boxes)

theorem not_permanent_re :
    ¬ REPred (fun xs : List ℕ => xs.toFinset ∈ persistent worlds) :=
  fun keep => no_scan ((Program.scan_grouping_iff_of_re boxes daily.not.to_re keep).mpr
    ⟨base, grouping⟩)

theorem exact_failure {block : ℕ → ℕ} (eff : Computable block)
    (mono : Monotone block) (late : ∀ j, j < block j) :
    ∃ P, IsLogicalInductorStream worlds eval Set.univ P ∧ ¬ IsLogicalInductorStream worlds eval
      Set.univ (decode block ((Refresh.coordinates ℚ).truthful P)) :=
  counterexample_of_not_window boxes no_window eff mono late

end Rati.LogicalInduction.Universal.Groups.ScanExample
