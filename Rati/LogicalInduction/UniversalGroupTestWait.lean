/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupExam

/-!
# Compiling a successful reader into a waiting program

For each finite list, the successful reader converges on every subset.
At one sufficiently late date, all those tests pass simultaneously.
Every one of the finitely many required computations then terminates.
Searching for the three bounds finds a valid date, input cutoff and
timeout, even if the reader has no computable convergence rate.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program

open Finset
open Nat.Partrec (Code)
open Encodable (encode)
open Primrec

variable {a : Trial} {ask publish : Code} {ys xs : List ℕ}
  {j n i t : ℕ} {F : Finset ℕ} {S : Set (Finset ℕ)}

private theorem difference (a : Trial) (D : (ℕ → ℚ) → Market ℕ ℚ)
    (ys : List ℕ) (i : ℕ) (late : a.steps ≤ j) :
    a.run D ys.toFinset i j - (if j ∈ ys.toFinset then Coding.mass ℚ a.steps else 0) =
      D (input a ys) i j - input a ys j := by
  simp only [Trial.run, Pi.sub_apply, sub_sub, input, Pi.add_apply, Coding.bump, late, true_and]

private theorem read_ok (ok : AttemptOK a ask publish xs (i, n, t))
    (sub : ys ∈ subsets xs) (mem : j ∈ 0 :: xs) :
    (a.steps ≤ j →
      |a.run (simulate (ask, publish)) ys.toFinset i j -
        (if j ∈ ys.toFinset then Coding.mass ℚ a.steps else 0)| ≤ Coding.mass ℚ a.steps / 4) ∧
    ∀ q, (∀ k < n, input a ys k = q k) → ∀ s ≤ i,
      simulate (ask, publish) (input a ys) s = simulate (ask, publish) q s := by
  have valid := ok.2.2.2.2 ys sub j mem
  dsimp only at valid
  cases hit : Inspection.check ask publish (input a ys) i j t with
  | none => simp [hit, Accept] at valid
  | some r =>
    obtain ⟨m, x⟩ := r
    rw [hit, accept_some] at valid
    obtain ⟨eq, fixed⟩ := Inspection.check_sound hit
    refine ⟨fun late => ?_, fun q same => fixed q fun k hk => same k (hk.trans_le valid.1)⟩
    rw [difference a _ _ _ late, eq]
    exact valid.2 late

theorem AttemptOK.ready (ok : AttemptOK a ask publish xs (i, n, t)) :
    a.Ready (simulate (ask, publish)) xs i n := by
  refine ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ?_, ?_⟩
  · intro F sub j mem
    obtain ⟨ys, inside, rfl⟩ := mem_of_subset sub
    exact (read_ok ok inside (List.mem_cons_of_mem _ mem)).1
  intro F sub G agree s hs
  obtain ⟨ys, inside, rfl⟩ := mem_of_subset sub
  let q := Coding.price ℚ a.seed + Coding.bump ℚ a.steps G
  have same (k) (hk : k < n) : input a ys k = q k := by
    simp only [input, q, Pi.add_apply, Coding.bump, agree k hk]
  have eq := (read_ok ok inside (List.mem_cons_self ..)).2 q same s hs
  exact congrArg (· - Coding.price ℚ a.seed) eq

private theorem eventually_checked
    (pass : a.Pass (simulate (ask, publish)) ys.toFinset)
    (runs : ∃ y Q, Replies ask (input a ys) y ∧ Quotes publish y Q) :
    ∃ N, ∀ i ≥ N, ∀ j, ∃ M, ∀ n ≥ M, ∀ t ≥ M,
      Accept a j n (input a ys j) (Inspection.check ask publish (input a ys) i j t) := by
  obtain ⟨y, Q, replies, quotes⟩ := runs
  obtain ⟨N, accurate⟩ := pass.1
  refine ⟨N, fun i hi j => ?_⟩
  obtain ⟨m, T, done⟩ := Inspection.check_eventually replies quotes i j
  refine ⟨max m T, fun n hn t ht => ?_⟩
  have hit := done t ((le_max_right ..).trans ht)
  rw [hit, accept_some]
  refine ⟨(le_max_left ..).trans hn, fun late => ?_⟩
  have close := accurate i hi j late
  rw [difference a _ ys i late, (Inspection.check_sound hit).1] at close
  exact close

private theorem successful_attempt (xs : List ℕ)
    (good : ∀ ys ∈ subsets xs, a.Pass (simulate (ask, publish)) ys.toFinset ∧
      ∃ y Q, Replies ask (input a ys) y ∧ Quotes publish y Q) :
    ∃ d, AttemptOK a ask publish xs d := by
  classical
  have each := fun ys hy =>
    eventually_checked (good ys hy).1 (good ys hy).2
  choose! date ready using each
  let i := max a.start (max (xs.toFinset.sup Nat.succ) ((subsets xs).toFinset.sup date))
  have after (ys) (hy : ys ∈ subsets xs) : date ys ≤ i :=
    (le_sup (f := date) (List.mem_toFinset.mpr hy)).trans
      ((le_max_right ..).trans (le_max_right ..))
  choose! bound works using fun ys hy => ready ys hy i (after ys hy)
  let cap (ys) := (0 :: xs).toFinset.sup (bound ys)
  let t := (subsets xs).toFinset.sup cap
  let n := max (i + 1) (max a.steps t)
  refine ⟨(i, n, t), le_max_left .., fun j hj => ?_, (show i + 1 ≤ n from le_max_left ..),
    (le_max_left ..).trans (le_max_right ..), fun ys hy j hj => ?_⟩
  · exact (le_sup (f := Nat.succ) (List.mem_toFinset.mpr hj)).trans
      ((le_max_left ..).trans (le_max_right ..))
  have enough : bound ys j ≤ t :=
    (le_sup (f := bound ys) (List.mem_toFinset.mpr hj)).trans
      (le_sup (f := cap) (List.mem_toFinset.mpr hy))
  exact works ys hy j n (enough.trans ((le_max_right ..).trans (le_max_right ..))) t enough

/-- Holding a uniform revision budget along the coded inputs forces
a waiting program for the same experiment. -/
theorem wait_of_success_on {W : WorldStream (ℕ → ℚ)} (success : SucceedsOn W ask publish)
    (boxes : Boxes W) (base : S.Nonempty) (kept : ∀ i, (stream ℚ S).atDay i ⊆ W.atDay i) :
    ∃ (a : Trial) (c : Code),
      (∀ F, Allowed S F → a.Pass (simulate (ask, publish)) F) ∧
      a.Waits (simulate (ask, publish)) S c := by
  let D := simulate (ask, publish)
  have loc : Local D := local_of_probe (oracle ask) (causal publish)
  have safeCode := Coding.safe_on base kept boxes.cube boxes.symm
  obtain ⟨a, available⟩ := Trial.realized_of_codes base
    (fun i => ⟨_, kept i (Coding.zero_mem base i)⟩) boxes.width loc
    (fun x => simulated_on success _ (safeCode x))
  obtain ⟨c, searcher⟩ := search (attemptOK_prim a ask publish)
  refine ⟨a, c, fun F hF => (available F hF).2, fun xs hxs => ?_⟩
  have someTest : ∃ d, AttemptOK a ask publish xs d := by
    apply successful_attempt
    intro ys hy
    obtain ⟨G, hG, sub⟩ := hxs
    obtain ⟨⟨x, eq⟩, pass⟩ := available ys.toFinset
      ⟨G, hG, (subset_of_mem hy).trans sub⟩
    have safe := safeCode x
    rw [eq] at safe
    obtain ⟨y, Q, replies, quotes, _⟩ := success _ safe
    exact ⟨pass, y, Q, replies, quotes⟩
  obtain ⟨n, found, i, t, ok⟩ := searcher xs someTest
  exact ⟨n, found, i, ok.ready⟩

theorem wait_of_success (success : Succeeds S ask publish) (base : S.Nonempty) :
    ∃ (a : Trial) (c : Code),
      (∀ F, Allowed S F → a.Pass (simulate (ask, publish)) F) ∧
      a.Waits (simulate (ask, publish)) S c :=
  wait_of_success_on success (boxes S) base (fun _ => Set.Subset.rfl)

end Rati.LogicalInduction.Universal.Groups.Program
