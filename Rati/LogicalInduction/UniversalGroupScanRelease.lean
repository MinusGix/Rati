/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupScanRead
import Rati.LogicalInduction.UniversalGroupPresent

/-!
# Effective release without recognizing permanent supports

The learner can decide whether a proposed support uses too many groups.
Each support violating the cap must eventually be excluded. Search only
for those exclusion witnesses, then combine the resulting dates with any
other computable delays. The released part of a world can still change
its support in the future.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {W : WorldStream (ℕ → ℚ)} {P Q : Market ℕ ℚ} {q : Portfolio ℕ ℚ}
  {m n k i j : ℕ} {block wait : ℕ → ℕ} {C d : ℚ}

variable {K : ℕ}

open Primrec in
private theorem dedup_prim : Primrec (@List.dedup ℕ _) := by
  have mem : PrimrecRel (fun (xs : List ℕ) (x : ℕ) => x ∈ xs) :=
    Primrec.eq.exists_mem_list.of_eq fun _ _ => by simp
  have step : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ) =>
      if p.1 ∈ p.2 then p.2 else p.1 :: p.2) :=
    Primrec.ite (mem.comp (snd.comp snd) (fst.comp snd)) (snd.comp snd)
      (list_cons.comp (fst.comp snd) (snd.comp snd))
  refine (list_foldr .id (const []) step).of_eq fun xs => ?_
  change xs.foldr (fun j ys => if j ∈ ys then ys else j :: ys) [] = xs.dedup
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.foldr_cons, ih, List.dedup_cons, List.mem_dedup]

/-- A computable labeling decides any fixed upper bound on the
number of different labels visited by a finite input. -/
theorem image_bound_computable (comp : Computable block) (K : ℕ) :
    ComputablePred (fun xs : List ℕ => (xs.toFinset.image block).card ≤ K) := by
  have test : PrimrecPred (fun ys : List ℕ => ys.dedup.length ≤ K) :=
    Primrec.nat_le.comp (Primrec.list_length.comp dedup_prim) (.const K)
  have eff : ComputablePred (fun xs : List ℕ => (xs.map block).dedup.length ≤ K) :=
    (test.decide.to_comp.comp (labels_computable comp)).computablePred
  apply eff.of_eq
  intro xs
  have eq : xs.toFinset.image block = (xs.map block).toFinset := by ext; simp
  rw [eq, List.card_toFinset]

/-- Limit only the groups that can already be visible together. -/
def VisibleOverlap (W : WorldStream (ℕ → ℚ)) (block : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ i F, Together W i F → (∀ j ∈ F, block j ≤ i) → (F.image block).card ≤ K

/-- Require all extra delays while keeping a uniform overlap cap.
No test for positive persistence is used. -/
theorem EffectiveGrouping.release_of_exclusions (group : EffectiveGrouping (persistent W))
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset)
    (eff : Computable wait) :
    ∃ block : ℕ → ℕ, Computable block ∧ Monotone block ∧ (∀ j, j < block j) ∧
      (∀ j, wait (j + 1) < block j) ∧ ∃ K, VisibleOverlap (publications W) block K := by
  obtain ⟨b, comp, late, K, cap⟩ := group
  let S := {F : Finset ℕ | (F.image b).card ≤ K}
  have sub : persistent W ⊆ S := fun _ h => cap _ h
  obtain ⟨done, ready, enough⟩ :=
    computable_settles_of_superset sub drop (image_bound_computable comp K).to_re
  let g (j : ℕ) := max (b j) (max (wait (j + 1)) (done (j + 1)))
  have rate : Computable g := Primrec.nat_max.to_comp.comp comp
    (Primrec.nat_max.to_comp.comp (eff.comp Computable.succ) (ready.comp Computable.succ))
  obtain ⟨L, bound⟩ := release_overlap (g := g) late ⟨0, fun _ _ => le_max_left ..⟩
  have delay (j : ℕ) : max (wait (j + 1)) (done (j + 1)) < release g j :=
    (le_max_right ..).trans_lt (release_wait g j)
  refine ⟨release g, release_computable rate, release_mono g, release_late g,
    fun j => (le_max_left ..).trans_lt (delay j), L + 2 * K, ?_⟩
  intro i F on visible
  apply (bound F).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rcases F.eq_empty_or_nonempty with empty | hit
  · simp [empty]
  have byNow := (le_max_right ..).trans_lt (delay (F.max' hit))
  have limit := byNow.le.trans ((visible _ (F.max'_mem hit)).trans (publication_strict.id_le i))
  exact enough _ _ limit F (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (F.le_max' _ hj))) on

/-- A uniform cap on currently visible supports pays for releasing
groups on the moving stream itself. -/
theorem VisibleOverlap.truncate (overlap : VisibleOverlap W block K) (boxes : Boxes W)
    (live : ∀ i, (W.atDay i).Nonempty) (late : ∀ j, j < block j)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    IsLogicalInductorStream W eval Set.univ (fun i j => if block j ≤ i then P i j else 0) ∧
      Approaches W eval P (fun i j => if block j ≤ i then P i j else 0) := by
  obtain ⟨m, _, var⟩ := variation_of_li safe
  obtain ⟨n, ok⟩ := (daily_of_safe safe).feasible
  refine reconstruct live safe (fun j => ⟨0, 2, zero_le_two, boxes.width 0 j⟩) ?_ ?_
  · refine ⟨_, _, project_variation_of_windows (U := W) (K := K)
      (fun _ => Set.Subset.rfl) block ?_ (var.later (le_max_left m n))
      (fun i hi => ok i ((le_max_right ..).trans hi))⟩
    intro i
    let S := {F : Finset ℕ | Together W i F ∧ ∀ j ∈ F, block j ≤ i}
    refine ⟨S, boxes.local_subset (fun _ h => h.1),
      (fun F h => overlap i F h.1 h.2), fun w hw => ?_⟩
    let F := (range i).filter fun j => block j ≤ i ∧ w j ≠ 0
    have on : Together W i F := ⟨w, hw, fun _ hj => (mem_filter.mp hj).2.2⟩
    refine ⟨fun j => ?_, F, ⟨on, fun _ hj => (mem_filter.mp hj).2.1⟩, fun j out => ?_⟩
    · dsimp only
      split
      · exact boxes.cube i w hw j
      simp
    dsimp only
    split
    · next enabled =>
      exact by_contradiction fun ne =>
        out (mem_filter.mpr ⟨mem_range.mpr ((late j).trans_le enabled), enabled, ne⟩)
    rfl
  intro j a ε pos
  exact ⟨max a (block j), le_max_left .., by simpa [le_max_right] using pos.le⟩

end Rati.LogicalInduction.Universal.Groups
