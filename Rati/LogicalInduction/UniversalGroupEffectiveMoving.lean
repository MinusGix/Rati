/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupEffectiveDates

/-!
# Effective reconstruction on shrinking signed boxes

A computable grouping controls the number of simultaneous activation
dates. Waiting for negative evidence on transient patterns allows us
to replace the evidence at publication by permanent supports. Combine
both deadlines and release intervals together to preserve the grouping.

Daily exclusions and permanent membership only need to be recognizable.
Necessity uses just the exclusions. It applies already to programs that
succeed on safe constant targets with exact replies.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset
open Nat.Partrec (Code)

variable {W : WorldStream (ℕ → ℚ)} {wait block : ℕ → ℕ} {ask publish : Code}

/-- On each date all enabled nonzero coordinates form a permanent
pattern. If there are any, the largest such coordinate gives a single
window whose settlement deadline has passed. -/
theorem SettlesBy.visible (done : SettlesBy W wait) (boxes : Boxes W)
    (live : ∀ i, (W.atDay i).Nonempty) (late : ∀ j, j < block j)
    (delay : ∀ j, wait (j + 1) ≤ block j) (i : ℕ) (w) (hw : w ∈ W.atDay i) :
    (fun j => if block j ≤ i then w j else 0) ∈ (stream ℚ (persistent W)).atDay i := by
  let F := (range i).filter fun j => block j ≤ i ∧ w j ≠ 0
  have permanent : F ∈ persistent W := by
    rcases F.eq_empty_or_nonempty with empty | hit
    · rw [empty]
      exact fun n => (live n).elim fun v hv => ⟨v, hv, by simp⟩
    have ready := (delay _).trans (mem_filter.mp (max'_mem F hit)).2.1
    exact done _ i ready F (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' F j hj)))
      ⟨w, hw, fun _ hj => (mem_filter.mp hj).2.2⟩
  refine ⟨fun j => ?_, F, permanent, fun j out => ?_⟩
  · dsimp only
    split
    · exact boxes.cube i w hw j
    simp
  dsimp only
  split
  · next on =>
    exact by_contradiction fun ne =>
      out (mem_filter.mpr ⟨mem_range.mpr ((late j).trans_le on), on, ne⟩)
  rfl

/-- The grouping algorithm and a settlement bound can be supplied
directly, without any decidability assumption on the evidence. -/
theorem EffectiveGrouping.scan_of_settles (group : EffectiveGrouping (persistent W))
    (boxes : Boxes W) (base : (persistent W).Nonempty)
    (comp : Computable wait) (done : SettlesBy W wait) : Program.Scan W := by
  obtain ⟨b, eff, late, K, overlap⟩ := group
  let g (j : ℕ) := max (b j) (wait (j + 1))
  have rate : Computable g := Primrec.nat_max.to_comp.comp eff (comp.comp Computable.succ)
  obtain ⟨L, bound⟩ := release_overlap (g := g) late ⟨0, fun _ _ => le_max_left ..⟩
  have publish := release_computable rate
  obtain ⟨ask, out, impl⟩ := Program.compile publish (release_late g)
  have delay (j : ℕ) : wait (j + 1) ≤ release g j :=
    (le_max_right ..).trans (release_wait g j).le
  have controlled (F : Finset ℕ) (mem : F ∈ persistent W) :
      (F.image (release g)).card ≤ L + 2 * K :=
    (bound F).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (overlap F mem)) L)
  exact ⟨_, ask, out, publish, release_mono g, release_late g, impl,
    decodes_moving base boxes.kept boxes.cube (release_late g) controlled
      (done.visible boxes (persistent_nonempty.mp base) (release_late g) delay)⟩

namespace Program

/-- Negative evidence alone suffices for the necessary condition. -/
theorem SucceedsOn.necessary (success : SucceedsOn W ask publish) (boxes : Boxes W)
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset) :
    (persistent W).Nonempty ∧ EffectiveGrouping (persistent W) := by
  have constants : OnConstants W :=
    ⟨_, local_of_probe (oracle ask) (causal publish), simulated_on success⟩
  have live := constants.live fun j => ⟨1, fun _ hw => boxes.cube 0 _ hw j⟩
  have base := persistent_nonempty.mpr live
  exact ⟨base, success.grouping boxes base boxes.kept (exclusions_of_daily drop)⟩

theorem scan_grouping_iff_of_re (boxes : Boxes W)
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset)
    (keep : REPred fun xs : List ℕ => xs.toFinset ∈ persistent W) :
    Scan W ↔ (persistent W).Nonempty ∧ EffectiveGrouping (persistent W) := by
  constructor
  · intro scan
    obtain ⟨_, _, ok⟩ := scan.succeeds
    exact ok.necessary boxes drop
  rintro ⟨base, group⟩
  obtain ⟨_, comp, done⟩ := computable_settles drop keep
  exact group.scan_of_settles boxes base comp done

theorem moving_iff_of_re (boxes : Boxes W)
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset)
    (keep : REPred fun xs : List ℕ => xs.toFinset ∈ persistent W) :
    (∃ ask publish, SucceedsOn W ask publish) ↔
      (persistent W).Nonempty ∧ EffectiveGrouping (persistent W) := by
  refine ⟨?_, fun ok => ((scan_grouping_iff_of_re boxes drop keep).mpr ok).succeeds⟩
  rintro ⟨_, _, ok⟩
  exact ok.necessary boxes drop

theorem scan_moving_iff_of_re (boxes : Boxes W)
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset)
    (keep : REPred fun xs : List ℕ => xs.toFinset ∈ persistent W) :
    Scan W ↔ ∃ ask publish, SucceedsOn W ask publish :=
  (scan_grouping_iff_of_re boxes drop keep).trans (moving_iff_of_re boxes drop keep).symm

/-- The effective grouping criterion for decidable moving evidence. -/
theorem moving_iff (boxes : Boxes W)
    (daily : ComputablePred fun u : ℕ × List ℕ => Together W u.1 u.2.toFinset)
    (permanent : ComputablePred fun xs : List ℕ => xs.toFinset ∈ persistent W) :
    (∃ ask publish, SucceedsOn W ask publish) ↔
      (persistent W).Nonempty ∧ EffectiveGrouping (persistent W) :=
  moving_iff_of_re boxes daily.not.to_re permanent.to_re

/-- An effective scan with noisy replies and a monotone schedule is
possible exactly when some programs work on truthful constants. -/
theorem scan_moving_iff (boxes : Boxes W)
    (daily : ComputablePred fun u : ℕ × List ℕ => Together W u.1 u.2.toFinset)
    (permanent : ComputablePred fun xs : List ℕ => xs.toFinset ∈ persistent W) :
    Scan W ↔ ∃ ask publish, SucceedsOn W ask publish :=
  scan_moving_iff_of_re boxes daily.not.to_re permanent.to_re

end Program
end Rati.LogicalInduction.Universal.Groups
