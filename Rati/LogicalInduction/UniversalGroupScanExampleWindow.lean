/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupScan

/-!
# Singleton deadlines for sparse support laws

A claim that can still be nonzero when its window starts can never
disappear. For uniformly bounded persistent support sizes this condition
suffices. Negative evidence gives a date after which each finite prefix
already observes the size bound, even if larger transients remain outside.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {W : WorldStream (ℕ → ℚ)} {P Q : Market ℕ ℚ} {q : Portfolio ℕ ℚ}
  {m n k i j : ℕ} {block wait : ℕ → ℕ} {C d : ℚ}

/-- A computable date after which each individually possible claim stays possible. -/
def SingletonDeadlines (W : WorldStream (ℕ → ℚ)) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ j, Together W (f j) {j} → {j} ∈ persistent W

private theorem singleton_unit (boxes : Boxes W) (active : Together W i {j}) :
    Pi.single j (1 : ℚ) ∈ W.atDay i ∧ (0 : ℕ → ℚ) ∈ W.atDay i := by
  obtain ⟨w, hw, on⟩ := active
  have ne := on j (mem_singleton_self _)
  refine ⟨boxes.fill i w hw _ ?_ ?_, boxes.fill i w hw _ (by simp) (fun _ _ => rfl)⟩
  · intro t
    by_cases eq : t = j
    · simp [eq]
    simp [Pi.single_eq_of_ne eq]
  exact fun t h => Pi.single_eq_of_ne (show t ≠ j from fun eq => ne (eq ▸ h)) _

/-- A disappearing coordinate would make a portfolio of zero final
spread have positive spread at the start of the window. -/
theorem WindowEstimate.singleton (bound : WindowEstimate W wait C) (one : 1 ≤ C)
    (boxes : Boxes W) (active : Together W (roundEnd (wait (j + 1))) {j}) :
    {j} ∈ persistent W := by
  let q : Portfolio ℕ ℚ := Finsupp.single j 1
  have sub : q.support ⊆ range (j + 1) := by simp [q]
  have keep (k : ℕ) (hk : wait (j + 1) ≤ k) : Together W (roundEnd k) {j} := by
    induction k, hk using Nat.le_induction with
    | base => exact active
    | succ k hk ih =>
      by_contra gone
      have silent (w) (hw : w ∈ W.atDay (roundEnd (k + 1))) : w j = 0 :=
        by_contradiction fun ne => gone ⟨w, hw, by simpa using ne⟩
      have width : Spread (W.atDay (roundEnd (k + 1))) eval q 0 := by
        intro w hw z hz
        simp [q, eval, silent w hw, silent z hz]
      obtain ⟨unit, zero⟩ := singleton_unit boxes ih
      have against := bound.scale one hk sub le_rfl width _ unit _ zero
      norm_num [q, eval, value_zero_left] at against
  intro n
  exact (keep (max n (wait (j + 1))) (le_max_right ..)).earlier
    ((le_max_left ..).trans (roundEnd_strict.id_le _))

theorem WindowBound.singleton_deadlines (window : WindowBound W) (boxes : Boxes W) :
    SingletonDeadlines W := by
  obtain ⟨wait, C, eff, one, bound⟩ := window
  have clock : Primrec roundEnd := by
    exact (Primrec.nat_sub.comp (Primrec.nat_mul.comp Primrec.succ Primrec.succ)
      (Primrec.const 1)).of_eq fun k => by simp [roundEnd, pow_two]
  exact ⟨_, clock.to_comp.comp (eff.comp Computable.succ), fun _ => bound.singleton one boxes⟩

private theorem sparse_bound {K : ℕ} {w : ℕ → ℚ} (boxes : Boxes W)
    (small : ∀ F ⊆ range m, Together W i F → F.card ≤ K)
    (keep : ∀ j < m, Together W i {j} → {j} ∈ persistent W)
    (sub : q.support ⊆ range m) (width : Spread (W.atDay n) eval q 1) (hw : w ∈ W.atDay i) :
    |value w q| ≤ K := by
  let F := q.support.filter (fun j => w j ≠ 0)
  have size : F.card ≤ K := small F ((filter_subset ..).trans sub)
    ⟨w, hw, fun _ hj => (mem_filter.mp hj).2⟩
  have term (j) (hj : j ∈ F) : |q j * w j| ≤ 1 := by
    obtain ⟨inside, ne⟩ := mem_filter.mp hj
    have active : Together W i {j} := ⟨w, hw, by simpa using ne⟩
    obtain ⟨unit, zero⟩ := singleton_unit boxes (keep j (mem_range.mp (sub inside)) active n)
    have hi := width _ unit _ zero
    have lo := width _ zero _ unit
    simp only [eval, id_eq, value_single_left, mul_one, value_zero_left] at hi lo
    have limit : |q j| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul]
    exact (mul_le_mul limit (boxes.cube i _ hw j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have eq : value w q = ∑ j ∈ F, q j * w j := by
    symm
    refine sum_subset (filter_subset ..) fun j hj gone => ?_
    rw [show w j = 0 from by_contradiction fun ne => gone (mem_filter.mpr ⟨hj, ne⟩), mul_zero]
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum term).trans
  simpa using (Nat.cast_le.mpr size : (F.card : ℚ) ≤ K)

/-- The size bound is required only on perpetual support patterns. -/
theorem SingletonDeadlines.window_of_sparse (deadlines : SingletonDeadlines W)
    (boxes : Boxes W) (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset)
    {K : ℕ} (sparse : ∀ F ∈ persistent W, F.card ≤ K) : WindowBound W := by
  let S := {F : Finset ℕ | F.card ≤ K}
  have sub : persistent W ⊆ S := fun _ h => sparse _ h
  have test : REPred fun xs : List ℕ => xs.toFinset ∈ S := by
    simpa [S] using (image_bound_computable Computable.id K).to_re
  obtain ⟨done, ready, enough⟩ := computable_settles_of_superset sub drop test
  obtain ⟨f, comp, keep⟩ := deadlines
  let wait (m : ℕ) := max (done m) (release f m)
  have eff : Computable wait := Primrec.nat_max.to_comp.comp ready (release_computable comp)
  refine ⟨wait, 2 * K + 1, eff, by simp, ?_⟩
  intro m k hk q subQ width w hw v hv
  obtain ⟨left, right⟩ := max_le_iff.mp hk
  have stable (j) (hj : j < m) (on : Together W (roundEnd k) {j}) : {j} ∈ persistent W :=
    keep j (on.earlier ((release_wait f j).le.trans
      ((release_mono f hj.le).trans (right.trans (roundEnd_strict.id_le k)))))
  have small (F) (subF : F ⊆ range m) (active : Together W (roundEnd k) F) : F.card ≤ K :=
    enough m _ (left.trans (roundEnd_strict.id_le k)) F subF active
  change value w q - value v q ≤ _
  linarith only [(abs_le.mp (sparse_bound boxes small stable subQ width hw)).2,
    (abs_le.mp (sparse_bound boxes small stable subQ width hv)).1]

/-- With sparse persistent supports, individual deadlines are the
entire effective obstruction on live evidence. -/
theorem Program.scan_iff_deadlines (boxes : Boxes W)
    (drop : REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset)
    {K : ℕ} (sparse : ∀ F ∈ persistent W, F.card ≤ K) :
    Scan W ↔ (persistent W).Nonempty ∧ SingletonDeadlines W := by
  rw [scan_iff_window boxes drop]
  exact ⟨fun h => ⟨h.1, h.2.2.singleton_deadlines boxes⟩, fun h =>
    ⟨h.1, EffectiveGrouping.of_bounded_size sparse, h.2.window_of_sparse boxes drop sparse⟩⟩

end Rati.LogicalInduction.Universal.Groups
