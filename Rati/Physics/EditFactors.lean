/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.Experiment
public import Mathlib.Data.Set.Basic

/-!
# Independent factors of finite edit histories

Start with an alphabet of edits and a result for each finite word. No coordinates
of the result, commutation laws, inverses or finiteness of the alphabet are assumed.
A cut asks whether equality of results is exactly equality on both replays.
-/

@[expose] public section

namespace Rati.Physics.EditFactors

variable {I X Y : Type}

open scoped Classical in
/-- Replay just the edits in A, preserving their order. -/
noncomputable def keep (A : Set I) (u : List I) : List I :=
  u.filter fun i => decide (i ∈ A)

@[simp] theorem keep_nil (A : Set I) : keep A [] = [] := rfl

@[simp] theorem keep_append (A : Set I) (u v : List I) :
    keep A (u ++ v) = keep A u ++ keep A v := List.filter_append _ _

@[simp] theorem keep_one {A : Set I} {i : I} (h : i ∈ A) : keep A [i] = [i] := by
  simp [keep, h]

@[simp] theorem drop_one {A : Set I} {i : I} (h : i ∉ A) : keep A [i] = [] := by
  simp [keep, h]

@[simp] theorem keep_univ (u : List I) : keep Set.univ u = u := by
  simp [keep]

@[simp] theorem keep_empty (u : List I) : keep ∅ u = [] := by
  simp [keep]

theorem keep_keep (A B : Set I) (u : List I) :
    keep A (keep B u) = keep (A ∩ B) u := by
  simp only [keep, List.filter_filter]
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp

theorem keep_congr {A B : Set I} {u : List I}
    (h : ∀ i ∈ u, i ∈ A ↔ i ∈ B) : keep A u = keep B u := by
  apply List.filter_congr
  intro i hi
  simp [h i hi]

/-- The forward implication rules out cancellation between the two sides.
The reverse implication rules out extra information in their interleaving. -/
def Cut (run : List I → X) (A : Set I) : Prop :=
  ∀ u v, run u = run v ↔
    run (keep A u) = run (keep A v) ∧ run (keep Aᶜ u) = run (keep Aᶜ v)

variable {run : List I → X} {A B : Set I}

theorem cut_univ (run : List I → X) : Cut run Set.univ := by
  intro u v
  simp

theorem Cut.compl (h : Cut run A) : Cut run Aᶜ := by
  intro u v
  rw [compl_compl, h u v, and_comm]

/-- Crossing decompositions admit a common refinement. -/
theorem Cut.inter (ha : Cut run A) (hb : Cut run B) : Cut run (A ∩ B) := by
  intro u v
  have refine (x y : List I) := (ha x y).trans
    (and_congr (hb (keep A x) (keep A y)) Iff.rfl)
  have left : A ∩ (A ∩ B)ᶜ = A ∩ Bᶜ := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have right : Aᶜ ∩ (A ∩ B)ᶜ = Aᶜ := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [refine u v, ha (keep (A ∩ B)ᶜ u) (keep (A ∩ B)ᶜ v)]
  simp only [keep_keep, left, right, Set.inter_comm B A, Set.inter_comm Bᶜ A, and_assoc]

theorem Cut.union (ha : Cut run A) (hb : Cut run B) : Cut run (A ∪ B) := by
  simpa using (ha.compl.inter hb.compl).compl

/-- Edits belong together when every exact split puts them on the same side. -/
def component (run : List I → X) (i : I) : Set I :=
  {j | ∀ A, Cut run A → (i ∈ A ↔ j ∈ A)}

theorem mem_component (run : List I → X) (i : I) : i ∈ component run i :=
  fun _ _ => Iff.rfl

theorem component_eq {i j : I} (h : j ∈ component run i) :
    component run i = component run j := by
  ext k
  exact ⟨fun g A c => (h A c).symm.trans (g A c), fun g A c => (h A c).trans (g A c)⟩

/-- On a finite set of letters a component can be isolated by finitely many cuts. -/
private theorem isolate (run : List I → X) (i : I) (s : Finset I) :
    ∃ A, Cut run A ∧ i ∈ A ∧ ∀ j ∈ s, j ∈ A → j ∈ component run i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, cut_univ run, Set.mem_univ i, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨A, ha, hi, hs⟩ := ih
    by_cases hj : j ∈ component run i
    · refine ⟨A, ha, hi, fun k hk h => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hj
      · exact hs k hk h
    · obtain ⟨B, hb, hbi, hbj⟩ : ∃ B, Cut run B ∧ i ∈ B ∧ j ∉ B := by
        by_contra! h
        apply hj
        intro B hb
        exact ⟨h B hb, fun hj' => by
          by_contra hi'
          exact h Bᶜ hb.compl hi' hj'⟩
      refine ⟨_, ha.inter hb, ⟨hi, hbi⟩, fun k hk h => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (hbj h.2).elim
      · exact hs k hk h.1

/-- Even for infinitely many edits, every component is itself an exact cut. -/
theorem cut_component (run : List I → X) (i : I) : Cut run (component run i) := by
  classical
  intro u v
  obtain ⟨A, ha, hi, hs⟩ := isolate run i (u ++ v).toFinset
  have agree (j) (hj : j ∈ u ++ v) : j ∈ component run i ↔ j ∈ A :=
    ⟨fun h => (h A ha).mp hi, hs j (List.mem_toFinset.mpr hj)⟩
  have hu (j) (hj : j ∈ u) := agree j (List.mem_append_left v hj)
  have hv (j) (hj : j ∈ v) := agree j (List.mem_append_right u hj)
  rw [keep_congr hu, keep_congr hv,
    keep_congr (A := (component run i)ᶜ) (B := Aᶜ) (fun j hj => not_congr (hu j hj)),
    keep_congr (A := (component run i)ᶜ) (B := Aᶜ) (fun j hj => not_congr (hv j hj))]
  exact ha u v

/-- Equality on each component is a complete invariant of a reachable result. -/
theorem reconstruct (run : List I → X) (u v : List I) :
    run u = run v ↔
      ∀ i, run (keep (component run i) u) = run (keep (component run i) v) := by
  classical
  refine ⟨fun h i => ((cut_component run i u v).mp h).1, fun h => ?_⟩
  suffices ∀ s : Finset I, ∀ x y : List I, (∀ j ∈ x ++ y, j ∈ s) →
      (∀ i, run (keep (component run i) x) = run (keep (component run i) y)) →
      run x = run y from
    this (u ++ v).toFinset u v (fun _ hj => List.mem_toFinset.mpr hj) h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x y cover _
    have empty : x ++ y = [] := List.eq_nil_iff_forall_not_mem.mpr fun j hj =>
      Finset.notMem_empty j (cover j hj)
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp empty
    rfl
  | @insert i s _ ih =>
    intro x y cover same
    refine (cut_component run i x y).mpr ⟨same i, ih _ _ ?_ ?_⟩
    · rw [← keep_append]
      intro j hj
      obtain ⟨mem, out⟩ := List.mem_filter.mp hj
      rcases Finset.mem_insert.mp (cover j mem) with rfl | hj'
      · simp [mem_component] at out
      · exact hj'
    · intro j
      rw [keep_keep, keep_keep]
      by_cases hj : j ∈ component run i
      · simp [← component_eq hj]
      · have disj : component run j ∩ (component run i)ᶜ = component run j := by
          ext k
          exact ⟨fun hk => hk.1, fun hk => ⟨hk, fun hki =>
            hj ((component_eq hki).symm ▸ (component_eq hk ▸ mem_component run j))⟩⟩
        rw [disj, same j]

/-- The entire family of cuts is recovered, including arbitrary unions of components. -/
theorem cut_iff (run : List I → X) (A : Set I) :
    Cut run A ↔ ∀ i ∈ A, component run i ⊆ A := by
  refine ⟨fun h i hi _ hj => (hj A h).mp hi, fun h u v => ?_⟩
  have part (i : I) (w : List I) (hi : i ∈ A) :
      keep (component run i) (keep A w) = keep (component run i) w ∧
      keep (component run i) (keep Aᶜ w) = [] := by
    have empty : component run i ∩ Aᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hj => hj.2 (h i hi hj.1)
    simp [keep_keep, empty, Set.inter_eq_self_of_subset_left (h i hi)]
  have other (i : I) (w : List I) (hi : i ∉ A) :
      keep (component run i) (keep A w) = [] ∧
      keep (component run i) (keep Aᶜ w) = keep (component run i) w := by
    have sub : component run i ⊆ Aᶜ := by
      intro j hj hj'
      exact hi (h j hj' (component_eq hj ▸ mem_component run i))
    have empty : component run i ∩ A = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hj => sub hj.1 hj.2
    simp [keep_keep, empty, Set.inter_eq_self_of_subset_left sub]
  rw [reconstruct run u v, reconstruct run (keep A u), reconstruct run (keep Aᶜ u),
    ← forall_and]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ A
  · simp [(part i u hi).1, (part i v hi).1, (part i u hi).2, (part i v hi).2]
  · simp [(other i u hi).1, (other i v hi).1, (other i u hi).2, (other i v hi).2]

/-- Distinct blocks, including those with only the default result. -/
abbrev Block (run : List I → X) := ↥(Set.range (component run))

/-- The local outcome at a block is measured by replay from the same baseline. -/
noncomputable def profile (run : List I → X) (w : List I) (b : Block run) : X :=
  run (keep b.val w)

theorem profile_eq_iff (run : List I → X) (u v : List I) :
    profile run u = profile run v ↔ run u = run v := by
  rw [reconstruct run u v]
  constructor
  · exact fun h i => congrFun h ⟨_, i, rfl⟩
  · intro h
    funext b
    rcases b with ⟨_, i, rfl⟩
    exact h i

private theorem block_inter {b c : Block run} (h : b ≠ c) : b.val ∩ c.val = ∅ := by
  rcases b with ⟨_, i, rfl⟩
  rcases c with ⟨_, j, rfl⟩
  exact Set.eq_empty_of_forall_notMem fun _ hk =>
    h (Subtype.ext ((component_eq hk.1).trans (component_eq hk.2).symm))

/-- Replace a block with any of its attainable settings while preserving all others. -/
theorem replace (run : List I → X) (b : Block run) (u v : List I) :
    let w := keep b.val u ++ keep b.valᶜ v
    profile run w b = profile run u b ∧
      ∀ c ≠ b, profile run w c = profile run v c := by
  refine ⟨by simp [profile, keep_keep], fun c hc => ?_⟩
  have sub : c.val ⊆ b.valᶜ := fun j hj hbj => by
    have h : j ∈ c.val ∩ b.val := ⟨hj, hbj⟩
    rw [block_inter hc] at h
    exact h
  simp [profile, keep_keep, block_inter hc, Set.inter_eq_self_of_subset_left sub]

/-- The image is a restricted product. Only finitely many coordinates can differ
from the baseline, and this is the only joint constraint on local settings. -/
theorem attainable_iff (run : List I → X) (p : Block run → X) :
    (∃ w, profile run w = p) ↔ (∀ b, ∃ u, profile run u b = p b) ∧
      ∃ s : Finset (Block run), ∀ b ∉ s, p b = run [] := by
  classical
  constructor
  · rintro ⟨w, rfl⟩
    let block (i : I) : Block run := ⟨_, i, rfl⟩
    refine ⟨fun _ => ⟨w, rfl⟩, (w.map block).toFinset, fun b hb => ?_⟩
    suffices keep b.val w = [] by rw [profile, this]
    apply List.filter_eq_nil_iff.mpr
    intro i hi hi'
    apply hb
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨i, hi, ?_⟩
    rcases b with ⟨_, j, rfl⟩
    exact Subtype.ext (component_eq (of_decide_eq_true hi')).symm
  · rintro ⟨localFit, s, outside⟩
    induction s using Finset.induction_on generalizing p with
    | empty => exact ⟨[], funext fun b => by simpa [profile] using (outside b (by simp)).symm⟩
    | @insert b s _ ih =>
      obtain ⟨u, hu⟩ := localFit b
      let q (c : Block run) := if c = b then run [] else p c
      have fit (c) : ∃ v, profile run v c = q c := by
        by_cases h : c = b
        · exact ⟨[], by simp [profile, q, h]⟩
        · simpa [q, h] using localFit c
      obtain ⟨v, hv⟩ := ih q fit (fun c hc => by
        by_cases h : c = b
        · simp [q, h]
        · simp [q, h, outside c (by simp [hc, h])])
      refine ⟨keep b.val u ++ keep b.valᶜ v, ?_⟩
      funext c
      by_cases h : c = b
      · subst c
        exact (replace run b u v).1.trans hu
      · rw [(replace run b u v).2 c h, hv]
        simp [q, h]

/-- Only the equality pattern of word results matters for the partition. -/
theorem component_invariant {other : List I → Y}
    (h : ∀ u v, run u = run v ↔ other u = other v) :
    component run = component other := by
  have cuts (A : Set I) : Cut run A ↔ Cut other A := by simp only [Cut, h]
  funext i
  ext j
  simp only [component, Set.mem_ofPred_eq, cuts]

end Rati.Physics.EditFactors
