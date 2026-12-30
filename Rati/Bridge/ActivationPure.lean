/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ActivationAlternatives

/-!
# Branch certificates for simultaneous bounds on pure policies

Each branch assigns one signal to Direct, Expand or Buy. At a leaf,
one workload must cap every completion of the partial policy. The test
retains fees already incurred and gives each remaining signal its best
gross gain for free. Distinct leaves may use different workloads.
-/

namespace Rati.Bridge.ActivationPure

open Finset Activation ActivationAlternatives

inductive Tree (S I : Type)
  | leaf (i : I)
  | split (s : S) (direct expand buy : Tree S I)

section Verification

variable {B S I : Type} [Fintype B] [DecidableEq S] (seen : B → Finset S)
    (pE pB : I → S → ℚ) (cE cB : I → B → ℚ) (cap : I → ℚ)

private def visit : Tree S I → Finset S → Finset S → Finset S → Bool
  | .leaf i, E, T, R =>
    decide (value seen (pE i) (pB i) (cE i) (cB i) E T +
      ∑ s ∈ R, max 0 (max (pE i s) (pB i s)) ≤ cap i)
  | .split s direct expand buy, E, T, R =>
    let rest := R.erase s
    decide (s ∈ R) && (visit direct E T rest &&
      (visit expand (insert s E) T rest && visit buy E (insert s T) rest))

/-- Enlarging a trigger can only increase its setup bill. -/
private theorem net_extension {p : S → ℚ} {c : B → ℚ} (hc : ∀ b, 0 ≤ c b)
    {E U : Finset S} (sub : E ⊆ U) :
    net seen p c U ≤ net seen p c E + ∑ s ∈ U \ E, p s := by
  have hit : active seen E ⊆ active seen U := by
    intro b hb
    obtain ⟨s,hs,mem⟩ := (mem_active _ _ _).mp hb
    exact (mem_active _ _ _).mpr ⟨s, sub hs, mem⟩
  have paid := sum_le_sum_of_subset_of_nonneg hit (fun b _ _ => hc b)
  rw [net, net, sum_sdiff_eq_sub sub]
  linarith only [paid]

private theorem leaf_bound (i : I) (fees : ∀ b, 0 ≤ cE i b ∧ 0 ≤ cB i b)
    {U V E T R : Finset S} (disj : Disjoint U V) (e : E ⊆ U) (t : T ⊆ V)
    (u : U \ E ⊆ R) (v : V \ T ⊆ R) :
    value seen (pE i) (pB i) (cE i) (cB i) U V ≤
      value seen (pE i) (pB i) (cE i) (cB i) E T +
        ∑ s ∈ R, max 0 (max (pE i s) (pB i s)) := by
  let g := fun s => max 0 (max (pE i s) (pB i s))
  have extra : (∑ s ∈ U \ E, pE i s) + ∑ s ∈ V \ T, pB i s ≤ ∑ s ∈ R, g s := by
    calc
      _ ≤ (∑ s ∈ U \ E, g s) + ∑ s ∈ V \ T, g s := add_le_add
        (sum_le_sum fun _ _ => (le_max_left _ _).trans (le_max_right _ _))
        (sum_le_sum fun _ _ => (le_max_right _ _).trans (le_max_right _ _))
      _ ≤ _ := by
        rw [← sum_union (disj.mono sdiff_subset sdiff_subset)]
        exact sum_le_sum_of_subset_of_nonneg (union_subset u v) fun _ _ _ => le_max_left _ _
  unfold value
  linarith only [net_extension seen (p := pE i) (fun b => (fees b).1) e,
    net_extension seen (p := pB i) (fun b => (fees b).2) t, extra]

private theorem visit_sound (fees : ∀ i b, 0 ≤ cE i b ∧ 0 ≤ cB i b)
    {U V : Finset S} (disj : Disjoint U V) (tree : Tree S I) {E T R : Finset S}
    (ok : visit seen pE pB cE cB cap tree E T R = true)
    (e : E ⊆ U) (t : T ⊆ V) (u : U \ E ⊆ R) (v : V \ T ⊆ R) :
    ∃ i, value seen (pE i) (pB i) (cE i) (cB i) U V ≤ cap i := by
  induction tree generalizing E T R with
  | leaf i =>
    rw [visit, decide_eq_true_eq] at ok
    exact ⟨i, (leaf_bound seen pE pB cE cB i (fees i) disj e t u v).trans ok⟩
  | split s direct expand buy hd he hb =>
    simp only [visit, Bool.and_eq_true] at ok
    have skip {X Y : Finset S} (sub : X \ Y ⊆ R) (no : s ∉ X) : X \ Y ⊆ R.erase s :=
      fun _ hx => mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_sdiff.mp hx).1 no, sub hx⟩
    have take {X Y : Finset S} (sub : X \ Y ⊆ R) : X \ insert s Y ⊆ R.erase s := by
      intro a ha
      simp only [mem_sdiff, mem_insert, not_or] at ha
      exact mem_erase.mpr ⟨ha.2.1, sub (mem_sdiff.mpr ⟨ha.1, ha.2.2⟩)⟩
    by_cases hu : s ∈ U
    · exact he ok.2.2.1 (insert_subset hu e) t (take u) (skip v (disjoint_left.mp disj hu))
    by_cases hv : s ∈ V
    · exact hb ok.2.2.2 e (insert_subset hv t) (skip u hu) (take v)
    exact hd ok.2.1 e t (skip u hu) (skip v hv)

private theorem visit_complete
    (h : ∀ E T, Disjoint E T → ∃ i, value seen (pE i) (pB i) (cE i) (cB i) E T ≤ cap i)
    (R E T : Finset S) (et : Disjoint E T) (er : Disjoint E R) (tr : Disjoint T R) :
    ∃ tree, visit seen pE pB cE cB cap tree E T R = true := by
  induction R using Finset.induction_on generalizing E T with
  | empty =>
    obtain ⟨i,hi⟩ := h E T et
    exact ⟨.leaf i, by simpa [visit] using hi⟩
  | @insert s R hs ih =>
    rw [disjoint_insert_right] at er tr
    obtain ⟨d,hd⟩ := ih E T et er.2 tr.2
    obtain ⟨e,he⟩ := ih (insert s E) T (disjoint_insert_left.mpr ⟨tr.1,et⟩)
      (disjoint_insert_left.mpr ⟨hs,er.2⟩) tr.2
    obtain ⟨b,hb⟩ := ih E (insert s T) (disjoint_insert_right.mpr ⟨er.1,et⟩)
      er.2 (disjoint_insert_left.mpr ⟨hs,tr.2⟩)
    exact ⟨.split s d e b, by simp [visit, erase_insert hs, hd, he, hb]⟩

end Verification

variable {B S I : Type} [Fintype B] [Fintype S] [DecidableEq S] [Fintype I]
    (seen : B → Finset S) (pE pB : I → S → ℚ) (cE cB : I → B → ℚ) (cap : I → ℚ)

/-- Check all fees once, then verify the tree starting with no assigned signals. -/
def check (tree : Tree S I) : Bool :=
  decide (∀ i b, 0 ≤ cE i b ∧ 0 ≤ cB i b) &&
    visit seen pE pB cE cB cap tree ∅ ∅ univ

/-- Every deterministic policy has at least one workload at or below its cap. -/
theorem check_sound (tree : Tree S I) (ok : check seen pE pB cE cB cap tree = true) :
    ∀ E T, Disjoint E T → ∃ i, value seen (pE i) (pB i) (cE i) (cB i) E T ≤ cap i := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  intro E T disj
  exact visit_sound seen pE pB cE cB cap ok.1 disj tree ok.2
    (empty_subset _) (empty_subset _) (subset_univ _) (subset_univ _)

/-- With nonnegative fees every valid bound has a certificate. In the worst
case a full tree can defer selection of a workload until all signals are assigned. -/
theorem check_complete (fees : ∀ i b, 0 ≤ cE i b ∧ 0 ≤ cB i b)
    (h : ∀ E T, Disjoint E T → ∃ i, value seen (pE i) (pB i) (cE i) (cB i) E T ≤ cap i) :
    ∃ tree, check seen pE pB cE cB cap tree = true := by
  obtain ⟨tree,ok⟩ := visit_complete seen pE pB cE cB cap h univ ∅ ∅
    (by simp) (by simp) (by simp)
  refine ⟨tree, ?_⟩
  rw [check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fees, ok⟩

end Rati.Bridge.ActivationPure
