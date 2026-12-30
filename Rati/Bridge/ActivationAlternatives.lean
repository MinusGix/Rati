/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Activation

/-!
# Two competing plans with separate setup fees

On each signal choose Direct, Expand or Buy. Gross gains are measured
against Direct. Each of the two assisted plans incurs its own setup fee
once per block in which it is used. The two trigger sets are disjoint.

Allocate both setup budgets across incident signals. After subtracting
the allocated fees, every signal independently chooses its best margin.
This gives an upper bound, with equality for suitable allocations.
-/

namespace Rati.Bridge.ActivationAlternatives

open Finset Activation

variable {B S : Type} [Fintype B] [DecidableEq S] (seen : B → Finset S)
    (pE pB : S → ℚ) (cE cB : B → ℚ)

def value (E T : Finset S) := net seen pE cE E + net seen pB cB T

def margin (p : S → ℚ) (x : B → S → ℚ) (s : S) := p s - ∑ b, x b s

variable [Fintype S]

def dual (xE xB : B → S → ℚ) :=
  ∑ s, max 0 (max (margin pE xE s) (margin pB xB s))

def check (E T : Finset S) (xE xB : B → S → ℚ) : Bool :=
  decide (Disjoint E T ∧ Feasible seen cE xE ∧ Feasible seen cB xB ∧
    dual pE pB xE xB = value seen pE pB cE cB E T)

private theorem allocated {p : S → ℚ} {c : B → ℚ} {x : B → S → ℚ}
    (ok : Feasible seen c x) (T : Finset S) :
    net seen p c T ≤ ∑ s ∈ T, margin p x s := by
  unfold net margin
  rw [sum_sub_distrib]
  apply sub_le_sub_left
  rw [sum_comm, active, sum_filter]
  refine sum_le_sum fun b _ => ?_
  split
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun s _ _ => ok.1 b s).trans (ok.2.2 b)
  · rename_i miss
    exact le_of_eq (sum_eq_zero fun s hs => ok.2.1 b s fun hit => miss ⟨s, hs, hit⟩)

theorem weak_duality {xE xB : B → S → ℚ} (he : Feasible seen cE xE)
    (hb : Feasible seen cB xB) {E T : Finset S} (disj : Disjoint E T) :
    value seen pE pB cE cB E T ≤ dual pE pB xE xB := by
  let d := fun s => max 0 (max (margin pE xE s) (margin pB xB s))
  calc
    _ ≤ (∑ s ∈ E, margin pE xE s) + ∑ s ∈ T, margin pB xB s :=
      add_le_add (allocated seen he E) (allocated seen hb T)
    _ ≤ (∑ s ∈ E, d s) + ∑ s ∈ T, d s := add_le_add
      (sum_le_sum fun _ _ => (le_max_left _ _).trans (le_max_right _ _))
      (sum_le_sum fun _ _ => (le_max_right _ _).trans (le_max_right _ _))
    _ ≤ _ := by
      rw [← sum_union disj]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_left _ _

theorem check_sound (E T : Finset S) (xE xB : B → S → ℚ)
    (ok : check seen pE pB cE cB E T xE xB = true) :
    Disjoint E T ∧ ∀ U V, Disjoint U V →
      value seen pE pB cE cB U V ≤ value seen pE pB cE cB E T := by
  obtain ⟨disj, he, hb, eq⟩ := of_decide_eq_true ok
  exact ⟨disj, fun _ _ h => (weak_duality seen pE pB cE cB he hb h).trans_eq eq⟩

/-! ## Completeness via a single activation problem

Start by expanding wherever the gross gain is positive and provisioning
Expand in every block. A lifted trigger can take two kinds of reward.
Selecting a block saves its Expand fee. Selecting a signal earns its Buy
gain. Both choices forgo Expand on the affected signals. Each forgone
gain is charged just once, as is each activated Buy fee. -/

private def edge : S ⊕ B → B ⊕ S → Bool
  | .inl s, .inl b => decide (s ∈ seen b)
  | .inl s, .inr t => decide (s = t)
  | .inr _, .inl _ => false
  | .inr b, .inr s => decide (s ∈ seen b)

private def linked (r : S ⊕ B) := univ.filter fun l => edge seen r l

@[simp] private theorem mem_linked (r : S ⊕ B) (l : B ⊕ S) :
    l ∈ linked seen r ↔ edge seen r l = true := by
  rw [linked, mem_filter, and_iff_right (mem_univ _)]

private def reward : B ⊕ S → ℚ := Sum.elim cE pB

private def charge : S ⊕ B → ℚ := Sum.elim (fun s => max 0 (pE s)) cB

private def offset := (∑ s, max 0 (pE s)) - ∑ b, cE b

private theorem expandSum {α : Type} [Fintype α] [DecidableEq α]
    (U : Finset α) (f : α → ℚ) :
    ∑ i ∈ U, f i = ∑ i, if i ∈ U then f i else 0 := by simp

section Lift
variable [DecidableEq B]

/-- A lifted trigger can be decoded into a disjoint pair. The pair may
save additional Expand fees in blocks that it leaves unused. -/
private theorem decode (hc : ∀ b, 0 ≤ cE b) (U : Finset (B ⊕ S)) :
    ∃ E T, Disjoint E T ∧
      offset pE cE + net (linked seen) (reward pB cE) (charge pE cB) U ≤
        value seen pE pB cE cB E T := by
  let A := active (linked seen) U
  let E := univ.filter (fun s : S => Sum.inl s ∉ A ∧ 0 ≤ pE s)
  let T := univ.filter (fun s : S => Sum.inr s ∈ U)
  have disj : Disjoint E T := by
    refine disjoint_left.mpr fun {s} he ht => (mem_filter.mp he).2.1 ?_
    exact (mem_active _ _ _).mpr ⟨.inr s, (mem_filter.mp ht).2, by simp [edge]⟩
  refine ⟨E, T, disj, ?_⟩
  have hit (b : B) : Sum.inr b ∈ A ↔ b ∈ active seen T := by
    simp [A, edge, T, Sum.exists]
  have saved : (∑ b, if Sum.inl b ∈ U then cE b else 0) +
      (∑ b ∈ active seen E, cE b) ≤ ∑ b, cE b := by
    rw [expandSum (active seen E), ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    by_cases h : Sum.inl b ∈ U
    · have miss : b ∉ active seen E := by
        intro hb
        obtain ⟨s, hs, mem⟩ := (mem_active _ _ _).mp hb
        exact (mem_filter.mp hs).2.1 ((mem_active _ _ _).mpr
          ⟨.inl b, h, by simp [edge, mem]⟩)
      rw [ite_eq_left h, ite_eq_right miss, add_zero]
    · rw [ite_eq_right h, zero_add]
      split
      · exact le_rfl
      · exact hc b
  have recover : (∑ s ∈ E, pE s) +
      (∑ s, if Sum.inl s ∈ A then max 0 (pE s) else 0) = ∑ s, max 0 (pE s) := by
    unfold E
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : Sum.inl s ∈ A
    · simp [h]
    by_cases pos : 0 ≤ pE s
    · simp [h, pos]
    · simp [h, pos, max_eq_left (not_le.mp pos).le]
  have lifted : net (linked seen) (reward pB cE) (charge pE cB) U =
      (∑ b, if Sum.inl b ∈ U then cE b else 0) + (∑ s ∈ T, pB s) -
      ((∑ s, if Sum.inl s ∈ A then max 0 (pE s) else 0) + ∑ b ∈ active seen T, cB b) := by
    rw [net, expandSum U, expandSum A, Fintype.sum_sum_type, Fintype.sum_sum_type,
      expandSum (active seen T)]
    simp only [reward, charge, Sum.elim_inl, Sum.elim_inr, hit]
    rw [show (∑ s ∈ T, pB s) = ∑ s, if Sum.inr s ∈ U then pB s else 0 from sum_filter _ _]
  rw [lifted, value, net, net, offset]
  linarith only [recover, saved]

end Lift

omit [DecidableEq S] in
/-- A lifted allocation may spend more to eliminate an Expand fee than
that fee itself. Scale any such row down to spend exactly the fee. -/
private theorem trim (z : S → ℚ) (c : ℚ) (hz : ∀ s, 0 ≤ z s) (hc : 0 ≤ c) :
    ∃ x : S → ℚ, (∀ s, 0 ≤ x s ∧ x s ≤ z s) ∧ (∑ s, x s) ≤ c ∧
      c - ∑ s, x s = max 0 (c - ∑ s, z s) := by
  rcases le_or_gt (∑ s, z s) c with lo | hi
  · exact ⟨z, fun s => ⟨hz s, le_rfl⟩, lo, (max_eq_right (sub_nonneg.mpr lo)).symm⟩
  · let r := c / ∑ s, z s
    have pos := hc.trans_lt hi
    have le : r ≤ 1 := (div_le_one pos).mpr hi.le
    have eq : ∑ s, r * z s = c := by
      rw [← mul_sum]
      exact div_mul_cancel₀ _ pos.ne'
    refine ⟨fun s => r * z s, fun s => ⟨mul_nonneg (div_nonneg hc pos.le) (hz s),
      mul_le_of_le_one_left (hz s) le⟩, eq.le, ?_⟩
    rw [eq, sub_self, max_eq_left (sub_nonpos.mpr hi.le)]

/-- Project a lifted allocation back to an allocation for each plan. At
a single signal, both plans can draw on the same forgone Expand gain,
since at most one will actually be used. -/
private theorem project (hc : ∀ b, 0 ≤ cE b)
    {y : S ⊕ B → B ⊕ S → ℚ} (ok : Feasible (linked seen) (charge pE cB) y) :
    ∃ xE xB, Feasible seen cE xE ∧ Feasible seen cB xB ∧
      dual pE pB xE xB ≤ offset pE cE + Activation.dual (reward pB cE) y := by
  choose xE hx using fun b : B => trim (fun s => y (.inl s) (.inl b)) (cE b)
    (fun s => ok.1 _ _) (hc b)
  let xB := fun b s => y (.inr b) (.inr s)
  refine ⟨xE, xB, ⟨fun b s => ((hx b).1 s).1, ?_, fun b => (hx b).2.1⟩,
    ⟨fun b s => ok.1 _ _, ?_, ?_⟩, ?_⟩
  · intro b s miss
    exact le_antisymm (((hx b).1 s).2.trans_eq (ok.2.1 _ _ (by simp [edge, miss])))
      ((hx b).1 s).1
  · intro b s miss
    exact ok.2.1 _ _ (by simp [edge, miss])
  · intro b
    have row := ok.2.2 (.inr b)
    rw [Fintype.sum_sum_type] at row
    exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => ok.1 _ _)).trans row
  have byBlock (b : B) :
      max 0 (cE b - ∑ r, y r (.inl b)) = cE b - ∑ s, xE b s := by
    have none : ∑ d : B, y (.inr d) (.inl b) = 0 :=
      sum_eq_zero fun _ _ => ok.2.1 _ _ (by simp [edge])
    rw [Fintype.sum_sum_type, none, add_zero]
    exact (hx b).2.2.symm
  let w := fun s => y (.inl s) (.inr s)
  have bySignal (s : S) : ∑ r, y r (.inr s) = w s + ∑ b, xB b s := by
    rw [Fintype.sum_sum_type, sum_eq_single s]
    · exact fun t _ ne => ok.2.1 _ _ (by simp [edge, ne])
    · simp
  have free (s : S) : w s ≤ max 0 (pE s) - ∑ b, xE b s := by
    have row := ok.2.2 (.inl s)
    rw [Fintype.sum_sum_type] at row
    apply le_sub_iff_add_le'.mpr
    exact (add_le_add (sum_le_sum fun b _ => ((hx b).1 s).2)
      (single_le_sum (fun j _ => ok.1 (.inl s) (.inr j)) (mem_univ s))).trans row
  have per (s : S) : max 0 (max (margin pE xE s) (margin pB xB s)) ≤
      (max 0 (pE s) - ∑ b, xE b s) + max 0 (pB s - ∑ r, y r (.inr s)) := by
    rw [bySignal]
    have nonneg := (ok.1 (.inl s) (.inr s)).trans (free s)
    refine max_le (add_nonneg nonneg (le_max_left _ _)) (max_le ?_ ?_)
    · exact (sub_le_sub_right (le_max_right _ _) _).trans
        (le_add_of_nonneg_right (le_max_left _ _))
    · unfold margin
      linarith only [free s, le_max_right 0 (pB s - (w s + ∑ b, xB b s))]
  refine le_trans (sum_le_sum fun s _ => per s) ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_comm (f := fun s b => xE b s),
    offset, Activation.dual, Fintype.sum_sum_type]
  simp only [reward, Sum.elim_inl, Sum.elim_inr, byBlock, sum_sub_distrib]
  exact le_of_eq (by ring)

/-- Global upper bounds are equivalent to two feasible allocations
whose combined margin is no larger. Gross gains can have either sign. -/
theorem upper_iff (he : ∀ b, 0 ≤ cE b) (hb : ∀ b, 0 ≤ cB b) (z : ℚ) :
    (∀ E T, Disjoint E T → value seen pE pB cE cB E T ≤ z) ↔
      ∃ xE xB, Feasible seen cE xE ∧ Feasible seen cB xB ∧ dual pE pB xE xB ≤ z := by
  classical
  constructor
  · intro upper
    have hc : ∀ r, 0 ≤ charge pE cB r := by
      rintro (s | b)
      · exact le_max_left _ _
      · exact hb b
    have bound (U) :
        net (linked seen) (reward pB cE) (charge pE cB) U ≤ z - offset pE cE := by
      obtain ⟨E, T, disj, le⟩ := decode seen pE pB cE cB he U
      exact le_sub_iff_add_le'.mpr (le.trans (upper E T disj))
    obtain ⟨y, ok, h⟩ := (Activation.upper_iff _ _ _ hc _).mp bound
    obtain ⟨xE, xB, fe, fb, le⟩ := project seen pE pB cE cB he ok
    exact ⟨xE, xB, fe, fb, le.trans (le_sub_iff_add_le'.mp h)⟩
  · rintro ⟨xE, xB, fe, fb, h⟩ E T disj
    exact (weak_duality seen pE pB cE cB fe fb disj).trans h

/-- Every optimal disjoint pair admits a tight certificate, including
when several pairs tie. -/
theorem check_complete (he : ∀ b, 0 ≤ cE b) (hb : ∀ b, 0 ≤ cB b)
    (E T : Finset S) (disj : Disjoint E T)
    (opt : ∀ U V, Disjoint U V →
      value seen pE pB cE cB U V ≤ value seen pE pB cE cB E T) :
    ∃ xE xB, check seen pE pB cE cB E T xE xB = true := by
  obtain ⟨xE, xB, fe, fb, h⟩ := (upper_iff seen pE pB cE cB he hb _).mp opt
  exact ⟨xE, xB, decide_eq_true ⟨disj, fe, fb,
    le_antisymm h (weak_duality seen pE pB cE cB fe fb disj)⟩⟩

end Rati.Bridge.ActivationAlternatives
