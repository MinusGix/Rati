import Rati.Bridge.Continuation

/-!
Two goals have opposite successful branches. The prefix takes four
units, success three, failure two and switching one. Both orders cover
both goals. A single shared order still costs three units on one proof.
-/

namespace ContinuationExamples

open Rati.Bridge.Continuation Rati.Bridge.Stopping Rati.LogicalInduction.SearchDeadline

def trial (g : Bool) : Fork where
  spent := 4
  branch b := if g = b then ⟨true, 3⟩ else ⟨false, 2⟩
  switch _ := 1

theorem finished (g b : Bool) : ((trial g).serial b).accepted := by
  cases g <;> cases b <;> decide +kernel

theorem late :
    Receipt.arrives (trial true).separate 7 ∧
    ¬ Receipt.arrives (receipt ((trial true).serial false)) 7 ∧
    Receipt.arrives (receipt ((trial true).serial false)) 10 := by
  rw [Fork.separate, Receipt.either_iff, arrives_iff, arrives_iff, arrives_iff, arrives_iff]
  decide +kernel

def blind (_ : Bool) := ()

/-- With a single label, three units of slack are necessary and sufficient. -/
theorem pooled (extra : ℕ) :
    (∃ order : Unit → Bool, ∀ g, (trial g).Within (order (blind g)) extra) ↔ 3 ≤ extra := by
  rw [schedule_iff]
  simp [Bool.forall_bool, blind, Fork.delay, trial]

theorem separated (g : Bool) : (trial g).Within g 0 := by
  rw [Fork.within_iff]
  cases g <;> decide +kernel

/-- Both failures on the second goal make an expensive switch pure waste.
The cheapest pooled order delays the first goal even though the opposite
order would preserve all deadlines. -/
def uneven : Bool → Fork
  | true => trial true
  | false => ⟨4, fun _ => ⟨false, 2⟩, fun b => if b then 9 else 0⟩

def cheapest := best (Fork.search ∘ uneven) blind

theorem cheaper_but_late :
    work uneven blind cheapest < work uneven blind (fun _ => true) ∧
    ¬ (uneven true).Within (cheapest ()) 0 ∧
    ∀ g, (uneven g).Within true 0 := by
  simp only [Fork.within_iff, Bool.forall_bool]
  decide +kernel

section Rollback

-- Preserve the four measured scripts literally, including unsuccessful branches.
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- Even with only propositional inputs, simplifying can remove the form
needed by the fallback. Check the residual target before restoring it. -/
theorem needs_original {p q : Prop} (h : q → Nonempty p) (hq : q) : Nonempty p := by
  fail_if_success first | rfl | ((try simp) <;> grind)
  first | rfl | (solve | simp) | grind

theorem after_rewrite {p q : Prop} (h : q → Nonempty p) (hq : q) : Nonempty p := by
  simp
  guard_target = p
  fail_if_success grind
  exact (h hq).elim id

theorem recovered {p q : Prop} (h : q → Nonempty p) (hq : q) : Nonempty p := by
  first | rfl | (solve | (simp <;> grind)) | grind

set_option linter.unreachableTactic false in
theorem original_first {p q : Prop} (h : q → Nonempty p) (hq : q) : Nonempty p := by
  first | rfl | (solve | simp) | grind | (simp <;> grind)

end Rollback

end ContinuationExamples
