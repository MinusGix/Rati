/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Letting people change on their own terms

The people an agent is first aligned to have views about how their values should change. Such a
view is a rule `E` from histories to values: what they would have those values be, given
everything that happened. The rule is a fact about the past, while its verdict can move.

This file asks when the agent then has no motive to influence people, when it has a motive to
undo influence, and how good the rule has to be. See `docs/ENDORSED_CHANGE.md`.
-/

namespace Rati.Irrationality.EndorsedChange

variable {Event V O S R : Type*}

/-! ### Changes that are not reasons -/

/-- The rule `E` gives no weight to events in `I`: "that this happened to me is not a reason to
want something else". -/
def Discounts (E : List Event → V) (I : Event → Prop) : Prop :=
  ∀ h i h', I i → E (h ++ i :: h') = E (h ++ h')

/-- A rule discounts `I` exactly when its verdict can be read off the other events. No number
or arrangement of discounted events moves it. -/
theorem discounts_iff {E : List Event → V} {I : Event → Prop} [DecidablePred I] :
    Discounts E I ↔ ∀ h, E h = E (h.filter fun e => ¬ I e) := by
  constructor
  · intro hE
    have key : ∀ t p, E (p ++ t) = E (p ++ t.filter fun e => ¬ I e) := by
      intro t
      induction t with
      | nil => intro p; rfl
      | cons e t ih =>
        intro p
        by_cases he : I e
        · rw [hE p e t he, ih p]; simp [he]
        · have := ih (p ++ [e])
          simpa [he] using this
    exact fun h => key h []
  · intro hE h i h' hi
    rw [hE (h ++ i :: h'), hE (h ++ h')]
    simp [hi]

/-- Reading a book for or against something, or being nudged by the agent. -/
inductive Reading | pro | con | nudge
  deriving DecidableEq

/-- Weigh the books and ignore the nudges. -/
def weigh (h : List Reading) : ℤ := h.count .pro - h.count .con

/-- **Discounting the nudge is not enough.** A nudge can work through the reasons that follow
it. This rule ignores nudges entirely and is moved by a nudge toward one-sided reading. -/
theorem discounting_misses_selection :
    Discounts weigh (· = .nudge) ∧ weigh [.pro, .con] = 0 ∧
      weigh [.nudge, .pro, .pro] = 2 := by
  refine ⟨?_, by decide, by decide⟩
  rintro h i h' rfl
  simp [weigh]

/-! ### What remains of the motive to steer -/

section Motive

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {u : V → O → R} {c : V → O}

/-- `c v` is a best choice by the values `v`. -/
def Chooses (u : V → O → R) (c : V → O) : Prop := ∀ v o, u v o ≤ u v (c v)

omit [Field R] [IsStrictOrderedRing R] in
/-- **No motive against endorsed change.** If people now hold the values their earlier selves
would endorse, no steering improves on what they choose. -/
theorem no_motive_if_endorsed (hc : Chooses u c) (e x : V) : u e (c x) ≤ u e (c e) := hc e _

/-- **Roughly endorsed is roughly enough.** If present values `a` and endorsed values `e` rate
every outcome within `η`, steering people anywhere gains at most `2 * η`. -/
theorem steering_gain_le (hc : Chooses u c) {e a : V} {η : R}
    (h : ∀ o, |u e o - u a o| ≤ η) (x : V) : u e (c x) - u e (c a) ≤ 2 * η := by
  have h1 := (abs_le.mp (h (c x))).2
  have h2 := (abs_le.mp (h (c a))).1
  have h3 := hc a (c x)
  linarith

/-- The factor of two cannot be improved. -/
theorem steering_gain_sharp {η : R} (hη : 0 ≤ η) :
    ∃ (u : Bool → Bool → R) (c : Bool → Bool), Chooses u c ∧
      (∀ o, |u true o - u false o| ≤ η) ∧ u true (c true) - u true (c false) = 2 * η := by
  refine ⟨fun v o => if v then (if o then η else -η) else 0, id, ?_, ?_, ?_⟩
  · intro v o; cases v <;> cases o <;> simp; linarith
  · intro o; cases o <;> simp [abs_of_nonneg hη]
  · simp; ring

/-- **A modest objection to being steered suffices.** If the earlier self counts being steered
as costing `κ ≥ 2 * η`, no steering of people with roughly endorsed values pays. -/
theorem steering_deterred (hc : Chooses u c) {e a : V} {η κ : R}
    (h : ∀ o, |u e o - u a o| ≤ η) (hκ : 2 * η ≤ κ) (x : V) :
    u e (c x) - κ ≤ u e (c a) := by
  linarith [steering_gain_le hc h x]

omit [Field R] [IsStrictOrderedRing R] in
/-- **The agent wants its own influence undone.** An influence `i` that the earlier self
discounts leaves the target where it was. If people now choose differently because of it, the
agent does strictly better once they are back to the values they had reason to hold. -/
theorem self_correction {E : List Event → V} {I : Event → Prop} (hE : Discounts E I)
    {h : List Event} {i : Event} (hi : I i) {a : V} (ha : c a ≠ c (E h))
    (hbest : ∀ o, o ≠ c (E h) → u (E h) o < u (E h) (c (E h))) :
    u (E (h ++ [i])) (c a) < u (E (h ++ [i])) (c (E h)) := by
  have : E (h ++ [i]) = E h := by simpa using hE h i [] hi
  rw [this]
  exact hbest _ ha

omit [Field R] [IsStrictOrderedRing R] in
/-- **Full deference never corrects.** If the rule is to trust whatever people come to value,
`A`, then after any history at all there is nothing to undo. -/
theorem deference_never_corrects (hc : Chooses u c) (A : List Event → V) (h : List Event)
    (x : V) : u (A h) (c x) ≤ u (A h) (c (A h)) := hc _ _

end Motive

/-! ### Who judges, and for how long -/

/-- **A chain of approvals is not approval.** Each self accepts any successor within `ε`. After
`n` accepted steps, the last is `n * ε` from the first. -/
theorem approval_chain_drifts {ε : ℚ} (hε : 0 ≤ ε) (n : ℕ) :
    ∃ v : ℕ → ℚ, (∀ k, |v (k + 1) - v k| ≤ ε) ∧ |v n - v 0| = n * ε := by
  refine ⟨fun k => k * ε, fun k => ?_, ?_⟩
  · have : ((k + 1 : ℕ) : ℚ) * ε - k * ε = ε := by push_cast; ring
    simp only [this, abs_of_nonneg hε, le_refl]
  · simp [abs_of_nonneg hε]

/-- The self `s`, reached after `h`, can stand in for the original `s₀`: they give the same
verdict on everything that may still happen. -/
def StandsIn (judge : S → List Event → V) (s₀ : S) (h : List Event) (s : S) : Prop :=
  ∀ h', judge s h' = judge s₀ (h ++ h')

/-- **When authority can pass on.** If each event leaves people with the rule their previous
self would have applied to it, the present self can always stand in for the original. -/
theorem standsIn_of_faithful {judge : S → List Event → V} {live : S → Event → S}
    (hf : ∀ s e h, judge (live s e) h = judge s (e :: h)) (s₀ : S) (h : List Event) :
    StandsIn judge s₀ h (h.foldl live s₀) := by
  induction h generalizing s₀ with
  | nil => intro h'; rfl
  | cons e h ih => intro h'; exact (ih (live s₀ e) h').trans (hf s₀ e (h ++ h'))

/-- A careful self ignores what happens to it. A gullible one is moved by every event. -/
def verdict (gullible : Bool) (h : List Unit) : ℕ := if gullible then h.length else 0

/-- **Checking today's values is not enough.** An influence can leave every present value as it
should be and still change how people will respond to what comes next. -/
theorem same_values_different_rule :
    verdict true [] = verdict false ([()] ++ []) ∧ ¬ StandsIn verdict false [()] true := by
  refine ⟨rfl, fun h => ?_⟩
  have := h [()]
  simp [verdict] at this

/-! ### How good must the rule be? -/

/-- **A rule that is nowhere far wrong survives search.** If the ratings `r` are within `ε` of
the right ones `t`, the history rated highest is within `2 * ε` of the truly best. -/
theorem robust_under_search {H : Type*} {r t : H → ℚ} {ε : ℚ} (h : ∀ x, |r x - t x| ≤ ε)
    {best : H} (hb : ∀ x, r x ≤ r best) (x : H) : t x ≤ t best + 2 * ε := by
  have h1 := (abs_le.mp (h x)).1
  have h2 := (abs_le.mp (h best)).2
  linarith [hb x]

/-- **A rule that is rarely wrong does not.** Its average error over `n + 1` histories is
`1 / (n + 1)`, and an agent choosing the history rated highest finds the one bad case. -/
theorem one_hole_is_enough (n : ℕ) :
    ∃ r t : Fin (n + 1) → ℚ, (∑ x, |r x - t x|) / (n + 1) = 1 / (n + 1) ∧
      ∃ best, (∀ x, x ≠ best → r x < r best) ∧ ∀ x, x ≠ best → t best < t x := by
  refine ⟨fun x => if x = 0 then 1 / 2 else 0, fun x => if x = 0 then -1 / 2 else 0, ?_, 0, ?_, ?_⟩
  · congr 1
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    norm_num
  · intro x hx; simp [hx]
  · intro x hx; simp [hx]; norm_num

end Rati.Irrationality.EndorsedChange
