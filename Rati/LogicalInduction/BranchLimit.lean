/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchDemand
import Rati.LogicalInduction.UniversalExtension

/-!
# From finite-horizon tests to one infinite rule

Take upper bounds on the finite-horizon demands at each prefix. Over a
complete field, take their suprema. Over an incomplete field, use a
small geometrically decreasing margin to pay for rounding. No single
world is required to survive the infinite history.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {n : ℕ} {p v B C G : R} {b : Bool} {q : Portfolio Unit R}
  {P : Market Unit R} {S : Set Path} {M : Rule (Unit → R)} {A : Rule (Bool → R)}
  {r δ : R}

/-- An upper bound within `r` of the supremum, expressed in the field. -/
private def Near (f : ℕ → R) (r a : R) : Prop :=
  (∀ i, f i ≤ a) ∧ ∀ ε > 0, ∃ i, a ≤ f i + r + ε

private def Available (r : R) : Prop :=
  ∀ f : ℕ → R, BddAbove (Set.range f) → ∃ a, Near f r a

private theorem available_zero (lub : HasSuprema R) : Available (0 : R) := by
  intro f bound
  obtain ⟨a, ha⟩ := lub (Set.range f) (Set.range_nonempty _) bound
  refine ⟨a, fun i => ha.1 (Set.mem_range_self i), fun ε hε => ?_⟩
  by_contra! bad
  exact (sub_lt_self a hε).not_ge (ha.2 (by
    rintro _ ⟨i, rfl⟩
    linarith [bad i]))

private theorem available_pos [Archimedean R] (pos : 0 < r) : Available r := by
  intro f bound
  obtain ⟨_, ⟨i, rfl⟩, best⟩ := near_max (Set.range_nonempty f) bound pos
  exact ⟨f i + r, fun j => best _ (Set.mem_range_self _), fun _ ε =>
    ⟨i, le_add_of_nonneg_right ε.le⟩⟩

open Classical in
private noncomputable def upper (r : R) (f : ℕ → R) :=
  if h : ∃ a, Near f r a then h.choose else 0

private noncomputable def estimate (S : Set Path) (e : ℕ → R) : Rule (Bool → R) :=
  fun x n b => upper (e n) (fun h => need R S h x n b) + e n

variable {e : ℕ → R}

omit [IsStrictOrderedRing R] in
private theorem estimate_online (S : Set Path) (e : ℕ → R) : Online (estimate S e) := by
  intro x y n same
  unfold estimate
  simp only [need_online R S _ _ _ _ same]

private theorem limits (bound : Affordable S G) (haveBounds : ∀ n, Available (e n))
    (hx : x ∈ S) (n : ℕ) (b : Bool) :
    Near (fun h => need R S h x n b) (e n) (estimate S e x n b - e n) := by
  have cap : BddAbove (Set.range (fun h => need R S h x n b)) := by
    refine ⟨G, ?_⟩
    rintro _ ⟨h, rfl⟩
    have le := bound.at_day hx h n
    unfold total at le
    cases b <;> linarith [need_one R S h x n true, need_one R S h x n false]
  have yes := haveBounds n _ cap
  rw [estimate, add_sub_cancel_right, upper, dite_eq_left yes]
  exact yes.choose_spec

private theorem near_both (bound : Affordable S G) (haveBounds : ∀ n, Available (e n))
    (hx : x ∈ S) (n : ℕ) (pos : 0 < δ) :
    ∃ h, ∀ b, estimate S e x n b ≤ need R S h x n b + 2 * e n + δ := by
  obtain ⟨k, hk⟩ := (limits bound haveBounds hx n true).2 δ pos
  obtain ⟨j, hj⟩ := (limits bound haveBounds hx n false).2 δ pos
  exact ⟨max k j, by
    rintro (_ | _)
    · linarith [need_mono R S x n false (le_max_right k j)]
    · linarith [need_mono R S x n true (le_max_left k j)]⟩

private theorem lift_bound (bound : Affordable S G) (haveBounds : ∀ n, Available (e n))
    (nn : ∀ n, 0 ≤ e n) (decay : ∀ n, 3 * e (n + 1) ≤ e n) :
    Reserves S (estimate S e) (G + 4 * e 0) := by
  refine ⟨estimate_online S e, fun x hx n b => ?_, fun x hx n b => ?_, fun x hx => ?_⟩
  · have h := (need_one R S 0 x n b).trans ((limits bound haveBounds hx n b).1 0)
    exact h.trans (sub_le_self _ (nn n))
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨h, approx⟩ := near_both bound haveBounds hx (n+1) (half_pos hδ)
    have paid := (pull_need hx h n b).trans ((limits bound haveBounds hx n b).1 (h+1))
    have upper := pull_mono approx (x n) b
    refine upper.trans ?_
    simp only [pull, total] at paid ⊢
    split <;> split at paid <;> first | contradiction | linarith [decay n, nn (n+1)]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨h, approx⟩ := near_both bound haveBounds hx 0 (half_pos hδ)
  have le := bound x hx h
  unfold total at *
  linarith [approx true, approx false]

/-- Exact feasibility, including equality at the threshold. -/
theorem finance_iff_affordable (lub : HasSuprema R) :
    Finance S G ↔ Affordable S G := by
  refine ⟨Finance.affordable, fun bound => ?_⟩
  have h := (lift_bound (e := fun _ => 0) bound (fun _ => available_zero lub)
    (fun _ => le_rfl) (fun _ => by simp)).finance
  simpa using h

/-- Any strict budget suffices over an Archimedean field. -/
theorem Affordable.slack [Archimedean R] (bound : Affordable S G) (pos : 0 < δ) :
    Finance S (G + δ) := by
  let e (i : ℕ) := (δ/4) * (1/4 : R)^i
  have hp (i) : 0 < e i := by unfold e; positivity
  have step (n) : 3 * e (n + 1) ≤ e n := by
    rw [show e (n+1) = e n / 4 by unfold e; rw [pow_succ]; ring]
    linarith [hp n]
  have h := (lift_bound bound (fun i => available_pos (hp i)) (fun i => (hp i).le) step).finance
  rwa [show 4 * e 0 = δ by unfold e; ring] at h

theorem strict_iff [Archimedean R] :
    (∃ G < B, Finance S G) ↔ ∃ G < B, Affordable S G := by
  refine ⟨fun ⟨G, lt, h⟩ => ⟨G, lt, h.affordable⟩, ?_⟩
  rintro ⟨G, lt, h⟩
  exact ⟨_, by linarith, h.slack (half_pos (sub_pos.mpr lt))⟩

end Rati.LogicalInduction.Branching.Odds
