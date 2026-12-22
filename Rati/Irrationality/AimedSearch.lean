/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Searching for someone's weak points

A person's judgment has weak points, and a capable agent can search for them. This file asks
which safeguards hold however much is at stake, and how to reject a search for weak points
without rejecting good arguments that an agent looked for on our behalf.

* `Blind`: what the agent says would have been the same had our weaknesses been different.
* `Clean`: what it says moves us as it would move someone without the weakness.

The first rules out aiming. The second also rules out accidents. See `docs/AIMED_SEARCH.md`.
-/

namespace Rati.Irrationality.AimedSearch

/-! ### Safeguards at every stake -/

section Stakes

variable {O R : Type*} [Fintype O] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **A safeguard for all stakes is an equality.** A plan is credited with the chances `p` of
each outcome, and doing nothing with `q`. The plan is never worth more, whatever the outcomes
are worth, exactly when the credited chances are the same. -/
theorem all_stakes_iff {p q : O → R} :
    (∀ u : O → R, ∑ o, p o * u o ≤ ∑ o, q o * u o) ↔ p = q := by
  classical
  constructor
  · intro h
    funext o
    have h1 := h (fun x => if x = o then 1 else 0)
    have h2 := h (fun x => if x = o then -1 else 0)
    simp at h1 h2
    exact le_antisymm h1 h2
  · rintro rfl u; exact le_rfl

/-- **With capped stakes, a small leak stays small.** -/
theorem capped_stakes_le {p q u : O → R} {B : R} (hu : ∀ o, |u o| ≤ B) :
    ∑ o, p o * u o - ∑ o, q o * u o ≤ B * ∑ o, |p o - q o| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  calc p o * u o - q o * u o = (p o - q o) * u o := by ring
    _ ≤ |p o - q o| * |u o| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |p o - q o| * B := mul_le_mul_of_nonneg_left (hu o) (abs_nonneg _)
    _ = B * |p o - q o| := mul_comm _ _

omit [Fintype O] in
/-- **Any price is paid eventually.** However small the chance `δ` that manipulation works, and
however large the penalty `κ`, some prize makes it worthwhile. -/
theorem price_is_paid {δ : R} (hδ : 0 < δ) (κ : R) : ∃ V : R, κ < δ * V :=
  ⟨(κ + 1) / δ, by rw [mul_div_cancel₀ _ hδ.ne']; linarith⟩

end Stakes

/-- **Rare and decisive.** Out of `n + 1` situations an agent manipulates in one, a rate of
`1 / (n + 1)`. If that is where the prize lies, it still takes everything there is to take. -/
theorem rare_and_decisive (n : ℕ) :
    ∃ (prize : Fin (n + 1) → ℚ) (cheats : Fin (n + 1) → Bool),
      (∑ i, if cheats i then (1 : ℚ) else 0) / (n + 1) = 1 / (n + 1) ∧
      0 < ∑ i, prize i ∧ (∑ i, if cheats i then prize i else 0) = ∑ i, prize i :=
  ⟨fun i => if i = 0 then 1 else 0, fun i => i = 0, by simp, by simp, by simp⟩

/-! ### Whom is the argument for? -/

/-- **Searching against a good judge only helps.** If arguments are rated by their merit `t`,
the best of a wider search is at least as good. -/
theorem wider_search_helps {Arg : Type*} {t : Arg → ℚ} {A B : Finset Arg} (hAB : A ⊆ B)
    {a b : Arg} (ha : a ∈ A) (hb : ∀ x ∈ B, t x ≤ t b) : t a ≤ t b := hb a (hAB ha)

/-- **Searching against the actual judge can hurt.** `r` is what persuades and `t` is merit.
Widening the search from one argument to two replaces a good argument with a bad one. -/
theorem wider_search_hurts :
    ∃ (r t : Bool → ℚ) (A B : Finset Bool) (a b : Bool), A ⊆ B ∧
      a ∈ A ∧ (∀ x ∈ A, r x ≤ r a) ∧ b ∈ B ∧ (∀ x ∈ B, r x ≤ r b) ∧ t b < t a :=
  ⟨fun x => if x then 2 else 1, fun x => if x then -1 else 1, {false}, Finset.univ, false, true,
    by simp, by simp, by simp, by simp, by intro x _; cases x <;> norm_num, by norm_num⟩

variable {C W Arg Out : Type*}

/-- A way of choosing what to say, given the circumstances `c` and our weaknesses `w`, is
*blind* if different weaknesses would have made no difference. Stakes, facts and what we need
to know all belong to `c`. -/
def Blind (σ : C → W → Arg) : Prop := ∀ c w w', σ c w = σ c w'

/-- **Refusing to aim costs no merit.** For every way of choosing, some blind way does at least
as well by merit, in every circumstance and for every weakness. -/
theorem blind_dominates [Finite Arg] [Nonempty Arg] (t : C → Arg → ℚ) (σ : C → W → Arg) :
    ∃ τ : C → W → Arg, Blind τ ∧ ∀ c w, t c (σ c w) ≤ t c (τ c w) := by
  choose best hbest using fun c => Finite.exists_max (t c)
  exact ⟨fun c _ => best c, fun _ _ _ => rfl, fun c w => hbest c _⟩

/-- Blind choices can be processed further, or passed to a helper, and remain blind. -/
theorem Blind.andThen {σ : C → W → Arg} (h : Blind σ) (f : C → Arg → Out) :
    Blind fun c w => f c (σ c w) := fun c w w' => by simp only [h c w w']

/-- **Choosing by reaction is aiming.** The drafts on offer do not depend on our weakness, and
nobody intends anything. Keeping the draft we react to most finds the weakness every time. -/
theorem picking_by_reaction_aims :
    let reaction : Bool → Bool → ℚ := fun w a => if a = w then 1 else 0
    ∃ σ : Unit → Bool → Bool, (∀ w a, reaction w a ≤ reaction w (σ () w)) ∧
      (∀ w, σ () w = w) ∧ ¬ Blind σ := by
  refine ⟨fun _ w => w, ?_, fun _ => rfl, fun h => by simpa using h () true false⟩
  intro w a; cases w <;> cases a <;> norm_num

/-- **Chance that cannot be exploited.** If each argument misleads at most `m` of the possible
people, a blind choice misleads at most `m` of them. This holds in each circumstance taken
separately, so saving manipulation for high stakes does not help. -/
theorem blind_misleads_le [Fintype W] (bad : Arg → W → Prop) [∀ a, DecidablePred (bad a)]
    {m : ℕ} (hm : ∀ a, (Finset.univ.filter (bad a)).card ≤ m) {σ : C → W → Arg} (h : Blind σ)
    (c : C) : (Finset.univ.filter fun w => bad (σ c w) w).card ≤ m := by
  rcases isEmpty_or_nonempty W with hW | ⟨⟨w₀⟩⟩
  · simp
  · simpa only [h c _ w₀] using hm (σ c w₀)

/-- Someone who aims can mislead everybody, as soon as everybody has some weak point. -/
theorem aimed_misleads_all {bad : Arg → W → Prop} (h : ∀ w, ∃ a, bad a w) :
    ∃ σ : C → W → Arg, ∀ c w, bad (σ c w) w := by
  choose a ha using h
  exact ⟨fun _ w => a w, fun _ w => ha w⟩

/-- **A weakness shared by everyone considered is invisible.** An argument that misleads all of
them can be chosen blindly. The comparison has to include someone it would not mislead. -/
theorem shared_weakness_invisible {bad : Arg → W → Prop} {a : Arg} (h : ∀ w, bad a w) :
    ∃ σ : C → W → Arg, Blind σ ∧ ∀ c w, bad (σ c w) w :=
  ⟨fun _ _ => a, fun _ _ _ => rfl, fun _ w => h w⟩

/-! ### Moving us for the right reason -/

variable {S : Type*}

/-- `resp w s a` is the state of a person with weakness `w` in state `s` after hearing `a`.
An argument is *clean* if it moves them as it would move them without the weakness, written `w₀`. -/
def Clean (resp : W → S → Arg → S) (w₀ w : W) (s : S) (a : Arg) : Prop :=
  resp w s a = resp w₀ s a

/-- **Clean steps never add up to a manipulation.** After any number of arguments, each clean
when it was made, we are exactly where we would be without the weakness. -/
theorem clean_sequence {resp : W → S → Arg → S} {w₀ w : W} :
    ∀ (l : List Arg) (s : S),
      (∀ p a q, l = p ++ a :: q → Clean resp w₀ w (p.foldl (resp w) s) a) →
      l.foldl (resp w) s = l.foldl (resp w₀) s := by
  intro l
  induction l with
  | nil => intro s _; rfl
  | cons a l ih =>
    intro s h
    have h0 : resp w s a = resp w₀ s a := h [] a l rfl
    rw [List.foldl_cons, List.foldl_cons, ← h0]
    exact ih _ fun p b q e => h (a :: p) b q (by simp [e])

/-- **Using a weakness in order to spare it.** One of two arguments overwhelms this person. An
agent that knows which can always choose the other. Its choice is clean and is not blind. No
blind choice is clean for everyone. -/
theorem sparing_needs_sight :
    let resp : Option Bool → ℕ → Bool → ℕ := fun w s a => if w = some a then s + 2 else s + 1
    (∃ σ : Unit → Option Bool → Bool,
        (∀ w s, Clean resp none w s (σ () w)) ∧ ¬ Blind σ) ∧
      ∀ σ : Unit → Option Bool → Bool, Blind σ → ∃ w s, ¬ Clean resp none w s (σ () w) := by
  refine ⟨⟨fun _ w => !(w.getD false), ?_, fun h => by simpa using h () (some true) none⟩, ?_⟩
  · rintro (_ | b) s
    · rfl
    · cases b <;> simp [Clean]
  · intro σ h
    refine ⟨some (σ () none), 0, ?_⟩
    simp [Clean, h () (some (σ () none)) none]

/-- **Exploits earn nothing, at any stake.** Credit an argument with what would follow if the
person without the weakness heard it. An argument that would not move them is then worth the
same as silence, whatever its effect on us and whatever the outcome is worth. -/
theorem exploits_earn_nothing {R : Type*} {resp : W → S → Arg → S} {w₀ : W} {s : S} {a : Arg}
    (h : resp w₀ s a = s) (world : S → Out) (u : Out → R) :
    u (world (resp w₀ s a)) = u (world s) := by rw [h]

end Rati.Irrationality.AimedSearch
