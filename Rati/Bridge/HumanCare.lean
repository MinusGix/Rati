/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.ValueExtension
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# What follows from caring about human outcomes?

Use a preorder of agreed improvements, allowing incomparable outcomes.
A worst comparison over bounded monotone valuations is attained by an
upper set. Separately, study when a credible limit on authority is worth
accepting and whether it remains attractive after disclosure.
See `docs/HUMAN_CARE.md` for the interpretation.
-/

namespace Rati.Bridge.HumanCare

open Rati.Learning Rati.Math

section Comparisons

variable {X : Type} [Preorder X] [DecidableEq X]

/-- An event preserved by every agreed improvement. -/
def Upward (S : Finset X) : Prop :=
  ∀ x y, x ∈ S → x ≤ y → y ∈ S

def mark (S : Finset X) (x : X) : ℚ := if x ∈ S then 1 else 0

/-- An unresolved component with a fixed scale and no reversal of an
agreed improvement. Indifference is permitted. -/
def Compatible (f : X → ℚ) : Prop := Monotone f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem mark_compatible {S : Finset X} (h : Upward S) : Compatible (mark S) := by
  constructor
  · intro x y hxy
    by_cases hx : x ∈ S
    · simp [mark, hx, h x y hx hxy]
    · simp only [mark, ite_eq_right hx]
      split <;> norm_num
  · intro x
    unfold mark
    split <;> norm_num

variable [Fintype X] (p q : ProbDist X ℚ)

/-- Peel off the highest remaining level of a monotone function. -/
private theorem layers {d : ℚ} (hd : 0 ≤ d)
    (bound : ∀ S, Upward S → q.expect (mark S) - p.expect (mark S) ≤ d)
    (levels : Finset ℚ) (t : ℚ) (f : X → ℚ) (ht : 0 ≤ t)
    (range : ∀ a ∈ levels, 0 ≤ a ∧ a ≤ t)
    (cover : ∀ x, f x = 0 ∨ f x ∈ levels) (mono : Monotone f) :
    q.expect f - p.expect f ≤ t * d := by
  induction levels using Finset.induction_on_max generalizing t f with
  | empty =>
    have hz : f = fun _ => 0 := funext fun x => by simpa using cover x
    rw [hz, q.expect_const, p.expect_const, sub_self]
    exact mul_nonneg ht hd
  | insert a s hmax ih =>
    obtain ⟨ha, hat⟩ := range a (Finset.mem_insert_self _ _)
    let b := (insert 0 s).max' (Finset.insert_nonempty _ _)
    have hb : 0 ≤ b := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hba : b ≤ a := by
      apply Finset.max'_le
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      · exact (hmax i hi).le
    have small (i : ℚ) (hi : i ∈ s) : 0 ≤ i ∧ i ≤ b :=
      ⟨(range i (Finset.mem_insert_of_mem hi)).1,
        Finset.le_max' _ _ (Finset.mem_insert_of_mem hi)⟩
    let g := fun x => min (f x) b
    let S := Finset.univ.filter fun x => b < f x
    have up : Upward S := by
      intro x y hx hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hx).2).trans_le
        (mono hxy)⟩
    have low (x : X) : g x = 0 ∨ g x ∈ s := by
      by_cases hx : f x ≤ b
      · rw [show g x = f x from min_eq_left hx]
        rcases cover x with h | h
        · exact Or.inl h
        rcases Finset.mem_insert.mp h with h | h
        · rw [le_antisymm hx (hba.trans h.ge)]
          exact Finset.mem_insert.mp (Finset.max'_mem _ _)
        · exact Or.inr h
      · rw [show g x = b from min_eq_right (le_of_not_ge hx)]
        exact Finset.mem_insert.mp (Finset.max'_mem _ _)
    have splitF : f = fun x => g x + (a - b) * mark S x := by
      funext x
      by_cases hx : b < f x
      · have hfx : f x = a := by
          rcases cover x with h | h
          · linarith
          rcases Finset.mem_insert.mp h with h | h
          · exact h
          · exact ((small _ h).2.not_gt hx).elim
        simp [g, mark, S, min_eq_right hx.le, hfx, show b < a by linarith]
      · simp [g, mark, S, hx, min_eq_left (le_of_not_gt hx)]
    have ihg := ih b g hb small low (fun _ _ h => min_le_min (mono h) le_rfl)
    have step := mul_le_mul_of_nonneg_left (bound S up) (sub_nonneg.mpr hba)
    rw [splitF, q.expect_add, p.expect_add, q.expect_const_mul, p.expect_const_mul]
    linarith only [ihg, step, mul_le_mul_of_nonneg_right hat hd]

/-- All compatible valuations obey a bound on the advantage of q over p
exactly when all upward events do. The order can leave outcomes incomparable. -/
theorem upper_bound_iff (d : ℚ) :
    (∀ f, Compatible f → q.expect f - p.expect f ≤ d) ↔
      ∀ S, Upward S → q.expect (mark S) - p.expect (mark S) ≤ d := by
  refine ⟨fun h _ hs => h _ (mark_compatible hs), ?_⟩
  intro h f hf
  have hd : 0 ≤ d := by
    have hempty : Upward (∅ : Finset X) := by simp [Upward]
    simpa [show mark (∅ : Finset X) = fun _ => 0 by ext x; simp [mark]] using h ∅ hempty
  have range : ∀ a ∈ Finset.univ.image f, 0 ≤ a ∧ a ≤ 1 := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hf.2 x
  simpa using layers p q hd h _ 1 f zero_le_one range
    (fun x => Or.inr (Finset.mem_image_of_mem f (Finset.mem_univ x))) hf.1

/-- A binary valuation witnesses the worst possible gap, including ties. -/
theorem worst_event :
    ∃ S, Upward S ∧ ∀ f, Compatible f →
      q.expect f - p.expect f ≤ q.expect (mark S) - p.expect (mark S) := by
  classical
  let events := (Finset.univ : Finset X).powerset.filter Upward
  have mem (S : Finset X) : S ∈ events ↔ Upward S := by simp [events]
  have he : events.Nonempty := ⟨∅, (mem ∅).mpr (by simp [Upward])⟩
  obtain ⟨S, hS, best⟩ := Finset.exists_max_image events
    (fun S => q.expect (mark S) - p.expect (mark S)) he
  exact ⟨S, (mem S).mp hS, (upper_bound_iff p q _).mpr fun T ht => best T ((mem T).mpr ht)⟩

omit [DecidableEq X] [Fintype X] in
/-- If p never makes a person worse off in a shared context, every
agreed monotone valuation weakly favors p at any common prior. -/
theorem pointwise_care {Y : Type} [Fintype Y] (μ : ProbDist Y ℚ)
    (good fallback : Y → X) (h : ∀ y, fallback y ≤ good y)
    {f : X → ℚ} (hf : Monotone f) :
    μ.expect (f ∘ fallback) ≤ μ.expect (f ∘ good) :=
  μ.expect_mono fun y => hf (h y)

/-- A known component h and a bounded unresolved component f are both
evaluated on outcomes. The bonus for retaining the procedure is separate. -/
def cares (h f : X → ℚ) (weight : ℚ) (x : X) : ℚ := h x + weight * f x

/-- Sharp strict threshold for supporting p against q for every compatible
completion. At equality with the worst event an admissible completion ties. -/
theorem support_iff (h : X → ℚ) {weight : ℚ} (hw : 0 ≤ weight) (bonus fee : ℚ) :
    (∀ f, Compatible f →
      q.expect (cares h f weight) < p.expect (cares h f weight) + bonus - fee) ↔
    ∀ S, Upward S → fee + weight * (q.expect (mark S) - p.expect (mark S)) <
      p.expect h - q.expect h + bonus := by
  constructor
  · intro hs S hS
    have hh := hs _ (mark_compatible hS)
    unfold cares at hh
    rw [q.expect_add, p.expect_add, q.expect_const_mul, p.expect_const_mul] at hh
    linarith only [hh]
  · intro events f hf
    obtain ⟨S, hS, worst⟩ := worst_event p q
    unfold cares
    rw [q.expect_add, p.expect_add, q.expect_const_mul, p.expect_const_mul]
    linarith only [events S hS, mul_le_mul_of_nonneg_left (worst f hf) hw]

end Comparisons

section Authority

variable {Y O A : Type} [Fintype Y] [Fintype O] [DecidableEq O]
    (μ : ProbDist Y ℚ) (report : Y → O) (u : Y → A → ℚ) (promise : O → A)

/-- Value of a response to a human report or other observation.
The score can include welfare of more than one person. -/
def value (rule : O → A) : ℚ := μ.expect fun y => u y (rule (report y))

/-- Ex ante gain from changing the response only at report o. This
already includes the probability of the report. -/
def gain (o : O) (a : A) : ℚ :=
  μ.expect fun y => if report y = o then u y a - u y (promise o) else 0

omit [Fintype O] in
theorem gain_self (o : O) : gain μ report u promise o (promise o) = 0 := by
  simp [gain]

/-- An override can be evaluated report by report, provided changing
the response does not itself affect the distribution of reports. -/
theorem value_gap (rule : O → A) :
    value μ report u rule - value μ report u promise =
      ∑ o, gain μ report u promise o (rule o) := by
  unfold value gain
  rw [← μ.expect_sub]
  unfold ProbDist.expect
  rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
  exact Finset.sum_congr rfl fun y _ => by simp

variable [Fintype A] [Nonempty A]

/-- Value of retaining discretion after seeing the very same reports. -/
def discretion : ℚ := finMax (value μ report u)

/-- Cost of respecting the prescribed responses, evaluated before
hearing the report. Discretion includes the option of keeping the promise. -/
def authorityCost : ℚ := discretion μ report u - value μ report u promise

theorem authorityCost_nonneg : 0 ≤ authorityCost μ report u promise :=
  sub_nonneg.mpr (le_finMax (value μ report u) promise)

/-- The cost of authority is exactly the sum of local temptations.
The optimizing rule is allowed to choose independently at each report. -/
theorem authorityCost_eq :
    authorityCost μ report u promise = ∑ o, finMax (gain μ report u promise o) := by
  unfold authorityCost discretion
  apply le_antisymm
  · obtain ⟨rule, hr⟩ := finMax_exists (value μ report u)
    rw [hr, value_gap]
    exact Finset.sum_le_sum fun o _ => le_finMax _ (rule o)
  · choose rule hr using fun o => finMax_exists (gain μ report u promise o)
    have h : (∑ o, finMax (gain μ report u promise o)) =
        value μ report u rule - value μ report u promise := by
      rw [value_gap]
      exact Finset.sum_congr rfl fun o _ => hr o
    rw [h]
    exact sub_le_sub (le_finMax _ _) le_rfl

/-- A welfare maximizer with the same information can honor the promise
at no cost exactly when no report gives a profitable exception. -/
theorem authorityCost_zero_iff :
    authorityCost μ report u promise = 0 ↔
      ∀ o a, gain μ report u promise o a ≤ 0 := by
  have hn (o : O) : 0 ≤ finMax (gain μ report u promise o) :=
    (gain_self μ report u promise o).symm.le.trans (le_finMax _ (promise o))
  rw [authorityCost_eq, Finset.sum_eq_zero_iff_of_nonneg (fun o _ => hn o)]
  constructor
  · intro h o a
    exact (le_finMax _ a).trans (h o (Finset.mem_univ o)).le
  · exact fun h o _ => le_antisymm (finMax_le_iff.mpr (h o)) (hn o)

/-- The fallback can use a different information source. Valuation
and background cases are shared. The unrestricted use of protected
reports is a counterfactual benchmark and may be infeasible. -/
theorem commitment_iff {B : Type} [Fintype B] [DecidableEq B] (fallback : Y → B)
    (fee : ℚ) :
    discretion μ fallback u < value μ report u promise - fee ↔
      authorityCost μ report u promise + fee <
        discretion μ report u - discretion μ fallback u := by
  unfold authorityCost
  constructor <;> intro h <;> linarith only [h]

/-- In the common-interest case the informed rule maximizes welfare in
each context. Honoring it costs nothing relative to the same reports. -/
theorem informed_free (best : ∀ y a, u y a ≤ u y (promise (report y))) :
    authorityCost μ report u promise = 0 := by
  apply le_antisymm _ (authorityCost_nonneg μ report u promise)
  apply sub_nonpos.mpr
  exact finMax_le_iff.mpr fun rule => μ.expect_mono fun y => best y (rule (report y))

omit [Fintype O] [DecidableEq O] in
/-- Strict preference for informed human choice over a substitute exactly
when some substitute record leaves no common optimal response. -/
theorem informed_strict_iff {B : Type} [Fintype B] [DecidableEq B] (fallback : Y → B)
    (best : ∀ y a, u y a ≤ u y (promise (report y))) :
    discretion μ fallback u < value μ report u promise ↔
      ∃ b, ∀ a, ∃ y, fallback y = b ∧ 0 < μ y ∧ u y a < u y (promise (report y)) := by
  let d := fun y a => u y (promise (report y)) - u y a
  have hd : ∀ y a, 0 ≤ d y a := fun y a => sub_nonneg.mpr (best y a)
  have h := ValueExtension.margin_pos_iff μ fallback d hd
  rw [ValueExtension.lt_margin_iff] at h
  simp only [d, ProbDist.expect_sub, sub_pos] at h
  rw [← h]
  constructor
  · exact fun hl rule => lt_of_le_of_lt (le_finMax (value μ fallback u) rule) hl
  · intro hl
    obtain ⟨rule, hr⟩ := finMax_exists (value μ fallback u)
    unfold discretion
    rw [hr]
    exact hl rule

section Breach

variable [DecidableEq A]

def mass (o : O) : ℚ := μ.expect fun y => if report y = o then 1 else 0

/-- Charge for each actual breach of the authorized response. The
reference is fixed independently of the action selected. -/
def guarded (k : ℚ) (y : Y) (a : A) : ℚ :=
  u y a - (if a = promise (report y) then 0 else k)

omit [Fintype O] [Fintype A] [Nonempty A] in
theorem guarded_gain (k : ℚ) (o : O) (a : A) (ha : a ≠ promise o) :
    gain μ report (guarded report u promise k) promise o a =
      gain μ report u promise o a - mass μ report o * k := by
  unfold gain mass
  rw [← μ.expect_mul_const, ← μ.expect_sub]
  apply μ.expect_congr
  intro y
  by_cases hy : report y = o
  · simp [guarded, hy, ha]
    ring
  · simp [hy]

/-- A flat charge must cover the conditional gain at *every* report.
Multiplication by the report probability avoids division at zero. -/
theorem guarded_iff (k : ℚ) :
    authorityCost μ report (guarded report u promise k) promise = 0 ↔
      ∀ o a, a ≠ promise o → gain μ report u promise o a ≤ mass μ report o * k := by
  rw [authorityCost_zero_iff]
  constructor
  · intro h o a ha
    have hh := h o a
    rwa [guarded_gain μ report u promise k o a ha, sub_nonpos] at hh
  · intro h o a
    by_cases ha : a = promise o
    · rw [ha, gain_self]
    · rw [guarded_gain μ report u promise k o a ha, sub_nonpos]
      exact h o a ha

omit [Fintype A] [Nonempty A] in
/-- A margin δ above every local incentive bounds the total probability
of breach by an approximately optimizing rule. -/
theorem breach_bound (rule : O → A) {k δ ε : ℚ}
    (margin : ∀ o a, a ≠ promise o →
      gain μ report u promise o a ≤ mass μ report o * (k - δ))
    (near : value μ report (guarded report u promise k) promise ≤
      value μ report (guarded report u promise k) rule + ε) :
    (∑ o, if rule o = promise o then 0 else mass μ report o) * δ ≤ ε := by
  have h := value_gap μ report (guarded report u promise k) promise rule
  have step : (∑ o, gain μ report (guarded report u promise k) promise o (rule o)) ≤
      ∑ o, -((if rule o = promise o then 0 else mass μ report o) * δ) := by
    apply Finset.sum_le_sum
    intro o _
    by_cases ha : rule o = promise o
    · simp [ha, gain_self]
    · rw [guarded_gain μ report u promise k o _ ha, ite_eq_right ha]
      linarith only [margin o _ ha]
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at step
  linarith only [near, step, h]

end Breach


end Authority

namespace Project

/-- A site is either A or B. Do nothing or pick a site and a scope of
use (false for limited, true for broad). Columns are personal and other
human welfare. The assistant has no separate private payoff. -/
def payoff (site : Bool) : Option (Bool × Bool) → ℚ × ℚ
  | none => (0, 0)
  | some (guess, broad) =>
    if guess = site then (if broad then (-1, 7) else (2, 2)) else (-4, -4)

def total (y : Bool) (a : Option (Bool × Bool)) : ℚ :=
  (payoff y a).1 + (payoff y a).2

def limited (site : Bool) : Option (Bool × Bool) := some (site, false)

/-- A fair hidden site. Without disclosure, abstaining is optimal.
With disclosure, a credible limit is preferable to no project. Once
the site is known, broad use strictly beats the limited use. -/
theorem commitment_gap :
    discretion ProbDist.uniform (fun _ => ()) total = 0 ∧
    value ProbDist.uniform id total limited = 4 ∧
    authorityCost ProbDist.uniform id total limited = 2 ∧
    ∀ y, total y (limited y) < total y (some (y, true)) := by
  have noInfo : discretion ProbDist.uniform (fun _ => ()) total = 0 := by
    apply le_antisymm
    · apply finMax_le_iff.mpr
      intro rule
      unfold value
      simp only [ProbDist.expect, Fintype.sum_bool]
      rcases h : rule () with _ | ⟨(_ | _), (_ | _)⟩ <;>
        norm_num [total, payoff]
    · exact le_trans (by norm_num [value, ProbDist.expect, total, payoff])
        (le_finMax (value ProbDist.uniform (fun _ => ()) total) (fun _ => none))
  have info : discretion ProbDist.uniform id total = 6 := by
    apply le_antisymm
    · apply finMax_le_iff.mpr
      intro rule
      rw [← (ProbDist.uniform (α := Bool)).expect_const 6]
      apply ProbDist.expect_mono
      intro y
      change total y (rule y) ≤ 6
      generalize rule y = a
      cases y <;> rcases a with _ | ⟨(_ | _), (_ | _)⟩ <;> norm_num [total, payoff]
    · exact le_trans (by norm_num [value, total, payoff])
        (le_finMax (value ProbDist.uniform id total) (fun y => some (y, true)))
  have hold : value ProbDist.uniform id total limited = 4 := by
    norm_num [value, total, payoff, limited]
  refine ⟨noInfo, hold, ?_, ?_⟩
  · norm_num [authorityCost, info, hold]
  · intro y
    norm_num [total, payoff, limited]

/-- For a disclosed lottery with probability r of broad use, the
person can strictly prefer participating while the assistant wants
to move as close to the participation boundary as possible. -/
def lottery (r : ℚ) (small large : ℚ) : ℚ := (1 - r) * small + r * large

theorem participation_iff (r : ℚ) :
    0 < lottery r 2 (-1) ↔ r < 2 / 3 := by
  unfold lottery
  constructor <;> intro h <;> linarith

theorem more_broad_use {r s : ℚ} (h : r < s) :
    lottery r 4 6 < lottery s 4 6 ∧ lottery s 2 (-1) < lottery r 2 (-1) := by
  unfold lottery
  constructor <;> linarith

end Project

end Rati.Bridge.HumanCare
