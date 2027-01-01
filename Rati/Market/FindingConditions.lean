/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Forgetting

/-!
# Which Condition Is Missing?

Several ideas are right in turns, so some condition says when to believe which, and one does not see
it. But one knows other things before each round: where one is, what time it is, what came before.
Is the missing condition among them? One can look back for it, and looking back is how one fools
oneself. This file says what such a search can know. `Condition.lean` does the same for a program.

* **`guided_best`**: let what one sees before a round say how likely it is that the same idea stays
  right, and where one goes otherwise. Then the best prediction carries over *one* belief through
  all rounds and uses the answer to loosen it. It does not keep one memory for each answer.
* **`guided_tracks`**: so it explains the past as well as any order of the ideas, up to the chance
  that it gave to this order. Without answers it is the learner that forgets
  (`forgetful_eq_guided`).
* **`few_changes_say_little`**: if the condition changed `m` times in `T` rounds, then knowing it is
  worth at most `log n + m (1 + log (n T / m))`. Evidence comes from changes and not from rounds.
* **`luck_in_any_world`**: one may try many explanations and keep the best, at the price of its
  description length, even if the things that one looks at react to what happens.
* **`fixed_shares_le`**: nobody has to guess the shares if one should always believe the same after
  the same answers. One number bounds all fixed shares at once, and it is sharp.
* **`placebo_le`**: move a column to other times and score it again. If its times do not matter, the
  true times are the best of `n` with a chance of at most `1 / n`.

The first point is Bayes' rule for a hidden Markov chain whose chances depend on what one sees. The
bound in `fixed_shares_le` is the usual duality for the likelihood of a mixture (Lindsay). The last
point is the permutation test.

## What is not covered

It is not said how to choose what to look at. A condition that nobody asked for stays hidden, and so
does one that no answer predicts. `few_changes_say_little` is about the best that an order of ideas
can gain, and a search needs more, because it has to pay for its choice. In `placebo_le` the moved
courses have to be as likely as the true one. A trend breaks this, since it does not come back.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. A condition that one sees, and one that one does not -/

section Guided

variable {O Θ : Type*} [Fintype O] [Fintype Θ]

/-- What one knows before a round says how likely it is that the same idea stays right (`stay`), and
how likely it is that one starts afresh with idea `θ` (`go θ`). -/
structure Guides (stay : (t : ℕ) → (Fin t → O) → ℝ) (go : Shares O Θ) : Prop where
  stay_nonneg : ∀ t h, 0 ≤ stay t h
  go_nonneg : ∀ t h θ, 0 ≤ go t h θ
  sum_one : ∀ t h, stay t h + ∑ θ, go t h θ = 1
  possible : ∀ t h θ, 0 < stay t h ∨ 0 < go t h θ

/-- What one believes after each round, by Bayes' rule, about which idea was right in it. -/
noncomputable def believed (stay : (t : ℕ) → (Fin t → O) → ℝ) (go : Shares O Θ) (share : Θ → ℝ)
    (r : Θ → Chances O) : (t : ℕ) → (Fin t → O) → Θ → ℝ
  | 0, _ => share
  | t + 1, h =>
    let g := Fin.init h
    let w : Θ → ℝ := fun θ => stay t g * believed stay go share r t g θ + go t g θ
    fun θ => w θ * r θ t g (h (Fin.last t)) / ∑ j, w j * r j t g (h (Fin.last t))

/-- What one believes before each round about which idea is right in it. -/
noncomputable def guided (stay : (t : ℕ) → (Fin t → O) → ℝ) (go : Shares O Θ) (share : Θ → ℝ)
    (r : Θ → Chances O) : Shares O Θ :=
  fun t h θ => stay t h * believed stay go share r t h θ + go t h θ

open Classical in
/-- Which idea was right last, or the first shares if there was no round yet. -/
noncomputable def latest (share : Θ → ℝ) : (T : ℕ) → (Fin T → Θ) → Θ → ℝ
  | 0, _, θ => share θ
  | T + 1, k, θ => if k (Fin.last T) = θ then 1 else 0

/-- The chance that the ideas are right in the order `k`. It may depend on the outcomes. -/
noncomputable def ordering (stay : (t : ℕ) → (Fin t → O) → ℝ) (go : Shares O Θ) (share : Θ → ℝ) :
    (T : ℕ) → (Fin T → Θ) → (Fin T → O) → ℝ
  | 0, _, _ => 1
  | T + 1, k, h => ordering stay go share T (Fin.init k) (Fin.init h) *
      (stay T (Fin.init h) * latest share T (Fin.init k) (k (Fin.last T)) +
        go T (Fin.init h) (k (Fin.last T)))

/-- The chance of the outcomes if the ideas are right in the order `k`. -/
def inOrder (r : Θ → Chances O) : (T : ℕ) → (Fin T → Θ) → (Fin T → O) → ℝ
  | 0, _, _ => 1
  | T + 1, k, h => inOrder r T (Fin.init k) (Fin.init h) *
      r (k (Fin.last T)) T (Fin.init h) (h (Fin.last T))

variable {stay : (t : ℕ) → (Fin t → O) → ℝ} {go : Shares O Θ} {share : Θ → ℝ} {r : Θ → Chances O}

omit [Fintype O] in
theorem believed_snoc (t : ℕ) (h : Fin t → O) (o : O) : believed stay go share r (t + 1)
    (Fin.snoc h o) = updated r (guided stay go share r) t h o := by
  funext θ
  rw [believed]
  simp only [Fin.init_snoc, Fin.snoc_last]
  rfl

theorem believed_proper (hr : ∀ θ, Proper (r θ)) (hg : Guides stay go) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) : ProperShares (believed stay go share r) ∧
      ProperShares (guided stay go share r) := by
  have step : ∀ t h, (∀ θ, 0 < believed stay go share r t h θ) →
      ∑ θ, believed stay go share r t h θ = 1 →
        (∀ θ, 0 < guided stay go share r t h θ) ∧ ∑ θ, guided stay go share r t h θ = 1 := by
    intro t h h1 h2
    refine ⟨fun θ => ?_, ?_⟩
    · have h3 := mul_nonneg (hg.stay_nonneg t h) (h1 θ).le
      rcases hg.possible t h θ with h4 | h4
      · exact add_pos_of_pos_of_nonneg (mul_pos h4 (h1 θ)) (hg.go_nonneg t h θ)
      · exact add_pos_of_nonneg_of_pos h3 h4
    · simp only [guided]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, mul_one, hg.sum_one]
  have key : ∀ t h, (∀ θ, 0 < believed stay go share r t h θ) ∧
      ∑ θ, believed stay go share r t h θ = 1 := by
    intro t
    induction t with
    | zero => exact fun h => ⟨hs, hs1⟩
    | succ t ih =>
      intro h
      obtain ⟨h, o, rfl⟩ : ∃ (g : Fin t → O) (o : O), h = Fin.snoc g o :=
        ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
      obtain ⟨h1, h2⟩ := step t h (ih h).1 (ih h).2
      have : Nonempty Θ := by
        by_contra h0
        rw [not_nonempty_iff] at h0
        simp at hs1
      have h3 : 0 < weighed r (guided stay go share r) t h o :=
        Finset.sum_pos (fun θ _ => mul_pos (h1 θ) ((hr θ).pos t h o)) Finset.univ_nonempty
      rw [believed_snoc]
      refine ⟨fun θ => div_pos (mul_pos (h1 θ) ((hr θ).pos t h o)) h3, ?_⟩
      simp only [updated]
      rw [← Finset.sum_div]
      exact div_self h3.ne'
  exact ⟨⟨fun t h => (key t h).1, fun t h => (key t h).2⟩,
    ⟨fun t h => (step t h (key t h).1 (key t h).2).1,
      fun t h => (step t h (key t h).1 (key t h).2).2⟩⟩

private theorem sum_latest (hs1 : ∑ θ, share θ = 1) (T : ℕ) (k : Fin T → Θ) :
    ∑ θ, latest share T k θ = 1 := by
  cases T with
  | zero => exact hs1
  | succ T =>
    simp only [latest]
    rw [Finset.sum_eq_single (k (Fin.last T)) (fun j _ hj => ite_eq_right hj.symm)
      (by simp), ite_eq_left rfl]

/-- **The Best Predictions**: let one of the ideas be right in each round, but nobody sees which.
One only knows something that says how likely it is to change, and where it then goes. Then the
chances of everything that happens are exactly those of a learner that carries over its belief from
round to round, and lets what it knows decide how much of it to hand out again and to whom. -/
theorem guided_best (hr : ∀ θ, Proper (r θ)) (hg : Guides stay go) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (T : ℕ) (h : Fin T → O) :
    ∑ k, ordering stay go share T k h * inOrder r T k h =
      probability (weighed r (guided stay go share r)) T h := by
  classical
  have hw := (believed_proper hr hg hs hs1).2
  have key : ∀ θ, ∑ k, ordering stay go share T k h * inOrder r T k h * latest share T k θ =
      probability (weighed r (guided stay go share r)) T h * believed stay go share r T h θ := by
    induction T with
    | zero => intro θ; simp [ordering, inOrder, latest, probability, believed]
    | succ T ih =>
      intro θ
      obtain ⟨h, o, rfl⟩ : ∃ (g : Fin T → O) (o : O), h = Fin.snoc g o :=
        ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
      have h1 : ∑ k, ordering stay go share T k h * inOrder r T k h =
          probability (weighed r (guided stay go share r)) T h := by
        have h2 := Finset.sum_congr rfl fun θ (_ : θ ∈ Finset.univ) => ih h θ
        rw [Finset.sum_comm, ← Finset.mul_sum, (believed_proper hr hg hs hs1).1.sum_one,
          mul_one] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, sum_latest hs1, mul_one]
      rw [sum_snoc]
      have h2 : ∀ (k : Fin T → Θ) (j : Θ),
          ordering stay go share (T + 1) (Fin.snoc k j) (Fin.snoc h o) *
          inOrder r (T + 1) (Fin.snoc k j) (Fin.snoc h o) * latest share (T + 1) (Fin.snoc k j) θ =
          if j = θ then r θ T h o * (stay T h *
            (ordering stay go share T k h * inOrder r T k h * latest share T k θ) +
              go T h θ * (ordering stay go share T k h * inOrder r T k h)) else 0 := by
        intro k j
        rw [ordering, inOrder, latest]
        simp only [Fin.init_snoc, Fin.snoc_last]
        split_ifs with hj
        · subst hj; ring
        · simp
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih h θ, h1,
        probability_snoc, believed_snoc, updated]
      have h3 := (weighed_pos hr hw T h o).ne'
      rw [mul_assoc, mul_div_cancel₀ _ h3, guided]
      ring
  have h2 := Finset.sum_congr rfl fun θ (_ : θ ∈ Finset.univ) => key θ
  rw [Finset.sum_comm, ← Finset.mul_sum, (believed_proper hr hg hs hs1).1.sum_one, mul_one] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, sum_latest hs1, mul_one]

omit [Fintype O] in
/-- A learner that forgets knows nothing about when things change. -/
theorem forgetful_eq_guided (s : ℝ) : forgetful s share r =
    guided (fun _ _ => 1 - s) (fun _ _ θ => s * share θ) share r := by
  funext t h
  induction t with
  | zero => funext θ; simp only [forgetful, guided, believed]; ring
  | succ t ih =>
    obtain ⟨h, o, rfl⟩ : ∃ (g : Fin t → O) (o : O), h = Fin.snoc g o :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    funext θ
    rw [forgetful_snoc, guided, believed_snoc]
    simp only [updated, weighed, ih h]

/-- **Every Order Is Found**: whatever order the ideas are right in, this learner explains the past
as well, up to the chance that it gave to this order beforehand. -/
theorem guided_tracks (hr : ∀ θ, Proper (r θ)) (hg : Guides stay go) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (T : ℕ) (k : Fin T → Θ) (h : Fin T → O) :
    ordering stay go share T k h * inOrder r T k h ≤
      probability (weighed r (guided stay go share r)) T h := by
  classical
  have h1 : ∀ T (k : Fin T → Θ) (h : Fin T → O),
      0 ≤ ordering stay go share T k h * inOrder r T k h := by
    intro T
    induction T with
    | zero => intro k h; simp [ordering, inOrder]
    | succ T ih =>
      intro k h
      have h2 : 0 ≤ latest share T (Fin.init k) (k (Fin.last T)) := by
        cases T with
        | zero => exact (hs _).le
        | succ T => rw [latest]; split_ifs <;> norm_num
      have h3 := add_nonneg (mul_nonneg (hg.stay_nonneg T (Fin.init h)) h2)
        (hg.go_nonneg T (Fin.init h) (k (Fin.last T)))
      have h4 := mul_nonneg (mul_nonneg (ih (Fin.init k) (Fin.init h)) h3)
        ((hr (k (Fin.last T))).pos T (Fin.init h) (h (Fin.last T))).le
      rw [ordering, inOrder]
      linarith
  rw [← guided_best hr hg hs hs1 T h]
  exact Finset.single_le_sum (f := fun k => ordering stay go share T k h * inOrder r T k h)
    (fun k _ => h1 T k h) (Finset.mem_univ k)

end Guided

/-! ## §2. Evidence comes from changes, not from rounds -/

section Changes

variable {O Θ : Type*} [Fintype O] [Fintype Θ] [Nonempty Θ] {r : Θ → Chances O}

open Classical in
/-- **Few Changes Say Little**: let some rule say which idea to believe in each round, and let this
change `m` times within `T` rounds. Then the rule explains the past better than somebody who knows
nothing about when things change by at most `log n + m (1 + log (n T / m))`. So however long one
watches, a condition that has changed a few times cannot be told from all others that could have
changed at these times. -/
theorem few_changes_say_little (hr : ∀ θ, Proper (r θ)) (k : ℕ → Θ) {T m : ℕ}
    (hm : ((Finset.range T).filter fun t => k (t + 1) ≠ k t).card = m) (h0 : 0 < m)
    (h : Fin T → O) :
    Real.log (probability (fun t => r (k t) t) T h /
      probability (weighed r (forgetful (m / T) (fun _ => 1 / (Fintype.card Θ : ℝ)) r)) T h) ≤
        Real.log (Fintype.card Θ) + m * (1 + Real.log (Fintype.card Θ * T / m)) := by
  set n : ℝ := (Fintype.card Θ : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hmT : m ≤ T := by
    rw [← hm]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range T).le
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr h0
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (h0.trans_le hmT)
  have hs0 : (0 : ℝ) < m / T := div_pos hm' hT
  have hs1 : (m : ℝ) / T ≤ 1 := (div_le_one hT).mpr (Nat.cast_le.mpr hmT)
  have h1 := forgetful_tracks_changes hr hs0.le hs1 k T h rfl hm
  rw [← hn] at h1
  have hc : ∀ _ : Θ, 0 < 1 / n := fun _ => one_div_pos.mpr hn0
  have hf := probability_pos (weighed_proper hr (forgetful_proper hr hc
    (by simp [hn]) hs0.le hs1)) T h
  have hquiet : Real.exp (-m) ≤ (1 - (m : ℝ) / T) ^ (T - m) := by
    rcases hmT.eq_or_lt with h2 | h2
    · rw [h2, Nat.sub_self, pow_zero]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg T))
    · have h3 : (0 : ℝ) < T - m := sub_pos.mpr (Nat.cast_lt.mpr h2)
      have h4 : 1 - (m : ℝ) / T = (T - m) / T := by field_simp
      have h5 : (0 : ℝ) < (T - m) / T := div_pos h3 hT
      rw [h4, ← Real.log_le_log_iff (Real.exp_pos _) (pow_pos h5 _), Real.log_exp, Real.log_pow,
        Nat.cast_sub hmT]
      have h6 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h5) h3.le
      refine le_trans (le_of_eq ?_) h6
      field_simp
      ring
  have hstep : (0 : ℝ) < m / T * (1 / n) := mul_pos hs0 (one_div_pos.mpr hn0)
  have h2 : 1 / n * (Real.exp (-m) * (m / T * (1 / n)) ^ m) *
      probability (fun t => r (k t) t) T h ≤
        probability (weighed r (forgetful (m / T) (fun _ => 1 / n) r)) T h := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) h1
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hquiet (pow_pos hstep m).le)
        (one_div_pos.mpr hn0).le
    · exact (probability_pos (r := fun t => r (k t) t)
        ⟨fun t => (hr (k t)).pos t, fun t => (hr (k t)).sum_one t⟩ T h).le
  have h3 : 0 < 1 / n * (Real.exp (-m) * (m / T * (1 / n)) ^ m) :=
    mul_pos (one_div_pos.mpr hn0) (mul_pos (Real.exp_pos _) (pow_pos hstep m))
  have h4 : 0 < probability (fun t => r (k t) t) T h := probability_pos
    (r := fun t => r (k t) t) ⟨fun t => (hr (k t)).pos t, fun t => (hr (k t)).sum_one t⟩ T h
  have h5 : probability (fun t => r (k t) t) T h /
      probability (weighed r (forgetful (m / T) (fun _ => 1 / n) r)) T h ≤
        1 / (1 / n * (Real.exp (-m) * (m / T * (1 / n)) ^ m)) := by
    rw [div_le_div_iff₀ hf h3]
    linarith
  refine (Real.log_le_log (div_pos h4 hf) h5).trans (le_of_eq ?_)
  have h6 : (m : ℝ) / T * (1 / n) = (n * T / m)⁻¹ := by field_simp
  rw [h6, one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow, Real.log_inv,
    one_div, Real.log_inv]
  ring

end Changes

/-! ## §3. A search in hindsight, in a world that answers -/

section World

variable {O Y Θ : Type*} [Fintype O] [Fintype Y] [DecidableEq Y] [Fintype Θ]

open Classical in
/-- **Luck Has No Author, in Any World**: the ideas say something only about a part `see o` of what
happens. Everything else may depend on it and on the past in any way, and the explanations `e` may
use all of it once it has happened. If `r` is right about the part that it speaks of, then hardly
ever does a listed explanation beat it by much more than its description length. -/
theorem luck_in_any_world {P : Chances O} (hP : Proper P) (see : O → Y)
    {r : (t : ℕ) → (Fin t → O) → Y → ℝ}
    (hr : ∀ t h y, 0 < r t h y) (hright : ∀ t h y, ∑ o with see o = y, P t h o = r t h y)
    {e : Θ → (t : ℕ) → (Fin t → O) → Y → ℝ} (he : ∀ θ t h y, 0 < e θ t h y)
    (he1 : ∀ θ t h, ∑ y, e θ t h y = 1) {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T) (θ : Θ),
      Real.log (1 / share θ) + Real.log (1 / δ) ≤
        Real.log (probability (fun t h o => e θ t h (see o)) t (upTo ht h) /
          probability (fun t h o => r t h (see o)) t (upTo ht h))),
      probability P T h ≤ δ := by
  -- The explanation `e θ`, completed by the true chances of everything that it does not speak of.
  let full : Θ → Chances O := fun θ t h o => e θ t h (see o) * (P t h o / r t h (see o))
  have hfull : ∀ θ, Proper (full θ) := fun θ => by
    refine ⟨fun t h o => mul_pos (he θ t h _) (div_pos (hP.pos t h o) (hr t h _)), fun t h => ?_⟩
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := see)]
    refine (Finset.sum_congr rfl fun y _ => ?_).trans (he1 θ t h)
    have h1 : ∑ o with see o = y, full θ t h o =
        e θ t h y * ((∑ o with see o = y, P t h o) / r t h y) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o ho => ?_
      rw [← (Finset.mem_filter.mp ho).2]
    rw [h1, hright]
    rw [div_self (hr t h y).ne', mul_one]
  have hratio : ∀ θ t h, probability (full θ) t h / probability P t h =
      probability (fun t h o => e θ t h (see o)) t h /
        probability (fun t h o => r t h (see o)) t h := fun θ t => by
    induction t with
    | zero => intro h; simp [probability]
    | succ t ih =>
      intro h
      have h1 := (hP.pos t (Fin.init h) (h (Fin.last t))).ne'
      have h2 := (hr t (Fin.init h) (see (h (Fin.last t)))).ne'
      simp only [probability]
      rw [mul_div_mul_comm, ih, mul_div_mul_comm]
      congr 1
      simp only [full]
      field_simp
  simpa only [hratio] using luck_has_no_author hP hfull hs hs1 hδ T

end World

/-! ## §4. All fixed shares at once -/

section Fixed

variable {K Θ : Type*} [DecidableEq K] [Fintype Θ]

/-- **All Fixed Shares at Once**: after the answer `key t` one believes idea `i` with the share
`v (key t) i`, the same each time. Then no such `v` explains the past better than any given
explanation `b`, improved by what `b` leaves on the table. For each answer this is `most / rounds`,
where no idea beats `b` by more than `most`, added up over the rounds with this answer. For the best
shares `b` nothing is left, so this bound is sharp. -/
theorem fixed_shares_le {T : ℕ} (key : Fin T → K) {p : Θ → Fin T → ℝ} {b : Fin T → ℝ}
    (hb : ∀ t, 0 < b t) {most : K → ℝ} (hmost : ∀ k, 0 < most k)
    (hsum : ∀ k i, ∑ t with key t = k, p i t / b t ≤ most k) {v : K → Θ → ℝ}
    (hp : ∀ i t, 0 ≤ p i t) (hv : ∀ k i, 0 ≤ v k i) (hv1 : ∀ k, ∑ i, v k i = 1) :
    ∏ t, ∑ i, v (key t) i * p i t ≤
      ∏ t, b t * (most (key t) / (Finset.univ.filter fun s => key s = key t).card) := by
  set rounds : K → ℝ := fun k => ((Finset.univ.filter fun s => key s = k).card : ℝ) with hrounds
  have hrounds0 : ∀ t, 0 < rounds (key t) := fun t =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, by simp⟩)
  set x : Fin T → ℝ := fun t => (∑ i, v (key t) i * (p i t / b t)) * (rounds (key t) / most (key t))
    with hx
  have hx0 : ∀ t, 0 ≤ x t := fun t => mul_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (hv _ i) (div_nonneg (hp i t) (hb t).le))
    (div_pos (hrounds0 t) (hmost _)).le
  have h1 : ∀ t, ∑ i, v (key t) i * p i t = x t * (b t * (most (key t) / rounds (key t))) := by
    intro t
    have h2 := (hb t).ne'
    have h3 := (hmost (key t)).ne'
    have h4 := (hrounds0 t).ne'
    have h5 : ∑ i, v (key t) i * p i t = (∑ i, v (key t) i * (p i t / b t)) * b t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [h5, hx]
    field_simp
  -- The factors `x t` are `1` on average, or less.
  have h2 : ∑ t, x t ≤ ∑ _t : Fin T, (1 : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image key)
        (fun t _ => Finset.mem_image_of_mem key (Finset.mem_univ t)) x,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image key)
        (fun t _ => Finset.mem_image_of_mem key (Finset.mem_univ t)) fun _ => (1 : ℝ)]
    refine Finset.sum_le_sum fun k _ => ?_
    have h3 : ∑ t with key t = k, x t =
        (∑ i, v k i * ∑ t with key t = k, p i t / b t) * (rounds k / most k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [hx, (Finset.mem_filter.mp ht).2]
    have h4 : ∑ i, v k i * ∑ t with key t = k, p i t / b t ≤ most k :=
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsum k i) (hv k i)).trans
        (by rw [← Finset.sum_mul, hv1, one_mul])
    rw [h3, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine (mul_le_mul_of_nonneg_right h4 (div_nonneg (Nat.cast_nonneg _) (hmost k).le)).trans ?_
    rw [mul_div_cancel₀ _ (hmost k).ne']
  have h3 : ∏ t, x t ≤ 1 := by
    calc ∏ t, x t ≤ ∏ t, Real.exp (x t - 1) := Finset.prod_le_prod₀ (fun t _ => hx0 t)
          fun t _ => by linarith [Real.add_one_le_exp (x t - 1)]
      _ = Real.exp (∑ t, (x t - 1)) := (Real.exp_sum _ _).symm
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff, Finset.sum_sub_distrib]
          linarith
  simp only [h1]
  rw [Finset.prod_mul_distrib]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun t _ =>
    (mul_pos (hb t) (div_pos (hmost _) (hrounds0 t))).le) h3

end Fixed

/-! ## §5. Would it do as well at other times? -/

section Placebo

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X]

open Classical in
/-- **The Same Column at the Wrong Times**: let `x` be the whole course of a condition and `g • x`
the same course moved to other times, and let all of these be equally likely, whatever has happened.
Then the chance that the true course is among the `k` best of them by any score is at most
`k / |G|`. -/
theorem placebo_le {μ : X → ℝ} (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hmove : ∀ (g : G) x, μ (g • x) = μ x) (score : X → ℝ) (k : ℕ) :
    ∑ x with (Finset.univ.filter fun g : G => score x ≤ score (g • x)).card ≤ k, μ x ≤
      k / Fintype.card G := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  set good : X → Prop := fun x =>
    (Finset.univ.filter fun g : G => score x ≤ score (g • x)).card ≤ k with hgood
  -- Moving everything by `g` changes nothing.
  have h2 : ∀ g : G, ∑ x with good x, μ x = ∑ x, if good (g • x) then μ x else 0 := fun g => by
    rw [Finset.sum_filter, ← Equiv.sum_comp (MulAction.toPerm g)]
    exact Finset.sum_congr rfl fun x _ => by simp only [MulAction.toPerm_apply, hmove]
  -- Of all places that a course can be moved to, at most `k` are among the `k` best.
  have h3 : ∀ x, (Finset.univ.filter fun g : G => good (g • x)).card ≤ k := fun x => by
    set A := Finset.univ.filter fun g : G => good (g • x) with hA
    rcases A.eq_empty_or_nonempty with h4 | h4
    · simp [h4]
    · obtain ⟨g, hg, hmin⟩ := A.exists_min_image (fun g => score (g • x)) h4
      refine le_trans ?_ (Finset.mem_filter.mp hg).2
      refine Finset.card_le_card_of_injOn (fun j => j * g⁻¹) (fun j hj => ?_)
        fun i _ j _ hij => mul_right_cancel hij
      have h5 := hmin j hj
      simpa [smul_smul] using h5
  rw [le_div_iff₀ hG, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  calc ∑ _g : G, ∑ x with good x, μ x = ∑ g : G, ∑ x, if good (g • x) then μ x else 0 :=
        Finset.sum_congr rfl fun g _ => h2 g
    _ = ∑ x, (Finset.univ.filter fun g : G => good (g • x)).card * μ x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x, k * μ x := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h3 x)) (h0 x)
    _ = k := by rw [← Finset.mul_sum, h1, mul_one]

end Placebo

end Rati.Market
