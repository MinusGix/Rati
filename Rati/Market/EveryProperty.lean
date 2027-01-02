/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.List
import Mathlib.Topology.Order.Compact
import Rati.Math.Unbeatable

/-!
# Every Good Property of Honest Beliefs Is a Trader

The markets of this library get all their good properties in one way: find a trader who would get
rich if the prices did not have the property, and give this trader a share. Is this a trick that
happens to work in many cases, or does it always work? Here it is shown that it always works.

Somebody says in every round what the chances of the next outcome are. A **property** is any number
`F` that can be computed from all that was said and all that happened, say, a measure of how badly
the two fit together. Call somebody **honest and informed** if they know the true chances and say
them.

* **`every_property_has_a_trader`**: `F` is at most `c` on average for the honest and informed in
  every possible world, if and only if some trader who starts with `c` and only makes bets that are
  fair at the chances that were said has at least `F` in the end, *whatever* was said and whatever
  happened. So such a property is nothing but a trader.
* **`every_alarm_is_a_trader`**: an alarm goes off with a chance of at most `α` for the honest and
  informed in every world, if and only if a trader who never goes into debt turns `α` into at least
  `1` whenever it goes off.
* **`exists_safe_forecast`**: if what is lost at each outcome varies continuously with the forecast,
  there is a forecast at which no outcome is worse than the forecast itself expects.
* **`can_be_promised`**: so whatever is true of the honest and informed on average, and varies
  continuously with what they say, can be *promised* by somebody who knows nothing, for certain and
  on every history.
* **`many_at_once`**, **`nobody_wins_much`**: many such properties can be promised together, each
  at the price of its share.
* **`jump_cannot_be_promised`**: without continuity this fails. `WhatRecordsShow` shows that secret
  chance mends it, and asks what a record can show at all if so much can be promised.

## What is not covered

The number of rounds is fixed. For promises there have to be finitely many outcomes in each round,
while the trader needs only that every forecast is about finitely many of them. The trader and the
forecasts exist, and nothing is said about how hard they are to compute.

## What was known

That each inequality for martingales in finitely many steps comes from a trading strategy is known
from mathematical finance (Bouchard and Nutz; Beiglböck and Nutz, *Martingale inequalities and
deterministic counterparts*). That a continuous test can be passed without chance, by a fixed point,
is the idea of defensive forecasting (Vovk, Takemura and Shafer) and of forecast hedging (Foster and
Hart).
-/

namespace Rati.Market

open scoped BigOperators
open Convexity Set

/-! ## §1. Averages -/

section Mean

variable {X : Type*}

/-- The average of `v`, if `x` is drawn with the chances `p`. Only finitely many `x` have a chance
that is not zero. -/
noncomputable def expected (p : StdSimplex ℝ X) (v : X → ℝ) : ℝ :=
  p.weights.sum fun x a => a * v x

theorem expected_eq_sum [Fintype X] (p : StdSimplex ℝ X) (v : X → ℝ) :
    expected p v = ∑ x, p.weights x * v x :=
  Finsupp.sum_fintype _ _ fun _ => zero_mul _

theorem expected_mono (p : StdSimplex ℝ X) {v w : X → ℝ} (h : ∀ x, v x ≤ w x) :
    expected p v ≤ expected p w :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.weights_nonneg x)

theorem expected_const (p : StdSimplex ℝ X) (c : ℝ) : expected p (fun _ => c) = c := by
  rw [expected, ← Finsupp.sum_mul, p.total, one_mul]

theorem expected_add (p : StdSimplex ℝ X) (v w : X → ℝ) :
    expected p (fun x => v x + w x) = expected p v + expected p w := by
  simp only [expected, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem expected_mul (p : StdSimplex ℝ X) (c : ℝ) (v : X → ℝ) :
    expected p (fun x => c * v x) = c * expected p v := by
  simp only [expected, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem expected_sub (p : StdSimplex ℝ X) (v w : X → ℝ) :
    expected p (fun x => v x - w x) = expected p v - expected p w := by
  simp only [expected, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]

theorem expected_sum {ι : Type*} (s : Finset ι) (p : StdSimplex ℝ X) (v : ι → X → ℝ) :
    expected p (fun x => ∑ i ∈ s, v i x) = ∑ i ∈ s, expected p (v i) := by
  simp only [expected, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem expected_le (p : StdSimplex ℝ X) {v : X → ℝ} {c : ℝ} (h : ∀ x, v x ≤ c) :
    expected p v ≤ c :=
  (expected_mono p h).trans_eq (expected_const p c)

theorem le_expected (p : StdSimplex ℝ X) {v : X → ℝ} {c : ℝ} (h : ∀ x, c ≤ v x) :
    c ≤ expected p v :=
  (expected_const p c).symm.trans_le (expected_mono p h)

/-- Something is at most the average. -/
theorem exists_le_expected (p : StdSimplex ℝ X) (v : X → ℝ) : ∃ x, v x ≤ expected p v := by
  by_contra! h
  have h1 : ∑ x ∈ p.weights.support, p.weights x * expected p v <
      ∑ x ∈ p.weights.support, p.weights x * v x :=
    Finset.sum_lt_sum_of_nonempty p.support_weights_nonempty fun x hx =>
      mul_lt_mul_of_pos_left (h x)
        ((p.weights_nonneg x).lt_of_ne' (Finsupp.mem_support_iff.mp hx))
  exact h1.ne (expected_const p (expected p v))

end Mean

/-! ## §2. What is said and what happens -/

section Honest

variable {O : Type*}

/-- All that was said and all that happened, the latest first. In each round somebody says what the
chances of the next outcome are, and then it comes. -/
abbrev Record (O : Type*) := List (StdSimplex ℝ O × O)

/-- The average of `F` after `n` more rounds, in the world `W`, if the true chances are said in each
round. `W` gives the chances of the next outcome, depending on all outcomes so far. -/
noncomputable def honest (W : List O → StdSimplex ℝ O) (F : Record O → ℝ) : ℕ → Record O → ℝ
  | 0, h => F h
  | n + 1, h => expected (W (h.map Prod.snd)) fun o => honest W F n ((W (h.map Prod.snd), o) :: h)

/-- The same in the world that is worst for `F`. -/
noncomputable def hardest (F : Record O → ℝ) : ℕ → Record O → ℝ
  | 0, h => F h
  | n + 1, h => ⨆ p : StdSimplex ℝ O, expected p fun o => hardest F n ((p, o) :: h)

theorem honest_mono (W : List O → StdSimplex ℝ O) {F G : Record O → ℝ} {T : ℕ}
    (h1 : ∀ h, h.length = T → F h ≤ G h) :
    ∀ n h, n + h.length = T → honest W F n h ≤ honest W G n h
  | 0, h, hT => h1 h (by omega)
  | n + 1, h, hT => expected_mono _ fun o =>
      honest_mono W h1 n _ (by simp only [List.length_cons]; omega)

theorem honest_const (W : List O → StdSimplex ℝ O) (c : ℝ) :
    ∀ n h, honest W (fun _ => c) n h = c
  | 0, _ => rfl
  | n + 1, h => by simp only [honest, honest_const W c n, expected_const]

theorem honest_sum {ι : Type*} (I : Finset ι) (W : List O → StdSimplex ℝ O) (s : ι → ℝ)
    (F : ι → Record O → ℝ) :
    ∀ n h, honest W (fun h => ∑ i ∈ I, s i * F i h) n h = ∑ i ∈ I, s i * honest W (F i) n h
  | 0, _ => rfl
  | n + 1, h => by simp only [honest, honest_sum I W s F n, expected_sum, expected_mul]

/-- The worst world can be approached: some world is as bad up to `ε`. -/
theorem exists_hard_world [Nonempty O] (F : Record O → ℝ) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, hardest F T [] ≤ honest W F T [] + ε := by
  have hδ : 0 < ε / (T + 1) := by positivity
  set δ := ε / (T + 1) with hδdef
  have hpick : ∀ n h, ∃ p : StdSimplex ℝ O,
      hardest F (n + 1) h ≤ expected p (fun o => hardest F n ((p, o) :: h)) + δ := fun n h => by
    obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup (show hardest F (n + 1) h - δ < ⨆ p : StdSimplex ℝ O,
      expected p fun o => hardest F n ((p, o) :: h) from sub_lt_self _ hδ)
    exact ⟨p, by linarith⟩
  choose g hg using hpick
  -- What is said in this world after the outcomes `os`.
  let said : List O → Record O := fun os =>
    List.rec [] (fun o os r => (g (T - os.length - 1) r, o) :: r) os
  let W : List O → StdSimplex ℝ O := fun os => g (T - os.length - 1) (said os)
  have hsaid : ∀ os, (said os).map Prod.snd = os := fun os => by
    induction os with
    | nil => rfl
    | cons o os ih => exact congrArg (o :: ·) ih
  have hall : ∀ n os, n + os.length = T →
      hardest F n (said os) ≤ honest W F n (said os) + n * δ := fun n => by
    induction n with
    | zero => exact fun os _ => by simp [hardest, honest]
    | succ n ih =>
      intro os hT
      have h1 : T - os.length - 1 = n := by omega
      have h2 : W os = g n (said os) := by simp only [W, h1]
      have h3 : ∀ o, (W os, o) :: said os = said (o :: os) := fun o => rfl
      refine (hg n (said os)).trans ?_
      rw [← h2]
      simp only [honest, hsaid, h3]
      have h4 := expected_mono (W os) fun o => ih (o :: os) (by simp only [List.length_cons]; omega)
      rw [expected_add, expected_const] at h4
      push_cast
      linarith
  refine ⟨W, (hall T [] (by simp)).trans (add_le_add_right ?_ _)⟩
  rw [hδdef, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

theorem hardest_le_of_honest [Nonempty O] {F : Record O → ℝ} {T : ℕ} {c : ℝ}
    (hc : ∀ W, honest W F T [] ≤ c) : hardest F T [] ≤ c :=
  le_of_forall_pos_le_add fun _ hε =>
    let ⟨W, hW⟩ := exists_hard_world F T hε
    hW.trans (add_le_add_left (hc W) _)

end Honest

/-! ## §3. Traders -/

section Traders

variable {O : Type*}

/-- The bets of somebody who sees the record and the new forecast `p`, and then wins `bet h p o` if
the outcome is `o`. They are **fair** if they win nothing on average, should `p` be right. -/
def FairBets (bet : Record O → StdSimplex ℝ O → O → ℝ) : Prop := ∀ h p, expected p (bet h p) = 0

/-- What the bets have won so far. -/
def gains (bet : Record O → StdSimplex ℝ O → O → ℝ) : Record O → ℝ
  | [] => 0
  | (p, o) :: h => gains bet h + bet h p o

theorem honest_gains {bet : Record O → StdSimplex ℝ O → O → ℝ} (hb : FairBets bet)
    (W : List O → StdSimplex ℝ O) (c : ℝ) :
    ∀ n h, honest W (fun h => c + gains bet h) n h = c + gains bet h
  | 0, _ => rfl
  | n + 1, h => by
    simp only [honest, honest_gains hb W c n, gains]
    rw [expected_add, expected_add, expected_const, expected_const, hb, add_zero]

/-- The trader who always bets on how much worse the worst case gets. -/
noncomputable def insurer (F : Record O → ℝ) (T : ℕ) (h : Record O) (p : StdSimplex ℝ O)
    (o : O) : ℝ :=
  hardest F (T - h.length - 1) ((p, o) :: h) -
    expected p fun o => hardest F (T - h.length - 1) ((p, o) :: h)

theorem insurer_fair (F : Record O → ℝ) (T : ℕ) : FairBets (insurer F T) := fun h p => by
  unfold insurer
  rw [expected_sub, expected_const, sub_self]

/-- The worst case is a supremum over a set that is bounded. -/
def Tame (F : Record O → ℝ) (T : ℕ) : Prop := ∀ n h, n + 1 + h.length = T →
  BddAbove (range fun p : StdSimplex ℝ O => expected p fun o => hardest F n ((p, o) :: h))

theorem hardest_le [Nonempty O] {F : Record O → ℝ} {T : ℕ} {M : ℝ}
    (hM : ∀ h, h.length = T → F h ≤ M) : ∀ n h, n + h.length = T → hardest F n h ≤ M
  | 0, h, hT => hM h (by omega)
  | n + 1, h, hT => ciSup_le fun _ => expected_le _ fun _ =>
      hardest_le hM n _ (by simp only [List.length_cons]; omega)

theorem tame_of_le [Nonempty O] {F : Record O → ℝ} {T : ℕ} {M : ℝ}
    (hM : ∀ h, h.length = T → F h ≤ M) : Tame F T := fun n h hT =>
  ⟨M, forall_mem_range.mpr fun _ => expected_le _ fun _ =>
    hardest_le hM n _ (by simp only [List.length_cons]; omega)⟩

theorem Tame.expected_le_hardest {F : Record O → ℝ} {T : ℕ} (hF : Tame F T) {n : ℕ} {h : Record O}
    (hT : n + 1 + h.length = T) (p : StdSimplex ℝ O) :
    expected p (fun o => hardest F n ((p, o) :: h)) ≤ hardest F (n + 1) h :=
  le_ciSup (hF n h hT) p

theorem le_hardest [Nonempty O] {F : Record O → ℝ} {T : ℕ} (hF : Tame F T) {L : ℝ}
    (hL : ∀ h, h.length = T → L ≤ F h) : ∀ n h, n + h.length = T → L ≤ hardest F n h
  | 0, h, hT => hL h (by omega)
  | n + 1, h, hT => (le_expected _ fun _ => le_hardest hF hL n _
      (by simp only [List.length_cons]; omega)).trans
        (hF.expected_le_hardest (by omega) (Classical.arbitrary _))

/-- On every history the insurer has at least what the worst case has become. -/
theorem hardest_le_insurer {F : Record O → ℝ} {T : ℕ} (hF : Tame F T) :
    ∀ h : Record O, h.length ≤ T →
      hardest F (T - h.length) h ≤ hardest F T [] + gains (insurer F T) h
  | [], _ => by simp [gains]
  | (p, o) :: h, hT => by
    simp only [List.length_cons] at hT ⊢
    have h1 := hardest_le_insurer hF h (by omega)
    have h2 := hF.expected_le_hardest (n := T - h.length - 1) (h := h) (by omega) p
    rw [show T - h.length - 1 + 1 = T - h.length by omega] at h2
    simp only [gains, insurer]
    rw [show T - (h.length + 1) = T - h.length - 1 by omega]
    linarith

/-- **Every Property Is a Trader**: let `F` be any bounded number that can be computed from what was
said and what happened in `T` rounds. In every world the honest and informed have `F ≤ c` on
average, if and only if there is a trader with fair bets who starts with `c` and has at least `F` in
the end, whatever was said and whatever happened. On the way this trader never has less than the
least possible value of `F`. -/
theorem every_property_has_a_trader [Nonempty O] {F : Record O → ℝ} {T : ℕ} {L M : ℝ}
    (hL : ∀ h, h.length = T → L ≤ F h) (hM : ∀ h, h.length = T → F h ≤ M) (c : ℝ) :
    (∀ W, honest W F T [] ≤ c) ↔ ∃ bet, FairBets bet ∧
      (∀ h, h.length ≤ T → L ≤ c + gains bet h) ∧ ∀ h, h.length = T → F h ≤ c + gains bet h := by
  constructor
  · intro hc
    have hF := tame_of_le hM
    have h0 := hardest_le_of_honest hc
    refine ⟨insurer F T, insurer_fair F T, fun h hT => ?_, fun h hT => ?_⟩
    · have h1 := hardest_le_insurer hF h hT
      have h2 := le_hardest hF hL (T - h.length) h (by omega)
      linarith
    · have h1 := hardest_le_insurer hF h hT.le
      rw [show T - h.length = 0 by omega] at h1
      exact h1.trans (add_le_add_left h0 _)
  · rintro ⟨bet, hb, -, hF⟩ W
    have h1 := honest_mono W hF T [] (by simp)
    rwa [honest_gains hb, gains, add_zero] at h1

/-- **Every Alarm Is a Trader**: an alarm goes off with a chance of at most `α` for the honest and
informed in every world, if and only if some trader with fair bets, who starts with `α` and never
goes into debt, has at least `1` whenever it goes off. -/
theorem every_alarm_is_a_trader [Nonempty O] (Alarm : Set (Record O)) (T : ℕ) (α : ℝ) :
    (∀ W, honest W (Alarm.indicator 1) T [] ≤ α) ↔ ∃ bet, FairBets bet ∧
      (∀ h, h.length ≤ T → 0 ≤ α + gains bet h) ∧
        ∀ h ∈ Alarm, h.length = T → 1 ≤ α + gains bet h := by
  have h0 : ∀ h : Record O, 0 ≤ Alarm.indicator (1 : Record O → ℝ) h :=
    indicator_nonneg fun _ _ => zero_le_one
  rw [every_property_has_a_trader (fun h _ => h0 h)
    (fun h _ => indicator_le_self' (s := Alarm) (f := 1) (fun _ _ => zero_le_one) h)]
  refine exists_congr fun bet => and_congr_right fun _ => and_congr_right fun hpos =>
    ⟨fun h1 h hA hT => ?_, fun h1 h hT => ?_⟩
  · simpa [hA] using h1 h hT
  · by_cases hA : h ∈ Alarm
    · simpa [hA] using h1 h hA hT
    · simpa [hA] using hpos h hT.le

end Traders

/-! ## §4. What can be promised -/

section Promises

variable {O : Type*} [Finite O]

open Topology in
/-- **A Forecast That Cannot Be Disappointed**: suppose that `v p o` is lost at the outcome `o`
after the forecast `p`, and that this varies continuously with `p`. Then there is a forecast at
which no outcome is worse than the forecast itself expects on average. -/
theorem exists_safe_forecast [Nonempty O] {v : StdSimplex ℝ O → O → ℝ}
    (hv : ∀ o, Continuous fun p => v p o) : ∃ p, ∀ o, v p o ≤ expected p (v p) := by
  classical
  cases nonempty_fintype O
  let w : StdSimplex ℝ O → O → ℝ := fun p => p.weights
  have hw : IsEmbedding w := StdSimplex.isEmbedding_toFun_comp_weights _ _
  let r : (O → ℝ) → StdSimplex ℝ O := Function.invFun w
  have hr : ∀ p, r (w p) = p := Function.leftInverse_invFun hw.injective
  have hrc : ContinuousOn r (range w) := by
    rw [continuousOn_iff_continuous_domRestrict, ← hw.toHomeomorph.comp_continuous_iff']
    exact continuous_id.congr fun p => (hr p).symm
  have hconv : Convex ℝ (range w) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
    rw [StdSimplex.range_toFun_comp_weights]
    refine ⟨mem_iInter.mpr fun o => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (p.weights_nonneg o)) (mul_nonneg hb (q.weights_nonneg o))
    · change ∑ o, (a * p.weights o + b * q.weights o) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.total_of_fintype,
        q.total_of_fintype, mul_one, mul_one, hab]
  let D : (O → ℝ) → (O → ℝ) →ₗ[ℝ] ℝ := fun x => ∑ o, v (r x) o • LinearMap.proj o
  have hD : ∀ x y, D x y = ∑ o, v (r x) o * y o := fun x y => by simp [D]
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Math.exists_unbeatable (isCompact_range hw.continuous) hconv
    (range_nonempty w) (D := D) fun y _ => by
      simp only [hD, Pi.sub_apply]
      exact continuousOn_finsetSum _ fun o _ => ((hv o).comp_continuousOn hrc).mul
        (continuousOn_const.sub (continuous_apply o).continuousOn)
  refine ⟨p, fun o => ?_⟩
  have h1 := hp (w (.single o)) (mem_range_self _)
  rw [map_sub, hD, hD, hr, sub_nonpos] at h1
  rw [expected_eq_sum]
  calc v p o = ∑ o', v p o' * w (.single o) o' := by simp [w, Finsupp.single_apply]
    _ ≤ _ := h1
    _ = _ := Finset.sum_congr rfl fun o' _ => mul_comm _ _

/-- All forecasts in the record are those that the rule `say` gives. -/
def Follows (say : Record O → StdSimplex ℝ O) : Record O → Prop
  | [] => True
  | (p, _) :: h => p = say h ∧ Follows say h

theorem continuous_expected {X : Type*} [TopologicalSpace X] {p : X → StdSimplex ℝ O}
    {v : X → O → ℝ} (hp : Continuous p) (hv : ∀ o, Continuous fun x => v x o) :
    Continuous fun x => expected (p x) (v x) := by
  cases nonempty_fintype O
  simp only [expected_eq_sum]
  exact continuous_finsetSum _ fun o _ =>
    ((StdSimplex.continuous_weights_apply _ o).comp hp).mul (hv o)

variable [TopologicalSpace O]

theorem continuous_hardest {F : Record O → ℝ} (hF : Continuous F) :
    ∀ n, Continuous (hardest F n)
  | 0 => hF
  | n + 1 => by
    have h1 : Continuous fun x : Record O × StdSimplex ℝ O =>
        expected x.2 fun o => hardest F n ((x.2, o) :: x.1) :=
      continuous_expected continuous_snd fun o => (continuous_hardest hF n).comp
        (List.continuous_cons.comp ((continuous_snd.prodMk continuous_const).prodMk continuous_fst))
    have h2 := isCompact_univ.continuous_sSup
      (f := fun (h : Record O) (p : StdSimplex ℝ O) =>
        expected p fun o => hardest F n ((p, o) :: h)) h1
    simp only [image_univ] at h2
    exact h2

theorem tame_of_continuous {F : Record O → ℝ} (hF : Continuous F) (T : ℕ) : Tame F T :=
  fun n _ _ => (isCompact_range (continuous_expected continuous_id fun _ =>
    (continuous_hardest hF n).comp (List.continuous_cons.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)))).bddAbove

/-- **What Is True on Average Can Be Promised**: let `F` vary continuously with what was said (take
the discrete topology on the outcomes, or any other). If in every world the honest and informed have
`F ≤ c` on average, then there is a rule for what to say that has `F ≤ c` on every history. It knows
nothing about the world. -/
theorem can_be_promised [Nonempty O] {F : Record O → ℝ} (hF : Continuous F) {T : ℕ} {c : ℝ}
    (hc : ∀ W, honest W F T [] ≤ c) :
    ∃ say, ∀ h, h.length = T → Follows say h → F h ≤ c := by
  have hpick : ∀ n (h : Record O), ∃ p, ∀ o, hardest F n ((p, o) :: h) ≤
      expected p fun o => hardest F n ((p, o) :: h) := fun n h =>
    exists_safe_forecast fun o => (continuous_hardest hF n).comp (List.continuous_cons.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  choose g hg using hpick
  refine ⟨fun h => g (T - h.length - 1) h, fun h hT hsay => ?_⟩
  have hall : ∀ h : Record O, h.length ≤ T → Follows (fun h => g (T - h.length - 1) h) h →
      hardest F (T - h.length) h ≤ hardest F T [] := fun h => by
    induction h with
    | nil => exact fun _ _ => le_rfl
    | cons x h ih =>
      obtain ⟨p, o⟩ := x
      rintro hT ⟨rfl, hh⟩
      simp only [List.length_cons] at hT ⊢
      have h1 := (tame_of_continuous hF T).expected_le_hardest (n := T - h.length - 1) (h := h)
        (by omega) (g (T - h.length - 1) h)
      rw [show T - h.length - 1 + 1 = T - h.length by omega] at h1
      rw [show T - (h.length + 1) = T - h.length - 1 by omega]
      exact ((hg _ h o).trans h1).trans (ih (by omega) hh)
  have h1 := hall h hT.le hsay
  rw [show T - h.length = 0 by omega] at h1
  exact h1.trans (hardest_le_of_honest hc)

/-- **Many Promises at Once**: several properties that are not negative can be promised together.
Each costs the inverse of its share. -/
theorem many_at_once [Nonempty O] {ι : Type*} [Fintype ι] {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hs1 : ∑ i, s i ≤ 1) {F : ι → Record O → ℝ} (hF : ∀ i, Continuous (F i)) {T : ℕ} {c : ℝ}
    (h0 : ∀ i h, h.length = T → 0 ≤ F i h) (hc0 : 0 ≤ c) (hc : ∀ i W, honest W (F i) T [] ≤ c) :
    ∃ say, ∀ h, h.length = T → Follows say h → ∀ i, F i h ≤ c / s i := by
  obtain ⟨say, hsay⟩ := can_be_promised (F := fun h => ∑ i, s i * F i h) (T := T) (c := c)
    (by fun_prop) fun W => by
      rw [honest_sum]
      calc _ ≤ ∑ i, s i * c :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i W) (hs i).le
        _ = (∑ i, s i) * c := (Finset.sum_mul ..).symm
        _ ≤ 1 * c := mul_le_mul_of_nonneg_right hs1 hc0
        _ = c := one_mul c
  refine ⟨say, fun h hT hh i => ?_⟩
  rw [le_div_iff₀ (hs i), mul_comm]
  exact (Finset.single_le_sum (f := fun i => s i * F i h)
    (fun i _ => mul_nonneg (hs i).le (h0 i h hT)) (Finset.mem_univ i)).trans (hsay h hT hh)

omit [Finite O] [TopologicalSpace O] in
/-- The square of what fair bets have won grows at most by the largest variance of a round. -/
theorem honest_gains_sq {bet : Record O → StdSimplex ℝ O → O → ℝ} (hb : FairBets bet)
    (hv : ∀ h p, expected p (fun o => bet h p o ^ 2) ≤ 1) (W : List O → StdSimplex ℝ O) :
    ∀ n h, honest W (fun h => gains bet h ^ 2) n h ≤ gains bet h ^ 2 + n
  | 0, _ => by simp [honest]
  | n + 1, h => by
    have h1 := expected_mono (W (h.map Prod.snd)) fun o =>
      honest_gains_sq hb hv W n ((W (h.map Prod.snd), o) :: h)
    refine h1.trans ?_
    set p := W (h.map Prod.snd)
    have h2 : ∀ o, gains bet ((p, o) :: h) ^ 2 + n =
        gains bet h ^ 2 + n + 2 * gains bet h * bet h p o + bet h p o ^ 2 := fun o => by
      rw [gains]
      ring
    simp only [h2]
    rw [expected_add, expected_add, expected_const, expected_mul, hb, mul_zero, add_zero]
    push_cast
    linarith [hv h p]

/-- **Nobody Wins Much**: take any finite list of bettors whose bets are fair, continuous in the
forecast and of variance at most `1`. Some rule for what to say, without any knowledge, keeps what
each of them wins or loses in `T` rounds below the root of `T` divided by their share, on every
history. So the forecasts are unbiased in every respect on the list. -/
theorem nobody_wins_much [Nonempty O] {ι : Type*} [Fintype ι] {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hs1 : ∑ i, s i ≤ 1) {bet : ι → Record O → StdSimplex ℝ O → O → ℝ}
    (hb : ∀ i, FairBets (bet i)) (hv : ∀ i h p, expected p (fun o => bet i h p o ^ 2) ≤ 1)
    (hcont : ∀ i, Continuous (gains (bet i))) (T : ℕ) :
    ∃ say, ∀ h, h.length = T → Follows say h → ∀ i, |gains (bet i) h| ≤ √(T / s i) := by
  obtain ⟨say, hsay⟩ := many_at_once hs hs1 (F := fun i h => gains (bet i) h ^ 2)
    (fun i => (hcont i).pow 2) (T := T) (c := T) (fun i h _ => sq_nonneg _) T.cast_nonneg
    fun i W => by simpa [gains] using honest_gains_sq (hb i) (hv i) W T []
  exact ⟨say, fun h hT hh i => Real.abs_le_sqrt (hsay h hT hh i)⟩

end Promises

/-! ## §5. Why continuity matters -/

section Jump

/-- What somebody loses who bets one unit on the side that the forecast thinks more likely (on
`true` if both are equal), and pays what the forecast says that this is worth. -/
noncomputable def sideLoss (p : StdSimplex ℝ Bool) (o : Bool) : ℝ :=
  if 1 / 2 ≤ p.weights true then p.weights true - (if o then 1 else 0)
  else (if o then 1 else 0) - p.weights true

theorem expected_bool (p : StdSimplex ℝ Bool) (v : Bool → ℝ) :
    expected p v = p.weights true * v true + (1 - p.weights true) * v false := by
  have h1 := p.total_of_fintype
  rw [Fintype.sum_bool] at h1
  rw [expected_eq_sum, Fintype.sum_bool, ← h1]
  ring

/-- **A Jump Cannot Be Promised Away**: the honest and informed have the loss `sideLoss` exactly `0`
on average in every world, and yet after every forecast some outcome makes it at least one half. -/
theorem jump_cannot_be_promised (p : StdSimplex ℝ Bool) :
    expected p (sideLoss p) = 0 ∧ ∃ o, 1 / 2 ≤ sideLoss p o := by
  rw [expected_bool]
  by_cases h : 1 / 2 ≤ p.weights true
  · simp only [sideLoss, h, ↓reduceIte, Bool.false_eq_true]
    exact ⟨by ring, false, by simpa using h⟩
  · simp only [sideLoss, h, ↓reduceIte, Bool.false_eq_true]
    exact ⟨by ring, true, by simp only [↓reduceIte]; linarith⟩

end Jump

end Rati.Market
