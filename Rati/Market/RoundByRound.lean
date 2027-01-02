/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.SlowWorlds

/-!
# Round by Round

In `ChangingWorlds.lean` and `SlowWorlds.lean` somebody claims to know the world, and says right at
the start how it will go on after every possible past. Nobody does this. A forecaster says each day
what the chances for tomorrow are. This is less to hold them to, and somebody who does not know the
world may use what has happened so far to choose what to say. Is it still possible to tell?

* **`round_by_round`**: yes, whenever one can see in the record itself that somebody claims what is
  not possible. Then one asks two things. Could a possible world have had these chances? And did
  what happened not surprise them much more than it surprises somebody who only knows what such
  worlds are like in general?
* **`slow_shows_round_by_round`**: this is so for every limit to how fast the chances change. So a
  record of daily forecasts shows everything in the end, however generous the limit is. The same
  holds if the chances respond in any way, but only within few laws
  (`responding_shows_round_by_round`).
* **`change_shows_round_by_round`**: if the chances change in any way, but do not respond to what
  happened, then this test fails: nothing in a record shows by itself that a forecast used the past,
  and whoever says what the blend believes is never more surprised than the blend (`claimed_told`).
  But another test works. The outcomes are drawn in pairs of equals, and one looks at whether the
  two forecasts of a pair expected them to be equal.

Together with `any_record_can_be_faked` this is the answer for forecasts that are made day by day:
if the chances may respond to the past freely, a record shows nothing, and if they may only change,
or may respond only within a limit, then it shows everything in the end.

## What was known

Pomatto (*Testable forecasts*, 2021) remarks that a test by likelihoods needs only the forecasts
that were made along the way. This holds if the forecaster is bound to announce a possible world.
If they are not, one has to see from the record whether they did. Here this is the condition
`hmend`.
-/

namespace Rati.Market

open scoped BigOperators
open Convexity Set

/-! ## §1. What was said along the way -/

section Along

variable {O : Type*}

/-- The record of somebody who says the chances of the world `Q`, if `h` is what happens. -/
def told (Q : World O) : List O → Record O
  | [] => []
  | o :: h => (Q h, o) :: told Q h

/-- The chance of what happened, according to what was said. -/
noncomputable def claimed : Record O → ℝ
  | [] => 1
  | x :: r => claimed r * x.1.weights x.2

theorem claimed_told (Q : World O) : ∀ h, claimed (told Q h) = chance Q h
  | [] => rfl
  | o :: h => by rw [told, claimed, claimed_told Q h, chance]

theorem map_snd_told (Q : World O) : ∀ h, (told Q h).map Prod.snd = h
  | [] => rfl
  | o :: h => by rw [told, List.map_cons, map_snd_told Q h]

/-- The average of `F` after `n` more rounds in the world `W`, if what is said is drawn by lot with
the chances `say r` after the record `r`. -/
noncomputable def met (W : World O) (say : Record O → StdSimplex ℝ (StdSimplex ℝ O))
    (F : Record O → ℝ) : ℕ → Record O → ℝ
  | 0, r => F r
  | n + 1, r => expected (say r) fun p =>
      expected (W (r.map Prod.snd)) fun o => met W say F n ((p, o) :: r)

/-- What is said if one chooses with `pick` what to say after each record. -/
def picked (pick : Record O → StdSimplex ℝ O) : List O → Record O
  | [] => []
  | o :: h => (pick (picked pick h), o) :: picked pick h

theorem told_picked (pick : Record O → StdSimplex ℝ O) :
    ∀ h, told (fun h => pick (picked pick h)) h = picked pick h
  | [] => rfl
  | o :: h => by rw [told, told_picked pick h, picked]

theorem exists_expected_le {X : Type*} (p : StdSimplex ℝ X) (v : X → ℝ) :
    ∃ x, expected p v ≤ v x := by
  obtain ⟨x, hx⟩ := exists_le_expected p fun x => (-1) * v x
  rw [expected_mul] at hx
  exact ⟨x, by linarith⟩

variable [Fintype O]

/-- The sum over `n + 1` rounds, beginning with the first one. -/
theorem overall_first (n : ℕ) (f : List O → ℝ) :
    overall (n + 1) f = ∑ o, overall n fun g => f (g ++ [o]) := by
  rw [Nat.add_comm, overall_append]
  rfl

/-- One more round, and then the rest. -/
theorem step_told (W Q : World O) (F : Record O → ℝ) (n : ℕ) (h : List O) :
    expected (W h) (fun o => overall n fun g =>
      chance (remains W (o :: h)) g * F (told Q (g ++ o :: h))) =
        overall (n + 1) fun g => chance (remains W h) g * F (told Q (g ++ h)) := by
  rw [overall_first, expected_eq_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← overall_mul_left]
  refine overall_congr fun g _ => ?_
  have h1 : remains (remains W h) [o] = remains W (o :: h) := funext fun g => by
    simp only [remains, List.append_assoc, List.singleton_append]
  rw [chance_append, h1, List.append_assoc, List.singleton_append, ← mul_assoc]
  congr 2
  exact (one_mul _).symm

theorem honest_told (W : World O) (F : Record O → ℝ) : ∀ (n : ℕ) (h : List O),
    honest W F n (told W h) = overall n fun g => chance (remains W h) g * F (told W (g ++ h))
  | 0, h => (one_mul _).symm
  | n + 1, h => by
    rw [← step_told, honest, map_snd_told]
    congr 1
    exact funext fun o => honest_told W F n (o :: h)

theorem honest_eq (W : World O) (F : Record O → ℝ) (n : ℕ) :
    honest W F n [] = overall n fun h => chance W h * F (told W h) := by
  have h1 : honest W F n [] = _ := honest_told W F n []
  have h2 : remains W [] = W := funext fun g => by rw [remains, List.append_nil]
  simpa only [h2, List.append_nil] using h1

/-- To draw by lot what to say does not help against a world that one knows: some fixed way to
choose what to say is at least as good. -/
theorem exists_told (B : World O) (say : Record O → StdSimplex ℝ (StdSimplex ℝ O))
    (F : Record O → ℝ) (T : ℕ) :
    ∃ Q : World O, (overall T fun h => chance B h * F (told Q h)) ≤ met B say F T [] := by
  choose pick hpick using fun r : Record O => exists_le_expected (say r) fun p =>
    expected (B (r.map Prod.snd)) fun o => met B say F (T - r.length - 1) ((p, o) :: r)
  set Q : World O := fun h => pick (picked pick h) with hQ
  have hlen : ∀ h, (told Q h).length = h.length := fun h => by
    conv_rhs => rw [← map_snd_told Q h, List.length_map]
  have key : ∀ (n : ℕ) (h : List O), n + h.length = T →
      (overall n fun g => chance (remains B h) g * F (told Q (g ++ h))) ≤
        met B say F n (told Q h) := fun n => by
    induction n with
    | zero => exact fun h _ => (one_mul _).le
    | succ n ih =>
      intro h hT
      have h1 := hpick (told Q h)
      rw [hlen, map_snd_told, show T - h.length - 1 = n by omega] at h1
      rw [met, map_snd_told]
      refine le_trans ?_ h1
      rw [← step_told]
      refine expected_mono _ fun o => ?_
      have h2 := ih (o :: h) (by rw [List.length_cons]; omega)
      have h3 : pick (told Q h) = Q h := by rw [hQ, told_picked]
      rw [h3]
      exact h2
  refine ⟨Q, ?_⟩
  have h1 : _ ≤ met B say F T [] := key T [] (by simp)
  have h2 : remains B [] = B := funext fun g => by rw [remains, List.append_nil]
  simpa only [h2, List.append_nil] using h1

/-- To draw a world and then to meet somebody in it, is to meet them in the blend. -/
theorem met_learner {Θ : Type*} (w : Θ → World O) (m : StdSimplex ℝ Θ)
    (say : Record O → StdSimplex ℝ (StdSimplex ℝ O)) (F : Record O → ℝ) :
    ∀ (n : ℕ) (r : Record O),
      expected m (fun θ => chance (w θ) (r.map Prod.snd) * met (w θ) say F n r) =
        chance (learner w m) (r.map Prod.snd) * met (learner w m) say F n r
  | 0, r => by
    simp only [met, mul_comm _ (F r), expected_mul, chance_learner]
    rfl
  | n + 1, r => by
    have h1 : ∀ W : World O, chance W (r.map Prod.snd) * met W say F (n + 1) r =
        expected (say r) fun p => ∑ o, chance W (((p, o) :: r).map Prod.snd) *
          met W say F n ((p, o) :: r) := fun W => by
      rw [met, ← expected_mul]
      congr 1
      refine funext fun p => ?_
      rw [expected_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by rw [List.map_cons, chance, mul_assoc]
    simp only [h1]
    rw [expected_comm]
    congr 1
    refine funext fun p => ?_
    rw [expected_sum]
    exact Finset.sum_congr rfl fun o _ => met_learner w m say F n ((p, o) :: r)

/-- Whatever one says, in some of the worlds one fares at least as in the blend. -/
theorem exists_met {𝒲 : Set (World O)} (M : StdSimplex ℝ 𝒲)
    (say : Record O → StdSimplex ℝ (StdSimplex ℝ O)) (F : Record O → ℝ) (n : ℕ) :
    ∃ W ∈ 𝒲, met (learner (fun W : 𝒲 => W.1) M) say F n [] ≤ met W say F n [] := by
  obtain ⟨W, hW⟩ := exists_expected_le M fun W : 𝒲 => met W.1 say F n []
  refine ⟨W.1, W.2, ?_⟩
  have h1 := met_learner (fun W : 𝒲 => W.1) M say F n []
  simp only [List.map_nil, chance, one_mul] at h1
  rwa [← h1]

end Along

/-! ## §2. When the rule can be seen -/

section Seen

variable {O : Type*} [Fintype O] {𝒲 : Set (World O)} {Legal : Record O → Prop}

open Classical in
/-- **Round by Round Is Enough**: suppose that one can see in a record if what was said is not
possible, in the following sense. What is said in a possible world is always `Legal`. And whatever
somebody says, as long as it is `Legal` it is what one would say in some possible world. Let a blend
of worlds be at most `a` alike to every possible world. Then some test that looks only at what was
said along the way accuses those who know the world with a chance of at most `1 / l`, and those who
do not know it, whatever they say and however they use what has happened so far, with a chance of at
least `1 - √l * a` in some possible world. -/
theorem round_by_round (hlegal : ∀ W ∈ 𝒲, ∀ h, Legal (told W h))
    (hmend : ∀ Q : World O, ∃ Q' ∈ 𝒲, ∀ h, Legal (told Q h) → chance Q h = chance Q' h)
    (M : StdSimplex ℝ 𝒲) {n : ℕ} {a l : ℝ} (hl : 0 < l)
    (ha : ∀ Q ∈ 𝒲, alike (run (learner (fun W : 𝒲 => W.1) M) n) (run Q n) ≤ a) :
    ∃ F : Record O → ℝ, (∀ r, 0 ≤ F r ∧ F r ≤ 1) ∧ (∀ W ∈ 𝒲, honest W F n [] ≤ 1 / l) ∧
      ∀ say, ∃ W ∈ 𝒲, 1 - √l * a ≤ met W say F n [] := by
  set B := learner (fun W : 𝒲 => W.1) M
  let F : Record O → ℝ := fun r =>
    if Legal r ∧ chance B (r.map Prod.snd) ≤ l * claimed r then 0 else 1
  refine ⟨F, fun r => ?_, fun W hW => ?_, fun say => ?_⟩
  · simp only [F]
    split_ifs <;> norm_num
  · rw [honest_eq, ← overall_chance B n, div_eq_mul_inv, ← overall_mul_right]
    refine overall_mono fun h _ => ?_
    simp only [F, claimed_told, map_snd_told, hlegal W hW h, true_and]
    split_ifs with h1
    · rw [mul_zero]
      exact mul_nonneg (chance_nonneg _ _) (inv_nonneg.mpr hl.le)
    · rw [mul_one, ← div_eq_mul_inv, le_div_iff₀ hl]
      linarith
  · obtain ⟨W, hW, h1⟩ := exists_met M say F n
    refine ⟨W, hW, le_trans ?_ h1⟩
    obtain ⟨Q, hQ⟩ := exists_told B say F n
    refine le_trans ?_ hQ
    obtain ⟨Q', hQ', hmend⟩ := hmend Q
    have h2 : √l * alike (run B n) (run Q' n) ≤ √l * a :=
      mul_le_mul_of_nonneg_left (ha Q' hQ') (Real.sqrt_nonneg l)
    rw [alike_run, ← overall_mul_left] at h2
    have h3 : overall n (chance B) ≤ overall n fun h => chance B h * F (told Q h) +
        √l * (√(chance B h) * √(chance Q' h)) := overall_mono fun h _ => by
      have h4 := chance_nonneg B h
      simp only [F, claimed_told, map_snd_told]
      split_ifs with h5
      · rw [mul_zero, zero_add]
        calc chance B h = √(chance B h) * √(chance B h) := (Real.mul_self_sqrt h4).symm
          _ ≤ √(chance B h) * √(l * chance Q' h) := mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (by rw [← hmend h h5.1]; exact h5.2)) (Real.sqrt_nonneg _)
          _ = _ := by rw [Real.sqrt_mul hl.le]; ring
      · rw [mul_one]
        exact le_add_of_nonneg_right (by positivity)
    rw [overall_chance, overall_add] at h3
    linarith

open Filter Topology in
/-- If everything shows in the end about claims that are made at the start, and if one can see in a
record what is not possible, then everything shows in the end round by round. -/
theorem round_by_round_in_the_end (h𝒲 : 𝒲.Nonempty) (hlim : Tendsto (canShow 𝒲) atTop (𝓝 1))
    (hlegal : ∀ W ∈ 𝒲, ∀ h, Legal (told W h))
    (hmend : ∀ Q : World O, ∃ Q' ∈ 𝒲, ∀ h, Legal (told Q h) → chance Q h = chance Q' h)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ F : Record O → ℝ, (∀ r, 0 ≤ F r ∧ F r ≤ 1) ∧
      (∀ W ∈ 𝒲, honest W F n [] ≤ η) ∧ ∀ say, ∃ W ∈ 𝒲, 1 - η ≤ met W say F n [] := by
  have := h𝒲.to_subtype
  have hδ : 0 < min 1 (η ^ 3 / 2) := lt_min one_pos (by positivity)
  set δ := min 1 (η ^ 3 / 2)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ η ^ 3 / 2 := min_le_right _ _
  filter_upwards [hlim.eventually_const_lt (show 1 - δ < 1 by linarith)] with n hn
  obtain ⟨M, hM⟩ := exists_far hn
  obtain ⟨F, h1, h2, h3⟩ := round_by_round (a := √(η ^ 3)) hlegal hmend M (n := n)
    (inv_pos.mpr hη) fun Q hQ => (alike_le _ _).trans (Real.sqrt_le_sqrt (by
      have h4 := hM ⟨Q, hQ⟩
      rw [← run_learner] at h4
      nlinarith))
  refine ⟨F, h1, fun W hW => (h2 W hW).trans_eq (by rw [one_div, inv_inv]), fun say => ?_⟩
  obtain ⟨W, hW, h4⟩ := h3 say
  refine ⟨W, hW, le_trans (le_of_eq ?_) h4⟩
  rw [← Real.sqrt_mul (inv_nonneg.mpr hη.le), show η⁻¹ * η ^ 3 = η ^ 2 by field_simp,
    Real.sqrt_sq hη.le]

/-- What was said never changed by more than `ε` from one round to the next. -/
def Steady (ε : ℝ) : Record O → Prop
  | x :: y :: r => apart x.1 y.1 ≤ ε ∧ Steady ε (y :: r)
  | _ => True

open Classical in
/-- What somebody says, but never faster than allowed. -/
noncomputable def steadied (ε : ℝ) (Q : World O) : World O
  | [] => Q []
  | o :: h => if apart (Q (o :: h)) (steadied ε Q h) ≤ ε then Q (o :: h) else steadied ε Q h

theorem steadied_mem {ε : ℝ} (hε : 0 ≤ ε) (Q : World O) : steadied ε Q ∈ Slow O ε := fun h o => by
  rw [steadied]
  split_ifs with h1
  exacts [h1, (apart_self _).trans_le hε]

theorem steady_told {ε : ℝ} {W : World O} (hW : W ∈ Slow O ε) : ∀ h, Steady ε (told W h)
  | [] => trivial
  | [_] => trivial
  | _ :: x :: h => ⟨hW h x, steady_told hW (x :: h)⟩

theorem steadied_eq {ε : ℝ} (Q : World O) : ∀ (h : List O) (o : O),
    Steady ε (told Q (o :: h)) → steadied ε Q h = Q h ∧ Steady ε (told Q h)
  | [], _, _ => ⟨rfl, trivial⟩
  | x :: h, _, hs => by
    obtain ⟨h1, h2⟩ := hs
    change Steady ε (told Q (x :: h)) at h2
    refine ⟨?_, h2⟩
    rw [steadied, (steadied_eq Q h x h2).1]
    exact ite_eq_left h1

theorem chance_steadied {ε : ℝ} (Q : World O) : ∀ h, Steady ε (told Q h) →
    chance Q h = chance (steadied ε Q) h
  | [], _ => rfl
  | o :: h, hs => by
    obtain ⟨h1, h2⟩ := steadied_eq Q h o hs
    rw [chance, chance, chance_steadied Q h h2, h1]

open Filter Topology in
/-- **Daily Forecasts in a Slow World**: let one outcome change the chance of an event by at most
`ε`, where `ε < 1`. Then for all long enough records some test of the daily forecasts accuses those
who know the world with a chance of at most `η`, and those who do not know it, whatever they do,
with a chance of at least `1 - η` in some slow world. -/
theorem slow_shows_round_by_round [Nontrivial O] {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ F : Record O → ℝ, (∀ r, 0 ≤ F r ∧ F r ≤ 1) ∧
      (∀ W ∈ Slow O ε, honest W F n [] ≤ η) ∧
        ∀ say, ∃ W ∈ Slow O ε, 1 - η ≤ met W say F n [] :=
  round_by_round_in_the_end (slow_nonempty h0) (slow_shows h0 h1 inter_subset_left subset_rfl)
    (fun _ hW h => steady_told hW h)
    (fun Q => ⟨_, steadied_mem h0 Q, chance_steadied Q⟩) hη

open Filter Topology in
/-- **Daily Forecasts With Few Laws**: the same holds if the chances respond to what happened in any
way, but only within a closed set of laws that does not contain its blends, for example if there are
finitely many laws and more than one. -/
theorem responding_shows_round_by_round {K : Set (StdSimplex ℝ O)} (hK : K.Nonempty)
    (hclosed : IsClosed K) (hblend : ¬ ∀ m : StdSimplex ℝ K, blend (fun P : K => P.1) m ∈ K)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ F : Record O → ℝ, (∀ r, 0 ≤ F r ∧ F r ≤ 1) ∧
      (∀ W ∈ Responding K, honest W F n [] ≤ η) ∧
        ∀ say, ∃ W ∈ Responding K, 1 - η ≤ met W say F n [] := by
  classical
  obtain ⟨P, hP⟩ := hK
  refine round_by_round_in_the_end (Legal := fun r => ∀ x ∈ r, x.1 ∈ K) ⟨fun _ => P, fun _ => hP⟩
    ((responding_iff ⟨P, hP⟩ hclosed).2 hblend) (fun W hW h => ?_) (fun Q => ?_) hη
  · induction h with
    | nil => simp [told]
    | cons o h ih =>
      rw [told]
      exact List.forall_mem_cons.mpr ⟨hW h, ih⟩
  · refine ⟨fun h => if Q h ∈ K then Q h else P, fun h => ?_, fun h hh => ?_⟩
    · change (if Q h ∈ K then Q h else P) ∈ K
      split_ifs with h1
      exacts [h1, hP]
    · induction h with
      | nil => rfl
      | cons o h ih =>
        rw [told] at hh
        obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hh
        rw [chance, chance, ih h2, ite_eq_left h1]

end Seen

/-! ## §3. When it cannot be seen -/

section Pairs

variable {O : Type*}

/-- The outcomes come in pairs, both `a` or both `b`. -/
def Pairs (a b : O) : List O → Prop
  | [] => True
  | [_] => False
  | y :: x :: h => (x = a ∧ y = a ∨ x = b ∧ y = b) ∧ Pairs a b h

/-- How likely `p`, and then `q`, make it that a pair of equals comes. -/
noncomputable def equals (a b : O) (p q : StdSimplex ℝ O) : ℝ :=
  p.weights a * q.weights a + p.weights b * q.weights b

/-- The surprise at a pair `x, x`, from `0` for a large one upwards. Somebody may have thought that
just this pair is unlikely, or that equals are unlikely, and both count half. -/
noncomputable def calm (a b : O) (p q : StdSimplex ℝ O) (x : O) : ℝ :=
  4 * (p.weights x * q.weights x) * equals a b p q /
    (equals a b p q + 2 * (p.weights x * q.weights x))

/-- All surprises multiplied. -/
noncomputable def calmness (a b : O) : Record O → ℝ
  | y :: x :: r => calmness a b r * calm a b x.1 y.1 x.2
  | _ => 1

theorem equals_nonneg (a b : O) (p q : StdSimplex ℝ O) : 0 ≤ equals a b p q :=
  add_nonneg (mul_nonneg (p.weights_nonneg a) (q.weights_nonneg a))
    (mul_nonneg (p.weights_nonneg b) (q.weights_nonneg b))

theorem calm_nonneg (a b : O) (p q : StdSimplex ℝ O) (x : O) : 0 ≤ calm a b p q x := by
  have h1 := equals_nonneg a b p q
  have h2 := mul_nonneg (p.weights_nonneg x) (q.weights_nonneg x)
  unfold calm
  positivity

theorem calmness_nonneg (a b : O) : ∀ r : Record O, 0 ≤ calmness a b r
  | [] => zero_le_one
  | [_] => zero_le_one
  | _ :: _ :: r => mul_nonneg (calmness_nonneg a b r) (calm_nonneg _ _ _ _ _)

/-- The share of the pair `x, x` in the price of the test. -/
noncomputable def share (a b : O) (p q : StdSimplex ℝ O) (x : O) : ℝ :=
  (equals a b p q + 2 * (p.weights x * q.weights x)) / (4 * equals a b p q)

theorem share_nonneg (a b : O) (p q : StdSimplex ℝ O) (x : O) : 0 ≤ share a b p q x := by
  have h1 := equals_nonneg a b p q
  have h2 := mul_nonneg (p.weights_nonneg x) (q.weights_nonneg x)
  unfold share
  positivity

theorem calm_mul_share (a b : O) (p q : StdSimplex ℝ O) {x : O} (hx : x = a ∨ x = b) :
    calm a b p q x * share a b p q x = p.weights x * q.weights x := by
  have h1 := mul_nonneg (p.weights_nonneg a) (q.weights_nonneg a)
  have h2 := mul_nonneg (p.weights_nonneg b) (q.weights_nonneg b)
  have h3 := mul_nonneg (p.weights_nonneg x) (q.weights_nonneg x)
  rcases (equals_nonneg a b p q).eq_or_lt with h0 | h0
  · have h4 : p.weights x * q.weights x = 0 := by
      unfold equals at h0
      rcases hx with rfl | rfl <;> linarith
    rw [calm, h4]
    simp
  · unfold calm share
    field_simp

theorem share_add_share_le (a b : O) (p q : StdSimplex ℝ O) :
    share a b p q a + share a b p q b ≤ 1 := by
  rcases (equals_nonneg a b p q).eq_or_lt with h0 | h0
  · simp [share, ← h0]
  · rw [share, share, ← add_div, div_le_one (by positivity)]
    unfold equals
    linarith

/-- The price of a whole record in the world `W`. -/
noncomputable def toll (a b : O) (W : World O) : List O → ℝ
  | _ :: x :: h => toll a b W h * share a b (W h) (W (x :: h)) x
  | _ => 1

theorem toll_nonneg (a b : O) (W : World O) : ∀ h, 0 ≤ toll a b W h
  | [] => zero_le_one
  | [_] => zero_le_one
  | _ :: _ :: h => mul_nonneg (toll_nonneg a b W h) (share_nonneg _ _ _ _ _)

theorem chance_of_pairs (a b : O) (W : World O) : ∀ h, Pairs a b h →
    chance W h = calmness a b (told W h) * toll a b W h
  | [], _ => (one_mul 1).symm
  | y :: x :: h, h3 => by
    have h4 : y = x ∧ (x = a ∨ x = b) := by
      rcases h3.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    obtain ⟨rfl, h5⟩ := h4
    have h6 := calm_mul_share a b (W h) (W (y :: h)) h5
    rw [chance, chance, chance_of_pairs a b W h h3.2, told, told, calmness, toll]
    calc _ = calmness a b (told W h) * toll a b W h *
          ((W h).weights y * (W (y :: h)).weights y) := by ring
      _ = _ := by rw [← h6]; ring

theorem ite_both (P Q : Prop) (x : ℝ) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
    (if P ∧ Q then x else 0) = if P then if Q then x else 0 else 0 := by
  by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]

variable [Fintype O]

omit [Fintype O] in
/-- **The Pairs Cannot Be Foreseen**: whatever one says first, and whatever one says after seeing
the first outcome of the pair, one is surprised on average. -/
theorem calm_add_calm_le [Finite O] (a b : O) (p qa qb : StdSimplex ℝ O) (hab : a ≠ b) :
    1 / 2 * √(calm a b p qa a) + 1 / 2 * √(calm a b p qb b) ≤ 9 / 10 := by
  classical
  have := Fintype.ofFinite O
  have hsum : ∀ q : StdSimplex ℝ O, q.weights a + q.weights b ≤ 1 := fun q => by
    rw [← q.total_of_fintype]
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
      fun o _ _ => q.weights_nonneg o
    rwa [Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at h2
  -- At best the second forecast is certain of the outcome that it has just seen.
  have hone : ∀ (q : StdSimplex ℝ O) (x : O) (s : ℝ), p.weights a ≤ s → p.weights b ≤ s → 0 < s →
      calm a b p q x ≤ 4 * p.weights x * s / (s + 2 * p.weights x) := by
    intro q x s ha hb hs
    have u0 := p.weights_nonneg x
    have v0 := q.weights_nonneg x
    have v1 := q.weights_apply_le_one x
    have hE : equals a b p q ≤ s := by
      unfold equals
      nlinarith [hsum q, mul_le_mul_of_nonneg_right ha (q.weights_nonneg a),
        mul_le_mul_of_nonneg_right hb (q.weights_nonneg b)]
    have hE0 := equals_nonneg a b p q
    have huv : p.weights x * q.weights x ≤ p.weights x := mul_le_of_le_one_right u0 v1
    have huv0 := mul_nonneg u0 v0
    unfold calm
    generalize equals a b p q = E at *
    generalize p.weights x * q.weights x = c at *
    generalize p.weights x = u at *
    rcases (show 0 ≤ E + 2 * c by linarith).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      positivity
    · rw [div_le_div_iff₀ h0 (by linarith)]
      have h1 : 0 ≤ E * s * (u - c) := by
        have : 0 ≤ u - c := by linarith
        positivity
      have h2 : 0 ≤ c * u * (s - E) := by
        have : 0 ≤ s - E := by linarith
        positivity
      nlinarith
  have hpab := hsum p
  have pa := p.weights_nonneg a
  have pb := p.weights_nonneg b
  -- Both surprises together, if `s` is the larger chance.
  have hnum : ∀ s r : ℝ, 0 < s → 0 ≤ r → r ≤ s → s + r ≤ 1 →
      4 * s * s / (s + 2 * s) + 4 * r * s / (s + 2 * r) ≤ 2 * (9 / 10) ^ 2 := by
    intro s r hs hr hrs hsr
    have h1 : 4 * s * s / (s + 2 * s) = 4 * s / 3 := by field_simp; ring
    have h2 : 4 * r * s / (s + 2 * r) ≤ 4 * (1 - s) * s / (2 - s) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have h3 : 0 ≤ s * s * (1 - s - r) := by
        have : 0 ≤ 1 - s - r := by linarith
        positivity
      nlinarith
    have h4 : 4 * (1 - s) * s / (2 - s) ≤ 2 * (9 / 10) ^ 2 - 4 * s / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg (s - 777 / 1000)]
    linarith
  have hkey : calm a b p qa a + calm a b p qb b ≤ 2 * (9 / 10) ^ 2 := by
    rcases le_total (p.weights b) (p.weights a) with h | h
    · rcases pa.eq_or_lt with h0 | h0
      · have h1 : p.weights b = 0 := by linarith
        simp only [calm, ← h0, h1, zero_mul, mul_zero, zero_div]
        norm_num
      · exact (add_le_add (hone qa a _ le_rfl h h0) (hone qb b _ le_rfl h h0)).trans
          (hnum _ _ h0 pb h hpab)
    · rcases pb.eq_or_lt with h0 | h0
      · have h1 : p.weights a = 0 := by linarith
        simp only [calm, ← h0, h1, zero_mul, mul_zero, zero_div]
        norm_num
      · refine (add_le_add (hone qa a _ h le_rfl h0) (hone qb b _ h le_rfl h0)).trans ?_
        rw [add_comm]
        exact hnum _ _ h0 pa h (by linarith)
  have ca := calm_nonneg a b p qa a
  have cb := calm_nonneg a b p qb b
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  nlinarith [Real.sq_sqrt ca, Real.sq_sqrt cb, sq_nonneg (√(calm a b p qa a) - √(calm a b p qb b))]

open Classical in
theorem sum_pairs {a b : O} (hab : a ≠ b) (g : O → O → ℝ) :
    ∑ x, ∑ y, (if x = a ∧ y = a ∨ x = b ∧ y = b then g x y else 0) = g a a + g b b := by
  have h1 : ∀ x y, (if x = a ∧ y = a ∨ x = b ∧ y = b then g x y else 0) =
      (if x = a then if y = a then g a a else 0 else 0) +
        if x = b then if y = b then g b b else 0 else 0 := fun x y => by
    by_cases hx : x = a
    · subst hx
      by_cases hy : y = x
      · subst hy; simp [hab]
      · simp [hy, hab]
    · by_cases hx' : x = b
      · subst hx'
        by_cases hy : y = x
        · subst hy; simp [hx]
        · simp [hx, hy]
      · simp [hx, hx']
  simp only [h1, Finset.sum_add_distrib]
  congr 1 <;> simp [Finset.sum_ite_eq']

/-- If worlds can go over into each other, one can draw how they go on. -/
theorem exists_glue_blend {𝒲 : Set (World O)}
    (hglue : ∀ W ∈ 𝒲, ∀ V ∈ 𝒲, ∀ n, glue n W V ∈ 𝒲) (M m : StdSimplex ℝ 𝒲) (n : ℕ) :
    ∃ M' : StdSimplex ℝ 𝒲, ∀ h g, h.length = n →
      chance (learner (fun W : 𝒲 => W.1) M') (g ++ h) =
        chance (learner (fun W : 𝒲 => W.1) M) h * chance (learner (fun W : 𝒲 => W.1) m) g := by
  refine ⟨(M.map fun W => m.map fun V => ⟨glue n W.1 V.1, hglue W.1 W.2 V.1 V.2 n⟩).join,
    fun h g hh => ?_⟩
  rw [chance_learner, chance_learner, chance_learner, believed, believed, believed,
    expected_join, expected_map]
  simp only [expected_map, chance_glue _ _ hh, expected_mul]
  simp only [mul_comm _ (expected m _), expected_mul]

open Classical in
/-- The blend for the test: each pair is drawn anew, and is `a, a` or `b, b`. -/
theorem exists_pairs_blend {a b : O} (hab : a ≠ b) (k : ℕ) :
    ∃ M : StdSimplex ℝ (NotResponding (univ : Set (StdSimplex ℝ O))), ∀ h, h.length = 2 * k →
      chance (learner (fun W : NotResponding (univ : Set (StdSimplex ℝ O)) => W.1) M) h =
        if Pairs a b h then (1 / 2) ^ k else 0 := by
  let A : NotResponding (univ : Set (StdSimplex ℝ O)) :=
    ⟨_, const_mem_notResponding (mem_univ (.single a))⟩
  let B : NotResponding (univ : Set (StdSimplex ℝ O)) :=
    ⟨_, const_mem_notResponding (mem_univ (.single b))⟩
  obtain ⟨m, hm⟩ := exists_mix (.single A) (.single B) (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  induction k with
  | zero =>
    refine ⟨m, fun h hh => ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp hh
    simp [chance, Pairs]
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨M', hM'⟩ := exists_glue_blend (fun W hW V hV n =>
      glue_mem_notResponding (K := (univ : Set (StdSimplex ℝ O))) hW hV n) M m (2 * k)
    refine ⟨M', fun h hh => ?_⟩
    match h, hh with
    | y :: x :: h, hh =>
      have h1 : h.length = 2 * k := by simp only [List.length_cons] at hh; omega
      have h2 := hM' h [y, x] h1
      simp only [List.cons_append, List.nil_append] at h2
      rw [h2, hM h h1, chance_learner, believed, hm, expected_single, expected_single]
      simp only [A, B, chance, single_apply', one_mul, Pairs, eq_comm (a := a), eq_comm (a := b)]
      by_cases h3 : Pairs a b h
      · by_cases hx : x = a
        · subst hx
          by_cases hy : y = x
          · subst hy; simp [h3, hab]; ring
          · simp [hy, hab]
        · by_cases hx' : x = b
          · subst hx'
            by_cases hy : y = x
            · subst hy; simp [h3, hx]; ring
            · simp [hx, hy]
          · simp [hx, hx']
      · simp [h3]

open Classical in
/-- Those who know a world that does not respond pay a price of at most one. -/
theorem overall_pairs_le {a b : O} (hab : a ≠ b) {W : World O}
    (hW : W ∈ NotResponding (univ : Set (StdSimplex ℝ O))) {l : ℝ} (hl : 0 < l) (k : ℕ) :
    (overall (2 * k) fun h => chance W h *
      if Pairs a b h ∧ l * calmness a b (told W h) ≤ 1 then 1 else 0) ≤ 1 / l := by
  have htotal : ∀ k,
      (overall (2 * k) fun h => if Pairs a b h then toll a b W h else 0) ≤ 1 := fun k => by
    induction k with
    | zero => simp [overall, Pairs, toll]
    | succ k ih =>
      refine le_trans ?_ ih
      change overall (2 * k + 1 + 1) _ ≤ _
      rw [overall, overall]
      refine overall_mono fun h hh => ?_
      have h1 : ∀ x y, (if Pairs a b (y :: x :: h) then toll a b W (y :: x :: h) else 0) =
          if x = a ∧ y = a ∨ x = b ∧ y = b then
            if Pairs a b h then toll a b W h * share a b (W h) (W (x :: h)) x else 0 else 0 :=
          fun x y => by
        rw [toll, Pairs]
        convert ite_both (x = a ∧ y = a ∨ x = b ∧ y = b) (Pairs a b h) _
      simp only [h1]
      rw [sum_pairs hab fun x _ =>
        if Pairs a b h then toll a b W h * share a b (W h) (W (x :: h)) x else 0]
      split_ifs with h2
      · rw [hW.2 (b :: h) (a :: h) rfl, ← mul_add]
        exact mul_le_of_le_one_right (toll_nonneg a b W h) (share_add_share_le a b _ _)
      · simp
  refine le_trans ?_ (mul_le_of_le_one_right (one_div_nonneg.mpr hl.le) (htotal k))
  rw [← overall_mul_left]
  refine overall_mono fun h _ => ?_
  have h1 := toll_nonneg a b W h
  have h2 := chance_of_pairs a b W h
  by_cases h3 : Pairs a b h
  · simp only [h3, true_and, ite_true]
    split_ifs with h4
    · rw [mul_one, h2 h3]
      refine mul_le_mul_of_nonneg_right ?_ h1
      rw [le_div_iff₀ hl]
      linarith
    · rw [mul_zero]
      positivity
  · simp [h3]

open Classical in
/-- Those who do not know the world are surprised again and again. -/
theorem overall_calmness_le {a b : O} (hab : a ≠ b) (Q : World O) (k : ℕ) :
    (overall (2 * k) fun h => (if Pairs a b h then (1 / 2 : ℝ) ^ k else 0) *
      √(calmness a b (told Q h))) ≤ (9 / 10) ^ k := by
  induction k with
  | zero => simp [overall, Pairs, told, calmness]
  | succ k ih =>
    change overall (2 * k + 1 + 1) _ ≤ _
    rw [overall, overall, show (9 / 10 : ℝ) ^ (k + 1) = (9 / 10) ^ k * (9 / 10) from pow_succ _ _]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 9 / 10))
    rw [← overall_mul_right]
    refine overall_mono fun h _ => ?_
    have h1 : ∀ x y, (if Pairs a b (y :: x :: h) then (1 / 2 : ℝ) ^ (k + 1) else 0) *
        √(calmness a b (told Q (y :: x :: h))) = if x = a ∧ y = a ∨ x = b ∧ y = b then
          (if Pairs a b h then (1 / 2 : ℝ) ^ k else 0) * √(calmness a b (told Q h)) *
            (1 / 2 * √(calm a b (Q h) (Q (x :: h)) x)) else 0 := fun x y => by
      rw [told, told, calmness, Real.sqrt_mul (calmness_nonneg _ _ _), Pairs]
      split_ifs <;> first | (exfalso; tauto) | ring
    simp only [h1]
    rw [sum_pairs hab fun x _ => (if Pairs a b h then (1 / 2 : ℝ) ^ k else 0) *
      √(calmness a b (told Q h)) * (1 / 2 * √(calm a b (Q h) (Q (x :: h)) x)), ← mul_add]
    refine mul_le_mul_of_nonneg_left (calm_add_calm_le a b _ _ _ hab) ?_
    have : (0 : ℝ) ≤ if Pairs a b h then (1 / 2 : ℝ) ^ k else 0 := by split_ifs <;> positivity
    positivity

omit [Fintype O] in
open Classical in
/-- **Daily Forecasts of a Changing World**: let the chances change from round to round in any way,
but without responding to what happened. Then some test of `2 k` daily forecasts accuses those who
know the chances with a chance of at most `1 / l`, and those who do not, whatever they say and
however they use what has happened so far, with a chance of at least `1 - √l * (9 / 10) ^ k` in some
such world. -/
theorem change_shows_round_by_round [Finite O] {a b : O} (hab : a ≠ b) (k : ℕ) {l : ℝ}
    (hl : 0 < l) :
    ∃ F : Record O → ℝ, (∀ r, 0 ≤ F r ∧ F r ≤ 1) ∧
      (∀ W ∈ NotResponding (univ : Set (StdSimplex ℝ O)), honest W F (2 * k) [] ≤ 1 / l) ∧
        ∀ say, ∃ W ∈ NotResponding (univ : Set (StdSimplex ℝ O)),
          1 - √l * (9 / 10) ^ k ≤ met W say F (2 * k) [] := by
  have := Fintype.ofFinite O
  let F : Record O → ℝ := fun r =>
    if Pairs a b (r.map Prod.snd) ∧ l * calmness a b r ≤ 1 then 1 else 0
  refine ⟨F, fun r => ?_, fun W hW => ?_, fun say => ?_⟩
  · simp only [F]
    split_ifs <;> norm_num
  · rw [honest_eq]
    simp only [F, map_snd_told]
    exact overall_pairs_le hab hW hl k
  · obtain ⟨M, hM⟩ := exists_pairs_blend hab k
    obtain ⟨W, hW, h1⟩ := exists_met M say F (2 * k)
    refine ⟨W, hW, le_trans ?_ h1⟩
    set B := learner (fun W : NotResponding (univ : Set (StdSimplex ℝ O)) => W.1) M
    obtain ⟨Q, hQ⟩ := exists_told B say F (2 * k)
    refine le_trans ?_ hQ
    have h2 := mul_le_mul_of_nonneg_left (overall_calmness_le hab Q k) (Real.sqrt_nonneg l)
    rw [← overall_mul_left] at h2
    have h3 : overall (2 * k) (chance B) ≤ overall (2 * k) fun h => chance B h * F (told Q h) +
        √l * ((if Pairs a b h then (1 / 2 : ℝ) ^ k else 0) * √(calmness a b (told Q h))) :=
      overall_mono fun h hh => by
        rw [hM h hh]
        simp only [F, map_snd_told]
        by_cases h4 : Pairs a b h
        · simp only [h4, true_and, ite_true]
          split_ifs with h5
          · rw [mul_one]
            exact le_add_of_nonneg_right (by positivity)
          · rw [mul_zero, zero_add]
            have h6 : 1 ≤ √l * √(calmness a b (told Q h)) := by
              rw [← Real.sqrt_mul hl.le]
              exact Real.one_le_sqrt.mpr (not_le.mp h5).le
            have h7 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
            calc (1 / 2 : ℝ) ^ k = (1 / 2) ^ k * 1 := (mul_one _).symm
              _ ≤ (1 / 2) ^ k * (√l * √(calmness a b (told Q h))) :=
                  mul_le_mul_of_nonneg_left h6 h7
              _ = _ := by ring
        · simp [h4]
    rw [overall_chance, overall_add] at h3
    linarith

end Pairs

end Rati.Market
