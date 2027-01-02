/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.ChangingWorlds

/-!
# Round by Round

In `ChangingWorlds.lean` and `SlowWorlds.lean` somebody claims to know the world, and says right at
the start how it will go on after every possible past. Nobody does this. A forecaster says each day
what the chances for tomorrow are. This is less to hold them to, and somebody who does not know the
world may use what has happened so far to choose what to say. Is it still possible to tell?

Yes, always, and for every family of worlds in the same way. The test compares the forecasts with
those of an **outsider**, who knows only what such worlds are like in general and learns from what
happens: the blend of worlds that is farthest from all of them.

* **`round_by_round`**: the forecaster has to make what happened `l` times as likely as the outsider
  did, at some time. Whoever does not know the world, and does whatever they like, gets so far with
  a chance of at most `1 / l` on average over the worlds of the blend. Whoever knows it misses this
  with a chance of at most `√l * a`, if the blend is at most `a` alike to every world.
* **`daily_iff`**: so for records of any given length, daily forecasts show something if and only if
  whole theories do. It is never necessary to ask for a theory. It may be better, but the loss is
  limited (`daily_at_least`).
* **`doubt_shows`** is another test, and works also if the record shows little. One begins with some
  doubt whether the forecaster knows more than the outsider, and changes it by Bayes' rule. Nobody
  who does not know the world can lower this doubt on average (`doubt_stays`).
* **`a_hair_ahead`**: it is not enough to ask who was ahead. Somebody who knows nothing can nearly
  always be a little ahead of the outsider. They say that the least likely thing will not happen.
* **`exists_say`**: for somebody who knows nothing it is the same to draw a whole plan at the start
  or to draw every day what to say.

## What is not covered

A record has an end here. For records without an end the answer is different: if all worlds are
possible, daily forecasts can always be faked (Shmaya, *Many inspections are manipulable*, 2008),
and whole theories cannot (Olszewski and Sandroni, *A nonmanipulable test*, 2009). One has to know
the outsider, and they may be hard to compute. And those who do not know the world are accused in
some of the worlds of the blend, not in every world: their guess may be right.

## What was known

That nobody can expect to multiply their wealth in a fair game by `l` with a chance above `1 / l` is
due to Markov and Ville, and is the base of testing by betting (Shafer, Vovk). Foster, Stine and
Young (*A Markov test for alpha*, 2011) use it to test whether fund managers beat the market, and
show how one can look good without it, by hiding a small chance of a large loss. Stewart
(*Nonmanipulable Bayesian testing*, 2009) compares daily forecasts with those of a tester who
learns, for records without an end, and asks for success in most worlds only.

The main point is stated by Pomatto (*Testable forecasts*, 2021, section 5.1): for records of a
given length it is no loss to ask for daily forecasts only. His test passes those who make what
happened more likely than a blend does. But it also asks whether their theory is a possible world,
and daily forecasts do not show this. Without this question one can pass as in `a_hair_ahead`. With
a lead instead of it his claim holds, but with other constants, and this is what is proved here. We
have not seen `daily_iff` for small differences.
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

open Classical in
/-- **A Plan or a Lot Every Day**: whoever draws at the start by lot what to say after every past,
may as well draw every day what to say. In every world this comes to the same. -/
theorem exists_say (κ : StdSimplex ℝ (World O)) :
    ∃ say, ∀ (W : World O) (F : Record O → ℝ) (n : ℕ), met W say F n [] =
      expected κ fun Q => overall n fun h => chance W h * F (told Q h) := by
  -- Draw among the plans that would have led to the same record.
  let fit : Record O → World O → ℝ := fun r Q => if told Q (r.map Prod.snd) = r then 1 else 0
  have hfit : ∀ r Q, 0 ≤ fit r Q := fun r Q => by simp only [fit]; split_ifs <;> norm_num
  choose π hπ using fun r => exists_reweigh κ (hfit r)
  let say : Record O → StdSimplex ℝ (StdSimplex ℝ O) := fun r =>
    (π r).map fun Q => Q (r.map Prod.snd)
  have hsplit : ∀ (g : World O → StdSimplex ℝ O) (u : World O → ℝ), expected κ u =
      ∑ p ∈ κ.weights.support.image g, expected κ fun Q => if g Q = p then u Q else 0 :=
    fun g u => by
      rw [← expected_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      change κ.weights Q * u Q = κ.weights Q * ∑ p ∈ _, if g Q = p then u Q else 0
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem g hQ)]
  have key : ∀ (W : World O) (F : Record O → ℝ) (n : ℕ) (r : Record O),
      expected κ (fit r) * met W say F n r = expected κ fun Q => fit r Q *
        overall n fun g => chance (remains W (r.map Prod.snd)) g *
          F (told Q (g ++ r.map Prod.snd)) := fun W F n => by
    induction n with
    | zero =>
      intro r
      rw [met, mul_comm, ← expected_mul]
      congr 1
      refine funext fun Q => ?_
      simp only [overall, chance, one_mul, List.nil_append, fit]
      split_ifs with h1
      · rw [h1, mul_comm]
      · simp
    | succ n ih =>
      intro r
      set h := r.map Prod.snd with hh
      rw [met, expected_map, hπ]
      change (expected κ fun Q => fit r Q *
        expected (W h) fun o => met W say F n ((Q h, o) :: r)) = _
      have h1 : ∀ Q : World O, fit r Q * (expected (W h) fun o => met W say F n ((Q h, o) :: r)) =
          ∑ o, (W h).weights o * (fit r Q * met W say F n ((Q h, o) :: r)) := fun Q => by
        rw [expected_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by ring
      have h2 : ∀ Q : World O, (fit r Q * overall (n + 1) fun g =>
          chance (remains W h) g * F (told Q (g ++ h))) = ∑ o, (W h).weights o * (fit r Q *
            overall n fun g => chance (remains W (o :: h)) g * F (told Q (g ++ o :: h))) :=
        fun Q => by
          rw [← step_told, expected_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ => by ring
      simp only [h1, h2]
      rw [expected_sum, expected_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [expected_mul, expected_mul]
      congr 1
      rw [hsplit fun Q => Q h, hsplit fun Q => Q h]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h3 : ∀ Q : World O, fit ((p, o) :: r) Q = if Q h = p then fit r Q else 0 := fun Q => by
        have h4 : told Q (((p, o) :: r).map Prod.snd) = (p, o) :: r ↔
            Q h = p ∧ told Q h = r := by
          rw [List.map_cons, told, List.cons.injEq, Prod.mk.injEq]
          simp [hh]
        simp only [fit, h4, ite_and, ← hh]
      have h5 := ih ((p, o) :: r)
      rw [mul_comm, ← expected_mul] at h5
      simp only [h3, List.map_cons, ← hh] at h5
      refine Eq.trans ?_ (h5.trans ?_) <;> congr 1 <;> refine funext fun Q => ?_
      · split_ifs with h6
        · rw [h6, mul_comm]
        · rw [mul_zero]
      · split_ifs <;> simp
  refine ⟨say, fun W F n => ?_⟩
  have h1 := key W F n []
  have h2 : remains W [] = W := funext fun g => by rw [remains, List.append_nil]
  have h3 : fit [] = fun _ => 1 := funext fun Q => by simp [fit, told]
  simpa only [h3, expected_const, one_mul, List.map_nil, h2, List.append_nil] using h1

end Along

/-! ## §2. To be ahead of an outsider -/

section Outsider

variable {O : Type*}

/-- At some time what was said had made `l` times as likely what happened as the outsider `B`. (If
nobody thought it possible, this does not count.) -/
def Ahead (l : ℝ) (B : World O) : Record O → Prop
  | [] => l ≤ 1
  | x :: r => Ahead l B r ∨
      (0 < claimed (x :: r) ∧ l * chance B ((x :: r).map Prod.snd) ≤ claimed (x :: r))

open Classical in
/-- The test: one is accused if one was never ahead of the outsider by the factor `l`. -/
noncomputable def unproven (l : ℝ) (B : World O) (r : Record O) : ℝ := if Ahead l B r then 0 else 1

theorem unproven_mem (l : ℝ) (B : World O) (r : Record O) :
    0 ≤ unproven l B r ∧ unproven l B r ≤ 1 := by
  unfold unproven
  split_ifs <;> norm_num

theorem ahead_cons {l : ℝ} {B Q : World O} {o : O} {h : List O} : Ahead l B (told Q (o :: h)) ↔
    Ahead l B (told Q h) ∨ (0 < chance Q (o :: h) ∧ l * chance B (o :: h) ≤ chance Q (o :: h)) := by
  have h1 : Ahead l B (told Q (o :: h)) ↔ Ahead l B (told Q h) ∨ (0 < claimed (told Q (o :: h)) ∧
    l * chance B ((told Q (o :: h)).map Prod.snd) ≤ claimed (told Q (o :: h))) := Iff.rfl
  rw [h1, claimed_told, map_snd_told]

theorem le_of_not_ahead {l : ℝ} (hl : 0 < l) {B Q : World O} : ∀ {h : List O},
    ¬ Ahead l B (told Q h) → chance Q h ≤ l * chance B h
  | [], hh => by simpa [chance] using (not_le.mp hh).le
  | o :: h, hh => by
    rw [ahead_cons, not_or, not_and, not_le] at hh
    rcases (chance_nonneg Q (o :: h)).eq_or_lt with h1 | h1
    · rw [← h1]
      exact mul_nonneg hl.le (chance_nonneg B _)
    · exact (hh.2 h1).le

variable [Fintype O]

open Classical in
/-- **Nobody Gets Far Ahead by Luck**: whatever somebody says, if the outsider is right about the
chances, they are ever ahead by the factor `l` with a chance of at most `1 / l`. -/
theorem overall_ahead_le {l : ℝ} (hl : 0 < l) (B Q : World O) (n : ℕ) :
    (overall n fun h => chance B h * if Ahead l B (told Q h) then 1 else 0) ≤ 1 / l := by
  -- Those who are ahead stop, and keep what the outsider thinks of it.
  have key : (overall n fun h =>
      if Ahead l B (told Q h) then chance B h else chance Q h / l) ≤ 1 / l := by
    induction n with
    | zero =>
      simp only [overall, told, Ahead, chance]
      split_ifs with h1
      · rwa [le_div_iff₀ hl, one_mul]
      · exact le_rfl
    | succ n ih =>
      refine le_trans (overall_mono (n := n) fun h _ => ?_) ih
      by_cases h1 : Ahead l B (told Q h)
      · simp only [ahead_cons, h1, true_or, ite_true, chance]
        rw [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]
      · rw [ite_eq_right h1]
        calc _ ≤ ∑ o, chance Q (o :: h) / l := Finset.sum_le_sum fun o _ => by
              beta_reduce
              split_ifs with h2
              · rw [ahead_cons, or_iff_right h1] at h2
                rw [le_div_iff₀ hl]
                linarith [h2.2]
              · exact le_rfl
          _ = _ := by
              simp only [chance]
              rw [← Finset.sum_div, ← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]
  refine le_trans (overall_mono fun h _ => ?_) key
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]
    exact div_nonneg (chance_nonneg _ _) hl.le

/-- Whoever knows the world is hardly ever accused, if the outsider is far from it. -/
theorem honest_unproven_le {l : ℝ} (hl : 0 < l) (B W : World O) (n : ℕ) :
    honest W (unproven l B) n [] ≤ √l * alike (run B n) (run W n) := by
  rw [honest_eq, alike_run, ← overall_mul_left]
  refine overall_mono fun h _ => ?_
  have hW := chance_nonneg W h
  unfold unproven
  split_ifs with h1
  · rw [mul_zero]
    positivity
  · rw [mul_one]
    calc chance W h = √(chance W h) * √(chance W h) := (Real.mul_self_sqrt hW).symm
      _ ≤ √(l * chance B h) * √(chance W h) := mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (le_of_not_ahead hl h1)) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_mul hl.le, mul_assoc]

omit [Fintype O] in
/-- Whoever does not know the world is nearly always accused, if the outsider is right. -/
theorem le_met_unproven [Finite O] {l : ℝ} (hl : 0 < l) (B : World O)
    (say : Record O → StdSimplex ℝ (StdSimplex ℝ O)) (n : ℕ) :
    1 - 1 / l ≤ met B say (unproven l B) n [] := by
  classical
  have := Fintype.ofFinite O
  obtain ⟨Q, hQ⟩ := exists_told B say (unproven l B) n
  refine le_trans ?_ hQ
  have h1 := overall_ahead_le hl B Q n
  have h2 : overall n (chance B) = overall n fun h => chance B h * unproven l B (told Q h) +
      chance B h * if Ahead l B (told Q h) then 1 else 0 := overall_congr fun h _ => by
    unfold unproven
    split_ifs <;> ring
  rw [overall_chance, overall_add] at h2
  linarith

variable {𝒲 : Set (World O)}

theorem expected_met (M : StdSimplex ℝ 𝒲) (say : Record O → StdSimplex ℝ (StdSimplex ℝ O))
    (F : Record O → ℝ) (n : ℕ) : expected M (fun W => met W.1 say F n []) =
      met (learner (fun W : 𝒲 => W.1) M) say F n [] := by
  have h1 := met_learner (fun W : 𝒲 => W.1) M say F n []
  simpa only [List.map_nil, chance, one_mul] using h1

/-- **Round by Round Is Enough**: let some blend of the worlds be at most `a` alike to every world.
The test asks whether the daily forecasts were ever ahead of the blend by the factor `l`. It accuses
those who know the world with a chance of at most `√l * a`. Whoever does not know it, whatever they
say and however they use what has happened so far, is accused with a chance of at least `1 - 1 / l`,
on average over the worlds of the blend. -/
theorem round_by_round (M : StdSimplex ℝ 𝒲) {n : ℕ} {a l : ℝ} (hl : 0 < l)
    (ha : ∀ W ∈ 𝒲, alike (run (learner (fun W : 𝒲 => W.1) M) n) (run W n) ≤ a) :
    (∀ W ∈ 𝒲, honest W (unproven l (learner (fun W : 𝒲 => W.1) M)) n [] ≤ √l * a) ∧
      ∀ say, 1 - 1 / l ≤
        expected M fun W => met W.1 say (unproven l (learner (fun W : 𝒲 => W.1) M)) n [] :=
  ⟨fun W hW => (honest_unproven_le hl _ W n).trans
    (mul_le_mul_of_nonneg_left (ha W hW) (Real.sqrt_nonneg l)),
    fun say => (le_met_unproven hl _ say n).trans_eq (expected_met M say _ n).symm⟩

open Filter Topology in
/-- **Daily Forecasts Show Everything in the End**, if whole theories do. -/
theorem round_by_round_in_the_end (h𝒲 : 𝒲.Nonempty) (hlim : Tendsto (canShow 𝒲) atTop (𝓝 1))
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
  obtain ⟨h1, h2⟩ := round_by_round (a := √(η ^ 3)) M (n := n) (inv_pos.mpr hη) fun Q hQ =>
    (alike_le _ _).trans (Real.sqrt_le_sqrt (by
      have h4 := hM ⟨Q, hQ⟩
      rw [← run_learner] at h4
      nlinarith))
  refine ⟨_, unproven_mem _ _, fun W hW => (h1 W hW).trans_eq ?_, fun say => ?_⟩
  · rw [← Real.sqrt_mul (inv_nonneg.mpr hη.le), show η⁻¹ * η ^ 3 = η ^ 2 by field_simp,
      Real.sqrt_sq hη.le]
  · obtain ⟨W, hW⟩ := exists_expected_le M fun W => met W.1 say (unproven η⁻¹
      (learner (fun W : 𝒲 => W.1) M)) n []
    refine ⟨W.1, W.2, le_trans ?_ ((h2 say).trans hW)⟩
    rw [one_div, inv_inv]

end Outsider

/-! ## §3. Doubt -/

section Doubt

variable {O : Type*}

/-- What is left of the doubt whether somebody knows more than the outsider `B`, if one began with
`c` to one, and learned by Bayes' rule from what they said and what happened. -/
noncomputable def doubt (c : ℝ) (B : World O) (r : Record O) : ℝ :=
  c * chance B (r.map Prod.snd) / (c * chance B (r.map Prod.snd) + claimed r)

theorem claimed_nonneg : ∀ r : Record O, 0 ≤ claimed r
  | [] => zero_le_one
  | x :: r => mul_nonneg (claimed_nonneg r) (x.1.weights_nonneg x.2)

theorem doubt_mem {c : ℝ} (hc : 0 ≤ c) (B : World O) (r : Record O) :
    0 ≤ doubt c B r ∧ doubt c B r ≤ 1 := by
  have h1 := mul_nonneg hc (chance_nonneg B (r.map Prod.snd))
  have h2 := claimed_nonneg r
  exact ⟨div_nonneg h1 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

variable [Fintype O]

/-- Whoever knows the world lowers the doubt. -/
theorem honest_doubt_le {c : ℝ} (hc : 0 < c) (B W : World O) (n : ℕ) :
    honest W (doubt c B) n [] ≤ √c / 2 * alike (run B n) (run W n) := by
  rw [honest_eq, alike_run, ← overall_mul_left]
  refine overall_mono fun h _ => ?_
  rw [doubt, claimed_told, map_snd_told]
  have hB := chance_nonneg B h
  have hW := chance_nonneg W h
  rcases (show 0 ≤ c * chance B h + chance W h by positivity).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, mul_zero]
    positivity
  · have e1 := Real.sq_sqrt (show 0 ≤ c * chance B h by positivity)
    have e2 := Real.sq_sqrt hW
    have e3 : √c * √(chance B h) = √(c * chance B h) := (Real.sqrt_mul hc.le _).symm
    rw [show √c / 2 * (√(chance B h) * √(chance W h)) =
      √c * √(chance B h) * √(chance W h) / 2 by ring, e3, ← mul_div_assoc, div_le_iff₀ h0]
    set x := √(c * chance B h)
    set y := √(chance W h)
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hy : 0 ≤ y := Real.sqrt_nonneg _
    rw [← e1, ← e2]
    nlinarith [mul_nonneg (mul_nonneg hx hy) (sq_nonneg (x - y))]

omit [Fintype O] in
/-- **Nobody Talks Us Out of a Right Doubt**: if the outsider is right about the chances, then the
doubt does not fall on average, whatever somebody says. -/
theorem doubt_stays [Finite O] {c : ℝ} (hc : 0 < c) (B : World O)
    (say : Record O → StdSimplex ℝ (StdSimplex ℝ O)) (n : ℕ) :
    c / (c + 1) ≤ met B say (doubt c B) n [] := by
  have := Fintype.ofFinite O
  obtain ⟨Q, hQ⟩ := exists_told B say (doubt c B) n
  refine le_trans ?_ hQ
  have h1 : (overall n fun h => c / (c + 1) * chance B h +
      (c / (c + 1) ^ 2 * chance B h + -(c / (c + 1) ^ 2) * chance Q h)) = c / (c + 1) := by
    rw [overall_add, overall_add, overall_mul_left, overall_mul_left, overall_mul_left,
      overall_chance, overall_chance]
    ring
  rw [← h1]
  refine overall_mono fun h _ => ?_
  rw [doubt, claimed_told, map_snd_told]
  have hB := chance_nonneg B h
  have hW := chance_nonneg Q h
  generalize chance B h = x at *
  generalize chance Q h = y at *
  rcases (show 0 ≤ c * x + y by positivity).eq_or_lt with h0 | h0
  · have hx : x = 0 := by
      have : 0 ≤ c * x := by positivity
      have h2 : c * x = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left hc.ne'
    have hy : y = 0 := by rw [hx, mul_zero, zero_add] at h0; exact h0.symm
    simp [hx, hy]
  · rw [← mul_div_assoc, le_div_iff₀ h0, ← sub_nonneg]
    have h2 : x * (c * x) - (c / (c + 1) * x + (c / (c + 1) ^ 2 * x + -(c / (c + 1) ^ 2) * y)) *
        (c * x + y) = c / (c + 1) ^ 2 * (x - y) ^ 2 := by
      field_simp
      ring
    rw [h2]
    positivity

variable {𝒲 : Set (World O)}

/-- **The Doubt as a Test**: let some blend of the worlds be at most `a` alike to every world. Those
who know the world bring the doubt down to `√c / 2 * a` on average. Those who do not know it, leave
it on average where it was. -/
theorem doubt_shows (M : StdSimplex ℝ 𝒲) {n : ℕ} {a c : ℝ} (hc : 0 < c)
    (ha : ∀ W ∈ 𝒲, alike (run (learner (fun W : 𝒲 => W.1) M) n) (run W n) ≤ a) :
    (∀ W ∈ 𝒲, honest W (doubt c (learner (fun W : 𝒲 => W.1) M)) n [] ≤ √c / 2 * a) ∧
      ∀ say, c / (c + 1) ≤
        expected M fun W => met W.1 say (doubt c (learner (fun W : 𝒲 => W.1) M)) n [] :=
  ⟨fun W hW => (honest_doubt_le hc _ W n).trans
    (mul_le_mul_of_nonneg_left (ha W hW) (by positivity)),
    fun say => (doubt_stays hc _ say n).trans_eq (expected_met M say _ n).symm⟩

/-- **How Much Daily Forecasts Show**: if whole theories show more than `d`, then daily forecasts
show at least `d ^ 2 / 2`. -/
theorem daily_at_least {n : ℕ} (h𝒲 : 𝒲.Nonempty) {d : ℝ} (h0 : 0 ≤ d) (hd : d < canShow 𝒲 n) :
    ∃ F : Record O → ℝ, (∀ r, 0 ≤ F r ∧ F r ≤ 1) ∧
      (∀ W ∈ 𝒲, honest W F n [] ≤ 1 / 2 - d ^ 2 / 2) ∧
        ∀ say, ∃ W ∈ 𝒲, 1 / 2 ≤ met W say F n [] := by
  have := h𝒲.to_subtype
  obtain ⟨M, hM⟩ := exists_far hd
  set B := learner (fun W : 𝒲 => W.1) M
  refine ⟨doubt 1 B, doubt_mem zero_le_one _, fun W hW => ?_, fun say => ?_⟩
  · have h1 := hM ⟨W, hW⟩
    rw [← run_learner, apart_run] at h1
    have h2 : (overall n fun h => (1 / 4 + d ^ 2 / 4 - d / 2) * chance W h +
        ((1 / 4 + d ^ 2 / 4 + d / 2) * chance B h + -d * max (chance B h - chance W h) 0)) ≤
          1 / 2 - d ^ 2 / 2 := by
      rw [overall_add, overall_add, overall_mul_left, overall_mul_left, overall_mul_left,
        overall_chance, overall_chance]
      nlinarith
    rw [honest_eq]
    refine (overall_mono fun h _ => ?_).trans h2
    rw [doubt, claimed_told, map_snd_told, one_mul]
    have hB := chance_nonneg B h
    have hW := chance_nonneg W h
    generalize chance B h = x at *
    generalize chance W h = y at *
    rcases (add_nonneg hB hW).eq_or_lt with h3 | h3
    · have hx : x = 0 := by linarith
      have hy : y = 0 := by linarith
      simp [hx, hy]
    · rw [← mul_div_assoc, div_le_iff₀ h3]
      rcases le_total x y with h4 | h4
      · rw [max_eq_right (by linarith)]
        nlinarith [sq_nonneg (y - x - d * (x + y))]
      · rw [max_eq_left (by linarith)]
        nlinarith [sq_nonneg (x - y - d * (x + y))]
  · obtain ⟨W, hW⟩ := exists_expected_le M fun W => met W.1 say (doubt 1 B) n []
    refine ⟨W.1, W.2, le_trans ?_ ((doubt_stays one_pos B say n).trans
      ((expected_met M say _ n).symm.trans_le hW))⟩
    norm_num

/-- **Daily Forecasts Show No More Than Theories**: if a test of daily forecasts costs those who
know the world at most `α`, then somebody who does not know it can keep the cost at `α` and what
whole theories show. Everything is up to any `ε`. -/
theorem daily_at_most {n : ℕ} (h𝒲 : 𝒲.Nonempty) {F : Record O → ℝ}
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) {α : ℝ} (hα : ∀ W ∈ 𝒲, honest W F n [] ≤ α) {ε : ℝ}
    (hε : 0 < ε) : ∃ say, ∀ W ∈ 𝒲, met W say F n [] ≤ α + canShow 𝒲 n + ε := by
  have := h𝒲.to_subtype
  have havg : ∀ (W : World O) (f : List O → ℝ),
      expected (run W n) (fun v => f v.1) = overall n fun h => chance W h * f h := fun W f =>
    (expected_eq_sum _ _).trans (sum_vector n fun h => chance W h * f h)
  have hfair : FairTest (fun W : 𝒲 => run W.1 n) fun W v => F (told W.1 v.1) - α :=
    ⟨fun W v v' => by linarith [(hF (told W.1 v.1)).2, (hF (told W.1 v'.1)).1], fun W => by
      rw [expected_sub, expected_const, havg W.1 fun h => F (told W.1 h), ← honest_eq]
      linarith [hα W.1 W.2]⟩
  obtain ⟨μ, hμ⟩ := (margin_is_exact (fun W : 𝒲 => run W.1 n) hε).1 _ hfair
  obtain ⟨say, hsay⟩ := exists_say (μ.map fun W : 𝒲 => W.1)
  refine ⟨say, fun W hW => ?_⟩
  have h1 := hμ ⟨W, hW⟩
  rw [hsay, expected_map]
  rw [expected_comm] at h1
  simp only [expected_sub, expected_const] at h1
  have h2 : (expected μ fun Q => expected (run W n) fun v => F (told Q.1 v.1)) =
      expected μ fun Q => overall n fun h => chance W h * F (told Q.1 h) :=
    congrArg _ (funext fun Q => havg W fun h => F (told Q.1 h))
  rw [h2] at h1
  change _ ≤ α + margin (fun W : 𝒲 => run W.1 n) + ε
  linarith

/-- **Theories Are Never Needed**: for records of a given length, some test of daily forecasts can
tell those who know the world from those who do not, if and only if some test of whole theories
can. -/
theorem daily_iff {n : ℕ} (h𝒲 : 𝒲.Nonempty) :
    0 < canShow 𝒲 n ↔ ∃ (F : Record O → ℝ) (α β : ℝ), (∀ r, 0 ≤ F r ∧ F r ≤ 1) ∧ α < β ∧
      (∀ W ∈ 𝒲, honest W F n [] ≤ α) ∧ ∀ say, ∃ W ∈ 𝒲, β ≤ met W say F n [] := by
  constructor
  · intro h
    obtain ⟨F, h1, h2, h3⟩ := daily_at_least h𝒲 (half_pos h).le (half_lt_self h)
    exact ⟨F, _, _, h1, by nlinarith, h2, h3⟩
  · rintro ⟨F, α, β, h1, h2, h3, h4⟩
    refine (canShow_nonneg h𝒲 n).lt_of_ne' fun h0 => ?_
    obtain ⟨say, h5⟩ := daily_at_most h𝒲 h1 h3 (ε := (β - α) / 2) (by linarith)
    obtain ⟨W, hW, h6⟩ := h4 say
    linarith [h5 W hW]

end Doubt

/-! ## §4. A hair ahead -/

section Hair

variable {O : Type*}

/-- What happens for certain if in round `i` comes `f i`. -/
def trail (f : ℕ → O) : ℕ → List O
  | 0 => []
  | n + 1 => f n :: trail f n

theorem length_trail (f : ℕ → O) : ∀ n, (trail f n).length = n
  | 0 => rfl
  | n + 1 => by rw [trail, List.length_cons, length_trail f n]

theorem trail_congr {f g : ℕ → O} : ∀ n, (∀ i < n, f i = g i) → trail f n = trail g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [trail, trail, h n n.lt_succ_self, trail_congr n fun i hi => h i (by omega)]

theorem exists_trail [Nonempty O] : ∀ h : List O, ∃ f : ℕ → O, trail f h.length = h
  | [] => ⟨fun _ => Classical.arbitrary O, rfl⟩
  | o :: h => by
    obtain ⟨f, hf⟩ := exists_trail h
    refine ⟨fun i => if i = h.length then o else f i, ?_⟩
    rw [List.length_cons, trail, ite_eq_left rfl,
      trail_congr h.length fun i hi => ite_eq_right hi.ne, hf]

/-- The world in which comes for certain what `f` says. -/
noncomputable def certain (f : ℕ → O) : World O := fun h => .single (f h.length)

open Classical in
theorem chance_certain (f : ℕ → O) : ∀ h : List O,
    chance (certain f) h = if h = trail f h.length then 1 else 0
  | [] => by simp [chance, trail]
  | o :: h => by
    have h1 : (StdSimplex.single (R := ℝ) (f h.length)).weights o =
        if f h.length = o then 1 else 0 := Finsupp.single_apply
    have h2 : o :: h = trail f (o :: h).length ↔ h = trail f h.length ∧ f h.length = o := by
      rw [List.length_cons, trail, List.cons.injEq, and_comm, eq_comm (a := o)]
    rw [chance, chance_certain f h, certain, h1, if_congr h2 rfl rfl, ite_and, ite_mul, one_mul,
      zero_mul]

variable [Fintype O]

/-- Whatever chances one gives to what may happen in `n` rounds, there is such a world. It is even a
blend of worlds in which everything is certain. -/
theorem exists_world [Nonempty O] {n : ℕ} (γ : StdSimplex ℝ (List.Vector O n)) :
    ∃ W : World O, run W n = γ := by
  classical
  choose f hf using exists_trail (O := O)
  refine ⟨learner (fun v : List.Vector O n => certain (f v.1)) γ, StdSimplex.ext
    (Finsupp.ext fun v => ?_)⟩
  rw [run_apply, chance_learner, believed, expected_eq_sum, Finset.sum_eq_single v]
  · have h1 := hf v.1
    rw [chance_certain, ite_eq_left h1.symm, mul_one]
  · intro w _ hw
    have h1 : v.1 ≠ trail (f w.1) v.1.length := fun h => hw (Subtype.ext (by
      have h2 := hf w.1
      have h3 : w.1.length = v.1.length := w.2.trans v.2.symm
      rw [h3, ← h] at h2
      exact h2.symm))
    rw [chance_certain, ite_eq_right h1, mul_zero]
  · exact fun h => absurd (Finset.mem_univ v) h

open Classical in
/-- **It Is Easy to Be a Hair Ahead**: let `h₀` be something that may happen in `n` rounds, but does
not have to. Then somebody who knows only what the outsider knows makes more likely than the
outsider whatever happens, except if `h₀` does. They bet a little on everything else. So to be ahead
shows nothing, if `h₀` is unlikely. -/
theorem a_hair_ahead (B : World O) {n : ℕ} {h₀ : List O} (hn : h₀.length = n)
    (h0 : 0 < chance B h₀) (h1 : chance B h₀ < 1) :
    ∃ Q : World O, 1 - chance B h₀ ≤
      overall n fun h => chance B h * if chance B h < claimed (told Q h) then 1 else 0 := by
  have : Nonempty O := (B []).nonempty
  set v₀ : List.Vector O n := ⟨h₀, hn⟩
  set β := chance B h₀ with hβ
  have hsingle : ∑ v, (if v = v₀ then (run B n).weights v else 0) = β := by
    rw [Finset.sum_ite_eq' , ite_eq_left (Finset.mem_univ _)]
    rfl
  obtain ⟨γ, hγ⟩ := exists_reweigh (run B n) (c := fun v => if v = v₀ then 0 else 1)
    fun v => by split_ifs <;> norm_num
  have hc : expected (run B n) (fun v => if v = v₀ then (0 : ℝ) else 1) = 1 - β := by
    rw [expected_eq_sum, ← hsingle, ← (run B n).total_of_fintype, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  obtain ⟨Q, hQ⟩ := exists_world γ
  have hγv : ∀ v ≠ v₀, (1 - β) * γ.weights v = (run B n).weights v := fun v hv => by
    have h2 := hγ fun w => if w = v then 1 else 0
    rw [hc, expected_eq_sum, expected_eq_sum] at h2
    simpa [Finset.sum_ite_eq', hv] using h2
  refine ⟨Q, ?_⟩
  simp only [claimed_told]
  rw [← sum_vector n fun h => chance B h * if chance B h < chance Q h then 1 else 0, ← hc,
    expected_eq_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  change chance B v.1 * _ ≤ _
  have h3 := chance_nonneg B v.1
  by_cases hv : v = v₀
  · rw [ite_eq_left hv, mul_zero]
    split_ifs <;> simp [h3]
  · rw [ite_eq_right hv, mul_one]
    rcases h3.eq_or_lt with h4 | h4
    · rw [← h4, zero_mul]
    · have h5 : (1 - β) * chance Q v.1 = chance B v.1 := by
        have h6 := hγv v hv
        rw [← hQ] at h6
        exact h6
      have h6 : chance B v.1 < chance Q v.1 := by
        have h7 : 0 < chance Q v.1 := by
          by_contra! h8
          nlinarith
        nlinarith
      rw [ite_eq_left h6, mul_one]

end Hair

end Rati.Market
