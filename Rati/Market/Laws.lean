/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Experiment
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# What a Law Forbids, and What Is Missing

A law says which tables are possible, where a table says for each setting what would come out. In
each round one picks a setting and sees one entry. How fast can one refute a law in this way? This
depends on how much it leaves open, and one can say it before any experiment.

* **`law_test`**: a bet that wins nothing on average, whichever table the law allows, is a fair test
  of this law.
* **`price_of_a_law`**: some settings are free if the law allows everything there. If each setting
  is in a random free part with a chance of `1 / ρ`, then no judge can win more than the factor `ρ`
  in a round, in any world, however wrong the law is there. So a law can be tested as well as it
  ties many settings by few free numbers.
* **`never_refuted`**: a law that leaves all settings free together cannot be refuted at all.
* **`one_equation`**, **`equation_bet`**: an equation between `m` settings has the price
  `m / (m - 1)`, and a simple bet reaches it. "These two quantities do not act together" is an
  equation between the four corners of a square, so `10` bits need at least 25 rounds.
* **`nearly_true`**, **`exact_charge`**: with one's own noise one can test if a claim is right up to
  a tolerance, and each bet has to pay only for what an error within the tolerance could win.

Then a law fails that should hold, such as one that only says that units do not matter. What is
missing?

* **`completed_explains`**, **`Explains.tells`**: something hidden always explains this, and there
  is a least such thing. Its states are all changes, up to those that still make no difference.
* **`one_constant_iff`**: one hidden constant with given units is enough exactly if all changes that
  leave it alone make no difference.
* **`one_constant_always_fits`**: no finite list of refuted changes shows that two constants are
  missing. One always has enough, with odd units.

## Background

That a law says something only so far as it forbids something is Popper's. The largest number of
settings per free number is a covering number of a matroid if the law is linear (Edmonds). To
restore a broken symmetry by something that changes with it is a common trick in physics (spurions),
and `completed` is an induced action. That units can show a hidden quantity is known from
dimensional analysis.

## What is not covered

`price_of_a_law` has a converse for a generic world without noise, by the minimax theorem. Here it
is only proved for one equation. `Free` is about outcomes that take finitely many values.
-/

namespace Rati.Market.Experiment

open Finset
open scoped BigOperators

/-! ## §1. What a law forbids -/

section Law

variable {A Y : Type*} [Fintype A] [Fintype Y]

/-- **A law** says for each round which tables are possible. A table says for each setting what
would come out if one picked it. -/
abbrev Law (A Y : Type*) := (t : ℕ) → Past A Y t → Set (A → Y)

/-- The world obeys the law: before each round it draws a table that the law allows, with the
chances `draw`, and shows one entry of it. -/
structure Obeys [DecidableEq A] [DecidableEq Y] (world : World A Y) (L : Law A Y)
    (draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ) : Prop where
  nonneg : ∀ t h f, 0 ≤ draw t h f
  sum_one : ∀ t h, ∑ f, draw t h f = 1
  allowed : ∀ t h f, draw t h f ≠ 0 → f ∈ L t h
  shows : ∀ t h a y, world t h a y = ∑ f with f a = y, draw t h f

variable {coin : Coin A Y} {world : World A Y} {L : Law A Y}

/-- A bet is fair to a law if nobody wins with it on average, whichever table the law allows. -/
structure FairTo (coin : Coin A Y) (L : Law A Y) (bet : (t : ℕ) → Past A Y t → A × Y → ℝ) :
    Prop where
  nonneg : ∀ t h o, 0 ≤ bet t h o
  sum_le : ∀ t h, ∀ f ∈ L t h, ∑ a, coin t h a * bet t h (a, f a) ≤ 1

/-- Such a bet wins nothing on average in a world that obeys the law. -/
theorem FairTo.mean_le [DecidableEq A] [DecidableEq Y]
    {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ} (hL : Obeys world L draw)
    {bet : (t : ℕ) → Past A Y t → A × Y → ℝ} (hb : FairTo coin L bet) (t : ℕ) (h : Past A Y t) :
    ∑ o, run coin world t h o * bet t h o ≤ 1 := by
  have h2 : ∀ a, ∑ y, run coin world t h (a, y) * bet t h (a, y) =
      ∑ f, draw t h f * (coin t h a * bet t h (a, f a)) := fun a => by
    rw [← sum_fiberwise (s := univ) (g := fun f : A → Y => f a)]
    refine sum_congr rfl fun y _ => ?_
    rw [run, hL.shows, mul_sum, sum_mul]
    refine sum_congr rfl fun f hf => ?_
    rw [(mem_filter.mp hf).2]
    ring
  rw [Fintype.sum_prod_type, sum_congr rfl fun a _ => h2 a, sum_comm, ← hL.sum_one t h]
  refine sum_le_sum fun f _ => ?_
  rw [← mul_sum]
  rcases eq_or_ne (draw t h f) 0 with h3 | h3
  · simp [h3]
  · exact mul_le_of_le_one_right (hL.nonneg t h f) (hb.sum_le t h f (hL.allowed t h f h3))

open Classical in
/-- **The Test of a Law**: a world that obeys the law seldom makes such a bet rich. -/
theorem law_test [DecidableEq A] [DecidableEq Y] (hs : Sound coin world)
    {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ} (hL : Obeys world L draw)
    {bet : (t : ℕ) → Past A Y t → A × Y → ℝ} (hb : FairTo coin L bet) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ (t : ℕ) (ht : t ≤ T),
      1 / δ ≤ winnings bet t (upTo ht h)), probability (run coin world) T h ≤ δ := by
  simpa using seldom_rich hs.proper hb.nonneg one_pos (hb.mean_le hL) hδ T

/-- Some settings are free if the law allows everything there: each table agrees on them with one
that the law allows. -/
def Free (T : Set (A → Y)) (B : Finset A) : Prop := ∀ f : A → Y, ∃ g ∈ T, ∀ a ∈ B, g a = f a

variable [DecidableEq A] [DecidableEq Y]

/-- The chance of a table if each entry is drawn on its own. -/
private theorem sum_tables {p : A → Y → ℝ} (h1 : ∀ a, ∑ y, p a y = 1) (a : A) (y : Y) :
    ∑ f : A → Y with f a = y, ∏ b, p b (f b) = p a y := by
  have h2 : ∀ f : A → Y, (if f a = y then ∏ b, p b (f b) else 0) =
      ∏ b, if b = a then (if f b = y then p b (f b) else 0) else p b (f b) := fun f => by
    rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ _ (mem_univ a), ite_eq_left rfl,
      prod_congr rfl fun b hb => ite_eq_right (ne_of_mem_erase hb), ite_mul, zero_mul]
  rw [sum_filter, sum_congr rfl fun f _ => h2 f]
  have h3 := (prod_univ_sum (fun _ : A => (univ : Finset Y))
    fun b z => if b = a then (if z = y then p b z else 0) else p b z).symm
  rw [Fintype.piFinset_univ] at h3
  rw [h3, ← mul_prod_erase univ _ (mem_univ a), prod_congr rfl fun b hb => by
    rw [sum_congr rfl fun z _ => ite_eq_right (ne_of_mem_erase hb), h1]]
  simp

/-- **A World That Hides Behind the Law**: pick a free part of the settings at random, such that
each setting is in it with a chance of at least `1 / ρ`. There one may copy the real world, and fill
in the rest as the law demands. So some world that obeys the law does everything that the real one
does, and hardly less often. -/
theorem hides_behind (hs : Sound coin world) {ρ : ℝ} {part : Finset A → ℝ} (h0 : ∀ B, 0 ≤ part B)
    (h1 : ∑ B, part B = 1) (hfree : ∀ B, part B ≠ 0 → ∀ t h, Free (L t h) B)
    (hρ : ∀ a, 1 ≤ ρ * ∑ B with a ∈ B, part B) :
    ∃ world' draw, Sound coin world' ∧ Obeys world' L draw ∧
      ∀ t h a y, world t h a y ≤ ρ * world' t h a y := by
  classical
  -- How to fill in the rest.
  have hfill : ∀ t h B, ∃ fill : (A → Y) → A → Y, part B ≠ 0 →
      ∀ f, fill f ∈ L t h ∧ ∀ a ∈ B, fill f a = f a := fun t h B => by
    by_cases hB : part B = 0
    · exact ⟨id, fun h => absurd hB h⟩
    · choose g hg using hfree B hB t h
      exact ⟨g, fun _ => hg⟩
  choose fill hfill using hfill
  let all : (t : ℕ) → Past A Y t → (A → Y) → ℝ := fun t h f => ∏ a, world t h a (f a)
  have hall0 : ∀ t h f, 0 ≤ all t h f := fun t h f =>
    prod_nonneg fun a _ => (hs.world_pos t h a _).le
  have hall1 : ∀ t h, ∑ f, all t h f = 1 := fun t h => by
    have h2 := (prod_univ_sum (fun _ : A => (univ : Finset Y)) fun a y => world t h a y).symm
    rw [Fintype.piFinset_univ] at h2
    simp only [all, h2, hs.world_sum, prod_const_one]
  let draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ := fun t h g =>
    ∑ B, part B * ∑ f with fill t h B f = g, all t h f
  let world' : World A Y := fun t h a y => ∑ g with g a = y, draw t h g
  have hdraw0 : ∀ t h g, 0 ≤ draw t h g := fun t h g =>
    sum_nonneg fun B _ => mul_nonneg (h0 B) (sum_nonneg fun f _ => hall0 t h f)
  have hdraw1 : ∀ t h, ∑ g, draw t h g = 1 := fun t h => by
    simp only [draw]
    rw [sum_comm]
    simp only [← mul_sum, sum_fiberwise, hall1, mul_one, h1]
  have hnear : ∀ t h a y, world t h a y ≤ ρ * world' t h a y := fun t h a y => by
    have h2 : world' t h a y = ∑ B, part B * ∑ f with fill t h B f a = y, all t h f := by
      simp only [world', draw]
      rw [sum_comm]
      refine sum_congr rfl fun B _ => ?_
      rw [← mul_sum]
      congr 1
      simp only [sum_filter]
      rw [← sum_filter, sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_ite_eq]
      simp
    have h3 : (∑ B with a ∈ B, part B) * world t h a y ≤ world' t h a y := by
      rw [h2, sum_mul, sum_filter]
      refine sum_le_sum fun B _ => ?_
      split_ifs with ha
      · rcases eq_or_ne (part B) 0 with h4 | h4
        · simp [h4]
        · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (h0 B)
          rw [← sum_tables (fun a => hs.world_sum t h a) a y]
          refine sum_congr (filter_congr fun f _ => ?_) fun f _ => rfl
          rw [(hfill t h B h4 f).2 a ha]
      · exact mul_nonneg (h0 B) (sum_nonneg fun f _ => hall0 t h f)
    have h4 : 0 ≤ ρ := by
      by_contra hlt
      exact absurd (hρ a) (not_le.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
        (not_le.mp hlt).le (sum_nonneg fun B _ => h0 B)) one_pos))
    calc world t h a y ≤ (ρ * ∑ B with a ∈ B, part B) * world t h a y :=
          le_mul_of_one_le_left (hs.world_pos t h a y).le (hρ a)
      _ ≤ ρ * world' t h a y := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 h4
  refine ⟨world', draw, ⟨hs.coin_pos, hs.coin_sum, fun t h a y => ?_, fun t h a => ?_⟩,
    ⟨hdraw0, hdraw1, fun t h g hg => ?_, fun t h a y => rfl⟩, hnear⟩
  · refine lt_of_le_of_ne (sum_nonneg fun g _ => hdraw0 t h g) fun h2 => ?_
    have h3 := hnear t h a y
    rw [← h2, mul_zero] at h3
    exact absurd (hs.world_pos t h a y) (not_lt.mpr h3)
  · simp only [world']
    rw [sum_fiberwise, hdraw1]
  · by_contra hL
    refine hg (sum_eq_zero fun B _ => ?_)
    rcases eq_or_ne (part B) 0 with h4 | h4
    · rw [h4, zero_mul]
    · rw [filter_false_of_mem fun f _ (h5 : fill t h B f = g) => hL (h5 ▸ (hfill t h B h4 f).1),
        sum_empty, mul_zero]

omit [DecidableEq A] [DecidableEq Y] in
/-- If one world does everything hardly less often than another in each round, then also in many
rounds. -/
theorem events_le {r q : Chances (A × Y)} (hr : Proper r) (hq : Proper q) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ∀ t h o, r t h o ≤ ρ * q t h o) {T : ℕ} (B : Finset (Past A Y T)) :
    ∑ h ∈ B, probability r T h ≤ ρ ^ T * ∑ h ∈ B, probability q T h := by
  have key : ∀ (t : ℕ) (h : Past A Y t), probability r t h ≤ ρ ^ t * probability q t h := by
    intro t
    induction t with
    | zero => simp [probability]
    | succ t ih =>
      intro h
      calc _ ≤ ρ ^ t * probability q t (Fin.init h) * (ρ * q t (Fin.init h) (h (Fin.last t))) :=
            mul_le_mul (ih _) (h1 t _ _) (hr.pos ..).le
              (mul_nonneg (pow_nonneg hρ t) (probability_pos hq t _).le)
        _ = _ := by rw [probability]; ring
  rw [mul_sum]
  exact sum_le_sum fun h _ => key T h

/-- **The Price of a Law**: no judge can refute a law faster than by the factor `ρ` in each round,
where each setting is in a random free part with a chance of at least `1 / ρ`. This holds for every
way to choose the settings and in every world, however wrong the law is there. So one can say before
any experiment how many rounds a law costs at least: `log (1 / δ) / log ρ`. -/
theorem price_of_a_law (hs : Sound coin world) {ρ : ℝ} (hρ0 : 0 ≤ ρ) {part : Finset A → ℝ}
    (h0 : ∀ B, 0 ≤ part B) (h1 : ∑ B, part B = 1)
    (hfree : ∀ B, part B ≠ 0 → ∀ t h, Free (L t h) B) (hρ : ∀ a, 1 ≤ ρ * ∑ B with a ∈ B, part B)
    {δ : ℝ} {T : ℕ} (R : Finset (Past A Y T))
    (hR : ∀ world' draw, Sound coin world' → Obeys world' L draw →
      ∑ h ∈ R, probability (run coin world') T h ≤ δ) :
    ∑ h ∈ R, probability (run coin world) T h ≤ ρ ^ T * δ := by
  obtain ⟨world', draw, hs', hL, hle⟩ := hides_behind (L := L) hs h0 h1 hfree hρ
  refine (events_le hs.proper hs'.proper hρ0 (fun t h o => ?_) R).trans
    (mul_le_mul_of_nonneg_left (hR world' draw hs' hL) (pow_nonneg hρ0 T))
  simp only [run]
  nlinarith [hle t h o.1 o.2, hs.coin_pos t h o.1]

/-- **What Forbids Nothing Cannot Be Refuted**: if all settings together are free, then nothing that
happens speaks against the law more often than it would if the law were true. -/
theorem never_refuted (hs : Sound coin world) (hfree : ∀ t h, Free (L t h) univ) {δ : ℝ} {T : ℕ}
    (R : Finset (Past A Y T)) (hR : ∀ world' draw, Sound coin world' → Obeys world' L draw →
      ∑ h ∈ R, probability (run coin world') T h ≤ δ) :
    ∑ h ∈ R, probability (run coin world) T h ≤ δ := by
  have h2 := price_of_a_law (ρ := 1) (part := fun B => if B = univ then 1 else 0) hs zero_le_one
    (fun B => by split_ifs <;> norm_num) (by simp) (fun B hB t h => by
      have : B = univ := by by_contra h3; simp [h3] at hB
      exact this ▸ hfree t h) (fun a => by simp) R hR
  simpa using h2

/-- **One Equation**: if the law ties `m` settings, and allows everything if one leaves out any one
of them, it costs the factor `m / (m - 1)`. For two settings this is `2`, and for the four corners
of a square `4 / 3`. -/
theorem one_equation (hs : Sound coin world) (hA : 1 < Fintype.card A)
    (hfree : ∀ a t h, Free (L t h) (univ.erase a)) {δ : ℝ} {T : ℕ} (R : Finset (Past A Y T))
    (hR : ∀ world' draw, Sound coin world' → Obeys world' L draw →
      ∑ h ∈ R, probability (run coin world') T h ≤ δ) :
    ∑ h ∈ R, probability (run coin world) T h ≤
      (Fintype.card A / (Fintype.card A - 1) : ℝ) ^ T * δ := by
  have hm : (1 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hm0 : (0 : ℝ) < Fintype.card A - 1 := by linarith
  have hinj : Function.Injective fun a : A => univ.erase a := fun a b h => by
    by_contra hab
    have : a ∈ univ.erase b := by simp [hab]
    rw [← show univ.erase a = univ.erase b from h] at this
    simp at this
  have hpart : ∀ (p : Finset A → Prop) [DecidablePred p],
      ∑ B with p B, (if ∃ a, univ.erase a = B then 1 / (Fintype.card A : ℝ) else 0) =
        ∑ a : A, if p (univ.erase a) then 1 / (Fintype.card A : ℝ) else 0 := fun p _ => by
    rw [sum_filter, ← sum_filter (p := fun a => p (univ.erase a)),
      ← sum_image (f := fun _ => 1 / (Fintype.card A : ℝ)) (g := fun a : A => univ.erase a)
        (fun a _ b _ h => hinj h), ← sum_filter, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h1, a, rfl⟩
      exact ⟨a, h1, rfl⟩
    · rintro ⟨a, h1, rfl⟩
      exact ⟨h1, a, rfl⟩
  refine price_of_a_law (ρ := Fintype.card A / (Fintype.card A - 1))
    (part := fun B => if ∃ a, univ.erase a = B then 1 / (Fintype.card A : ℝ) else 0) hs
    (by positivity) (fun B => by split_ifs <;> positivity) ?_ (fun B hB t h => ?_) (fun a => ?_)
    R hR
  · have := hpart fun _ => True
    simp only [filter_true, ite_true] at this
    rw [this]
    simp [show (Fintype.card A : ℝ) ≠ 0 by linarith]
  · have : ∃ a, univ.erase a = B := by by_contra h3; simp [h3] at hB
    obtain ⟨a, rfl⟩ := this
    exact hfree a t h
  · rw [hpart fun B => a ∈ B]
    have h2 : (∑ b : A, if a ∈ univ.erase b then 1 / (Fintype.card A : ℝ) else 0) =
        (Fintype.card A - 1) / Fintype.card A := by
      have h3 : ∀ b : A, (if a ∈ univ.erase b then 1 / (Fintype.card A : ℝ) else 0) =
          1 / Fintype.card A - if a = b then 1 / (Fintype.card A : ℝ) else 0 := fun b => by
        by_cases h4 : a = b <;> simp [h4]
      rw [sum_congr rfl fun b _ => h3 b, sum_sub_distrib]
      simp
      field_simp
    rw [h2, div_mul_div_cancel₀ hm0.ne', div_self (by linarith)]

omit [Fintype Y] [DecidableEq Y] in
/-- **A Bet Against One Equation**: the law says that the numbers `x a (f a)` of the `m` settings
add up to `0`, whatever they are. Toss a fair coin over the settings, and stake `x / ((m - 1) b)`.
What is larger than `b` counts as a loss of everything. This is fair to the law. If all numbers are
`b`, it wins `m / (m - 1)` in each round, and by `one_equation` nothing can win more. -/
theorem equation_bet [Nonempty A] (hA : 1 < Fintype.card A) {x : A → Y → ℝ} {b : ℝ} (hb : 0 < b)
    {bet : A → Y → ℝ}
    (hbet : ∀ a y, bet a y = if |x a y| ≤ b then 1 + x a y / ((Fintype.card A - 1) * b) else 0) :
    (∀ a y, 0 ≤ bet a y) ∧
      (∀ f : A → Y, ∑ a, x a (f a) = 0 → ∑ a, 1 / (Fintype.card A : ℝ) * bet a (f a) ≤ 1) ∧
      ∀ a y, x a y = b → bet a y = Fintype.card A / (Fintype.card A - 1) := by
  have hm : (1 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hm2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hA
  set m : ℝ := (Fintype.card A : ℝ) with hmdef
  have hmb : 0 < (m - 1) * b := mul_pos (by linarith) hb
  refine ⟨fun a y => ?_, fun f hf => ?_, fun a y hy => ?_⟩
  · rw [hbet]
    split_ifs with h1
    · have h2 : -1 ≤ x a y / ((m - 1) * b) := by
        rw [le_div_iff₀ hmb]
        nlinarith [(abs_le.mp h1).1]
      linarith
    · exact le_rfl
  · rw [← mul_sum, one_div, inv_mul_le_iff₀ (by linarith), mul_one]
    by_cases h1 : ∀ a, |x a (f a)| ≤ b
    · rw [sum_congr rfl fun a _ => (hbet a (f a)).trans (ite_eq_left (h1 a)), sum_add_distrib,
        ← sum_div, hf]
      simp [hmdef]
    · push Not at h1
      obtain ⟨c, hc⟩ := h1
      rw [← add_sum_erase univ _ (mem_univ c), hbet, ite_eq_right (not_le.mpr hc), zero_add]
      have h2 : ∀ a ∈ univ.erase c, bet a (f a) ≤ m / (m - 1) := fun a _ => by
        rw [hbet]
        split_ifs with h3
        · have h4 : x a (f a) / ((m - 1) * b) ≤ 1 / (m - 1) := by
            rw [div_le_div_iff₀ hmb (by linarith)]
            nlinarith [(abs_le.mp h3).2]
          calc _ ≤ 1 + 1 / (m - 1) := by linarith
            _ = m / (m - 1) := by field_simp; ring
        · exact div_nonneg (by linarith) (by linarith)
      refine (sum_le_sum h2).trans (le_of_eq ?_)
      rw [sum_const, card_erase_of_mem (mem_univ c), card_univ, nsmul_eq_mul,
        Nat.cast_sub hA.le, Nat.cast_one, ← hmdef, mul_div_cancel₀ _ (by linarith)]
  · rw [hbet, hy, ite_eq_left (abs_of_pos hb).le]
    have h3 : m - 1 ≠ 0 := by linarith
    field_simp
    ring

end Law

/-! ## §2. Nearly true -/

section Blur

variable {A Y Z K : Type*} [Fintype A] [Fintype Y] [DecidableEq A] [DecidableEq Y]

/-- The world as one sees it through a blurred glass: one's own noise `glass y z` turns what comes
out into what one reads. -/
def blurred (world : World A Y) (glass : A → Y → Z → ℝ) (t : ℕ) (h : Past A Y t)
    (a : A) (z : Z) : ℝ := ∑ y, world t h a y * glass a y z

/-- **Nearly True**: suppose that in each table that the world may draw, settings of one kind give
outcomes that are close, in the sense that the glass turns them into the same reading with chances
that differ by at most the factor `ρ`. Then behind the glass the claim is true up to the factor `ρ`.
So with one's own noise one can test if a claim is right up to a tolerance. -/
theorem nearly_true {world : World A Y} {L : Law A Y}
    {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ} (hL : Obeys world L draw) {kind : A → K}
    {glass : A → Y → Z → ℝ} {ρ : ℝ}
    (hclose : ∀ t h, ∀ f ∈ L t h, ∀ a a', kind a = kind a' → ∀ z,
      glass a (f a) z ≤ ρ * glass a' (f a') z) (t : ℕ) (h : Past A Y t) {a a' : A}
    (ha : kind a = kind a') (z : Z) :
    blurred world glass t h a z ≤ ρ * blurred world glass t h a' z := by
  have h1 : ∀ b, blurred world glass t h b z = ∑ f, draw t h f * glass b (f b) z := fun b => by
    rw [blurred, ← sum_fiberwise (s := univ) (g := fun f : A → Y => f b)]
    refine sum_congr rfl fun y _ => ?_
    rw [hL.shows, sum_mul]
    exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
  rw [h1, h1, mul_sum]
  refine sum_le_sum fun f _ => ?_
  rcases eq_or_ne (draw t h f) 0 with h2 | h2
  · simp [h2]
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hclose t h f (hL.allowed t h f h2) a a' ha z) (hL.nonneg t h f)

end Blur

section Tolerance

variable {A Y Z K : Type*} [Fintype A] [Fintype Y] [Fintype Z] [DecidableEq Z] [DecidableEq K]
  {coin : Coin A Y} {world : World A Y} {C : Claim A Y Z K} {ρ : ℝ}

/-- **The Exact Charge**: let the claim be true up to the factor `ρ`, for example behind the glass.
Somebody who sees the kind and the outcome does not know how likely each setting is, but these
chances can only be off by `ρ`. A bet `b` that wins nothing for any such chances `g` is fair. This
is better than to pay the factor `ρ` in each round as in `blind_test`, since a bet only pays for
what an error within the tolerance could have won. -/
theorem exact_charge (hs : Sound coin world) (hC : C.Holds world ρ) (t : ℕ) (h : Past A Y t)
    {b : K → Z → A → ℝ}
    (hb : ∀ k z, ∀ g : A → ℝ, (∀ a, 0 ≤ g a) →
      (∀ a a', C.kind t h a = k → C.kind t h a' = k → g a ≤ ρ * g a') →
      ∑ a with C.kind t h a = k, coin t h a * g a * b k z a ≤
        ∑ a with C.kind t h a = k, coin t h a * g a) :
    ∑ o, run coin world t h o * b (C.kind t h o.1) (C.move t h o.1 o.2) o.1 ≤ 1 := by
  have h1 : ∀ a, ∑ y, run coin world t h (a, y) * b (C.kind t h a) (C.move t h a y) a =
      ∑ z, coin t h a * C.seen world t h a z * b (C.kind t h a) z a := fun a => by
    simp only [run, mul_assoc, ← mul_sum]
    rw [C.sum_seen world t h a fun z => b (C.kind t h a) z a]
  have h2 : ∀ a, ∑ z, C.seen world t h a z = 1 := fun a => by
    simpa [hs.world_sum] using (C.sum_seen world t h a fun _ => 1).symm
  rw [Fintype.sum_prod_type, sum_congr rfl fun a _ => h1 a, ← hs.coin_sum t h, sum_comm]
  calc _ ≤ ∑ z, ∑ a, coin t h a * C.seen world t h a z := by
        refine sum_le_sum fun z _ => ?_
        rw [← sum_fiberwise_of_maps_to (t := univ.image (C.kind t h))
            (fun a _ => mem_image_of_mem _ (mem_univ a)),
          ← sum_fiberwise_of_maps_to (t := univ.image (C.kind t h))
            (fun a _ => mem_image_of_mem _ (mem_univ a)) fun a => coin t h a * C.seen world t h a z]
        refine sum_le_sum fun k _ => ?_
        refine (le_of_eq (sum_congr rfl fun a ha => ?_)).trans
          (hb k z (fun a => C.seen world t h a z) (fun a => Claim.seen_nonneg hs t h a z)
            fun a a' ha ha' => hC t h a a' (ha.trans ha'.symm) z)
        rw [(mem_filter.mp ha).2]
    _ = ∑ a, coin t h a := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => by rw [← mul_sum, h2, mul_one]

end Tolerance

/-! ## §3. What is missing -/

section Missing

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The changes that make no difference for the law `f`: if one changes the situation, the outcome
changes in the same way. -/
def symmetries (f : X → Y) : Subgroup G where
  carrier := {g | ∀ x, f (g • x) = g • f x}
  one_mem' x := by simp
  mul_mem' {a b} ha hb x := by rw [mul_smul, ha, hb, mul_smul]
  inv_mem' {a} ha x := by rw [eq_inv_smul_iff, ← ha, smul_inv_smul]

theorem mem_symmetries {f : X → Y} {g : G} :
    g ∈ symmetries f ↔ ∀ x, f (g • x) = g • f x := Iff.rfl

/-- **An explanation by something hidden**: the law `F` depends on a hidden thing in `K`, and no
change makes a difference if one changes the hidden thing too. What we see is `F` for one `k`. -/
structure Explains (f : X → Y) {K : Type*} [MulAction G K] (F : K → X → Y) (k : K) : Prop where
  full : ∀ (g : G) c x, F (g • c) (g • x) = g • F c x
  here : F k = f

variable {f : X → Y} {K : Type*} [MulAction G K] {F : K → X → Y} {k : K}

/-- If a change does not touch what is hidden, it makes no difference for what one sees. So a change
that does make a difference touches it. -/
theorem Explains.stabilizer_le (h : Explains (G := G) f F k) :
    MulAction.stabilizer G k ≤ symmetries f := fun g hg x => by
  rw [← h.here, ← h.full, MulAction.mem_stabilizer_iff.mp hg]

/-- The law that is completed by what is missing. -/
noncomputable def completed (f : X → Y) (c : G ⧸ symmetries (G := G) f) (x : X) : Y :=
  c.out • f (c.out⁻¹ • x)

/-- It does not matter which change one takes to get to a state of the hidden thing. -/
theorem completed_mk (f : X → Y) (g : G) (x : X) :
    completed f (g : G ⧸ symmetries (G := G) f) x = g • f (g⁻¹ • x) := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (symmetries (G := G) f) g
  have h1 : ∀ z, (s : G) • f ((s : G)⁻¹ • z) = f z := fun z => by
    rw [← mem_symmetries.mp s.2, smul_inv_smul]
  rw [completed, hs, mul_inv_rev, mul_smul, mul_smul, h1]

/-- **What Is Missing** always exists: something hidden whose states are all changes, up to those
that make no difference. -/
theorem completed_explains (f : X → Y) :
    Explains (G := G) f (completed f) ((1 : G) : G ⧸ symmetries (G := G) f) where
  full g c x := by
    induction c using QuotientGroup.induction_on with
    | H c =>
      rw [MulAction.Quotient.smul_coe, completed_mk, completed_mk, smul_eq_mul, mul_inv_rev,
        mul_smul, mul_smul, inv_smul_smul]
  here := by
    funext x
    rw [completed_mk]
    simp

/-- **And It Is the Least**: whatever else may be hidden, its state already tells the state of what
is missing. -/
theorem Explains.tells (h : Explains (G := G) f F k) {g g' : G} (hk : g • k = g' • k) :
    (g : G ⧸ symmetries (G := G) f) = g' := by
  refine QuotientGroup.eq.mpr (h.stabilizer_le ?_)
  rw [MulAction.mem_stabilizer_iff, mul_smul, ← hk, inv_smul_smul]

/-- Nothing is missing exactly if no change makes a difference. -/
theorem nothing_missing_iff : symmetries (G := G) f = ⊤ ↔
    ∃ F : Unit → X → Y, ∀ (g : G) x, F () (g • x) = g • F () x ∧ F () = f := by
  constructor
  · exact fun h => ⟨fun _ => f, fun g x => ⟨mem_symmetries.mp (h ▸ Subgroup.mem_top g) x, rfl⟩⟩
  · rintro ⟨F, hF⟩
    refine (Subgroup.eq_top_iff' _).mpr fun g x => ?_
    rw [← (hF g x).2]
    exact (hF g x).1

/-- **One Hidden Constant**: suppose that changes act on a hidden constant as `χ` says, for example
by its units. Such a constant explains the law exactly if all changes that leave it alone make no
difference. -/
theorem one_constant_iff {M : Type*} [Group M] {χ : G →* M} (hχ : Function.Surjective χ) :
    (∃ F : M → X → Y, (∀ g c x, F (χ g * c) (g • x) = g • F c x) ∧ F 1 = f) ↔
      χ.ker ≤ symmetries f := by
  constructor
  · rintro ⟨F, hF, h1⟩ g hg x
    rw [← h1]
    simpa [MonoidHom.mem_ker.mp hg] using hF g 1 x
  · intro h
    have key : ∀ g g' : G, χ g = χ g' → ∀ x, g • f (g⁻¹ • x) = g' • f (g'⁻¹ • x) := by
      intro g g' hg x
      have h1 : g'⁻¹ * g ∈ symmetries f := h (by simp [MonoidHom.mem_ker, hg])
      have h2 := mem_symmetries.mp h1 (g⁻¹ • x)
      rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one] at h2
      rw [h2, smul_smul, mul_inv_cancel_left]
    choose pick hpick using hχ
    refine ⟨fun c x => pick c • f ((pick c)⁻¹ • x), fun g c x => ?_, ?_⟩
    · dsimp only
      rw [key _ (g * pick c) (by rw [hpick, map_mul, hpick]), mul_inv_rev, mul_smul, mul_smul,
        inv_smul_smul]
    · funext x
      dsimp only
      rw [key _ 1 (by rw [hpick, map_one])]
      simp

/-- **Nobody Can Show That Two Things Are Missing** by refuting changes of units: whatever finite
list of them is refuted, there are units that each of them would change. So one constant with these
units still explains all that was seen. Only a limit on how odd units may be can rule this out. -/
theorem one_constant_always_fits {k : ℕ} (dead : Finset (Fin k → ℤ)) (h0 : ∀ u ∈ dead, u ≠ 0) :
    ∃ d : Fin k → ℤ, ∀ u ∈ dead, ∑ i, d i * u i ≠ 0 := by
  classical
  induction dead using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert u dead _ ih =>
    obtain ⟨d, hd⟩ := ih fun v hv => h0 v (mem_insert_of_mem hv)
    have hu : ∑ i, u i * u i ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (h0 u (mem_insert_self u dead))
      exact (sum_pos' (fun j _ => mul_self_nonneg (u j)) ⟨i, mem_univ i, mul_self_pos.mpr hi⟩).ne'
    by_cases h1 : ∑ i, d i * u i = 0
    · -- Mix a little of `u` into `d`.
      set N : ℤ := 1 + ∑ v ∈ dead, |∑ i, u i * v i| with hN
      have hsum : ∀ v : Fin k → ℤ, ∑ i, (N * d i + u i) * v i =
          N * ∑ i, d i * v i + ∑ i, u i * v i := fun v => by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      refine ⟨fun i => N * d i + u i, fun v hv => ?_⟩
      rw [hsum]
      rcases mem_insert.mp hv with rfl | hv
      · rwa [h1, mul_zero, zero_add]
      · intro h2
        have h3 : |∑ i, u i * v i| < N := by
          have := single_le_sum (f := fun v => |∑ i, u i * v i|) (fun v _ => abs_nonneg _) hv
          omega
        have h4 : N ≤ N * |∑ i, d i * v i| :=
          le_mul_of_one_le_right ((abs_nonneg _).trans_lt h3).le (Int.one_le_abs (hd v hv))
        have h5 : |∑ i, u i * v i| = N * |∑ i, d i * v i| := by
          rw [show ∑ i, u i * v i = -(N * ∑ i, d i * v i) by omega, abs_neg, abs_mul,
            abs_of_pos ((abs_nonneg _).trans_lt h3)]
        omega
    · exact ⟨d, fun v hv => (mem_insert.mp hv).elim (fun h2 => h2 ▸ h1) (hd v)⟩

end Missing

end Rati.Market.Experiment
