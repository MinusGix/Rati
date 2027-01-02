/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Monitor
import Rati.Market.RefereeCore

/-!
# Blind Tests

Somebody claims that some settings make no difference: one cannot see in the outcome which of them
it was, perhaps after moving the outcome by a known amount. Laws of nature are often like this. If a
ball is half as large and twice as fast, the force on it is the same. To test such a claim one
tosses a coin, which picks the setting. Somebody who sees the moved outcome, and not the coin, bets
on which setting it was. This file says what such bets can show.

* **`blind_test`**: if the claim is true, one ever wins a factor of `1 / δ` with a chance of at most
  `δ`. The world may drift, remember and hide causes, since one only has to know one's own coin. But
  the claim is about what one reads, and about each round given the past. If an instrument adds its
  own errors, or if the setting before still has an effect that depends on the setting now, then the
  claim is false for the readings, and it may well die though the law behind them is right.
* **`Claim.twin_sound`**, **`won_best`**: each world has a twin in which the claim is true and
  nothing else is different. Somebody who knows the world wins with such bets just the likelihood
  ratio between the two. So one loses nothing by betting on nothing but the coin.
* **`no_judge_is_faster`**: if the claim is wrong by a small factor `ρ`, every judge needs about
  `log (1 / δ) / (ρ - 1) ^ 2` rounds, for every way to choose the settings. So one should look for
  settings where a small error adds up to a large one.
* **`late_claims`**: one may invent a claim after looking at the data if it pays for its
  description.
* **`wrong_le`**: the program in `RefereeCore.lean` is fair, with all its rounding.

`Laws.lean` goes on with laws that are not of this form, and with what is missing if a law fails.
`tools/lab` has made-up worlds and a loop that looks for their laws in this way.

## Background

`blind_test` is a conditional randomization test that one may stop at any time (Grünwald, Henzi and
Lardy 2022; Shaer and others 2022), for settings that are tied by a change of the outcome. The twin
is the reverse information projection in a case where one can write it down. The bound on the rounds
is the usual one by the second moment of the likelihood ratio.

## What is not covered

One has to know with which chance one picks each setting. If one only watches, the coin is not one's
own, and nothing here applies. A claim that survives is not shown to be true.
-/

namespace Rati.Market.Experiment

open Finset
open scoped BigOperators

variable {A Y Z K : Type*}

/-! ## §1. The blind test -/

/-- Everything so far: what one did in each round, and what came out. -/
abbrev Past (A Y : Type*) (t : ℕ) := Fin t → A × Y

/-- With which chance one picks each setting. One may look at the past. -/
abbrev Coin (A Y : Type*) := (t : ℕ) → Past A Y t → A → ℝ

/-- With which chance each outcome follows on a setting. The world may look at the past. -/
abbrev World (A Y : Type*) := (t : ℕ) → Past A Y t → A → Y → ℝ

/-- What one has won so far if one always stakes everything, and a round pays `pays`. -/
noncomputable def winnings (pays : (t : ℕ) → Past A Y t → A × Y → ℝ) : (t : ℕ) → Past A Y t → ℝ
  | 0, _ => 1
  | t + 1, h => winnings pays t (Fin.init h) * pays t (Fin.init h) (h (Fin.last t))

/-- First the coin is tossed, and then the world answers. -/
def run (coin : Coin A Y) (world : World A Y) : Chances (A × Y) :=
  fun t h o => coin t h o.1 * world t h o.1 o.2

theorem winnings_nonneg {pays : (t : ℕ) → Past A Y t → A × Y → ℝ} (h0 : ∀ t h o, 0 ≤ pays t h o) :
    ∀ t h, 0 ≤ winnings pays t h
  | 0, _ => zero_le_one
  | t + 1, _ => mul_nonneg (winnings_nonneg h0 t _) (h0 t _ _)

open Classical in
/-- If each round pays at most `ρ` on average, one seldom gets rich faster than by `ρ` a round. -/
theorem seldom_rich [Fintype A] [Fintype Y] {r : Chances (A × Y)} (hr : Proper r)
    {pays : (t : ℕ) → Past A Y t → A × Y → ℝ} (h0 : ∀ t h o, 0 ≤ pays t h o) {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : ∀ t h, ∑ o, r t h o * pays t h o ≤ ρ) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ (t : ℕ) (ht : t ≤ T),
      ρ ^ t / δ ≤ winnings pays t (upTo ht h)), probability r T h ≤ δ := by
  have hK : Evidence r fun t h => winnings pays t h / ρ ^ t :=
    { start := fun h => by simp [winnings]
      nonneg := fun t h => div_nonneg (winnings_nonneg h0 t h) (by positivity)
      fair := fun t h => by
        have h2 : ∀ o, r t h o * (winnings pays (t + 1) (Fin.snoc h o) / ρ ^ (t + 1)) =
            winnings pays t h / ρ ^ (t + 1) * (r t h o * pays t h o) := fun o => by
          simp only [winnings, Fin.init_snoc, Fin.snoc_last]
          ring
        simp only [h2, ← mul_sum]
        refine (mul_le_mul_of_nonneg_left (h1 t h)
          (div_nonneg (winnings_nonneg h0 t h) (by positivity))).trans (le_of_eq ?_)
        rw [pow_succ]
        field_simp }
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hr T h).le) (truth_survives hr hK hδ T)
  obtain ⟨t, ht, h1⟩ := (mem_filter.mp hh).2
  refine mem_filter.mpr ⟨mem_univ h, t, ht, ?_⟩
  have h2 : 0 < ρ ^ t := by positivity
  rw [le_div_iff₀ h2, one_div, ← div_eq_inv_mul]
  exact h1

/-- **A claim**: some settings are `alike`, those with the same `kind`. After `move` one cannot see
in the outcome which of them it was. -/
structure Claim (A Y Z K : Type*) where
  kind : (t : ℕ) → Past A Y t → A → K
  move : (t : ℕ) → Past A Y t → A → Y → Z

variable [Fintype A] [Fintype Y] [Fintype Z] [DecidableEq Z] [DecidableEq K]

/-- The chance to see `z` after the setting `a`. -/
def Claim.seen (C : Claim A Y Z K) (world : World A Y) (t : ℕ) (h : Past A Y t) (a : A) (z : Z) :
    ℝ := ∑ y with C.move t h a y = z, world t h a y

/-- The claim is true up to the factor `ρ`. For `ρ = 1` it is exactly true. -/
def Claim.Holds (C : Claim A Y Z K) (world : World A Y) (ρ : ℝ) : Prop :=
  ∀ t h a a', C.kind t h a = C.kind t h a' → ∀ z, C.seen world t h a z ≤ ρ * C.seen world t h a' z

/-- Somebody sees the kind of the setting and the moved outcome, and says how likely each setting
of this kind is. -/
abbrev Bet (A Y Z K : Type*) := (t : ℕ) → Past A Y t → K → Z → A → ℝ

/-- The chances that somebody gives to the settings of one kind add up to at most `1`. -/
structure Claim.Fair (C : Claim A Y Z K) (bet : Bet A Y Z K) : Prop where
  nonneg : ∀ t h k z a, 0 ≤ bet t h k z a
  sum_le : ∀ t h k z, ∑ a with C.kind t h a = k, bet t h k z a ≤ 1

/-- What a bet pays: the chance that one gave to the true setting, over the chance that the coin
gave to it among all settings of its kind. -/
noncomputable def Claim.pays (C : Claim A Y Z K) (coin : Coin A Y) (bet : Bet A Y Z K) (t : ℕ)
    (h : Past A Y t) (o : A × Y) : ℝ :=
  bet t h (C.kind t h o.1) (C.move t h o.1 o.2) o.1 *
    (∑ a with C.kind t h a = C.kind t h o.1, coin t h a) / coin t h o.1

/-- What one has won so far if one always stakes everything. -/
noncomputable def Claim.won (C : Claim A Y Z K) (coin : Coin A Y) (bet : Bet A Y Z K) :
    (t : ℕ) → Past A Y t → ℝ := winnings (C.pays coin bet)

/-- The coin and the world give positive chances that add up to `1`. -/
structure Sound (coin : Coin A Y) (world : World A Y) : Prop where
  coin_pos : ∀ t h a, 0 < coin t h a
  coin_sum : ∀ t h, ∑ a, coin t h a = 1
  world_pos : ∀ t h a y, 0 < world t h a y
  world_sum : ∀ t h a, ∑ y, world t h a y = 1

omit [Fintype Z] [DecidableEq Z] [DecidableEq K] in
theorem Sound.proper {coin : Coin A Y} {world : World A Y} (hs : Sound coin world) :
    Proper (run coin world) where
  pos t h o := mul_pos (hs.coin_pos t h _) (hs.world_pos t h _ _)
  sum_one t h := by
    simp only [run, Fintype.sum_prod_type, ← mul_sum, hs.world_sum, mul_one, hs.coin_sum]

variable {coin : Coin A Y} {world : World A Y} {C : Claim A Y Z K} {bet : Bet A Y Z K} {ρ : ℝ}

omit [Fintype Z] [DecidableEq Z] in
theorem Claim.pays_nonneg (hs : Sound coin world) (hb : C.Fair bet) (t : ℕ) (h : Past A Y t)
    (o : A × Y) : 0 ≤ C.pays coin bet t h o :=
  div_nonneg (mul_nonneg (hb.nonneg ..) (sum_nonneg fun a _ => (hs.coin_pos t h a).le))
    (hs.coin_pos t h _).le

omit [Fintype A] [DecidableEq K] in
/-- A sum over what happens is a sum over what one sees. -/
theorem Claim.sum_seen (C : Claim A Y Z K) (world : World A Y) (t : ℕ) (h : Past A Y t) (a : A)
    (f : Z → ℝ) : ∑ y, world t h a y * f (C.move t h a y) = ∑ z, C.seen world t h a z * f z := by
  rw [← sum_fiberwise (s := univ) (g := C.move t h a)]
  refine sum_congr rfl fun z _ => ?_
  rw [Claim.seen, sum_mul]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

/-- **Nobody Can Tell**: if the claim is true up to the factor `ρ`, a bet pays at most `ρ` on
average. -/
theorem Claim.pays_le (hs : Sound coin world) (hC : C.Holds world ρ) (hb : C.Fair bet) (t : ℕ)
    (h : Past A Y t) : ∑ o, run coin world t h o * C.pays coin bet t h o ≤ ρ := by
  set all : K → ℝ := fun k => ∑ a with C.kind t h a = k, coin t h a with hall
  have hall0 : ∀ k, 0 ≤ all k := fun k => sum_nonneg fun a _ => (hs.coin_pos t h a).le
  have hseen0 : ∀ a z, 0 ≤ C.seen world t h a z := fun a z =>
    sum_nonneg fun y _ => (hs.world_pos t h a y).le
  have hseen1 : ∀ a, ∑ z, C.seen world t h a z = 1 := fun a => by
    simpa [hs.world_sum] using (C.sum_seen world t h a fun _ => 1).symm
  -- What one expects to win with one setting.
  have h1 : ∀ a, ∑ y, run coin world t h (a, y) * C.pays coin bet t h (a, y) =
      all (C.kind t h a) * ∑ z, C.seen world t h a z * bet t h (C.kind t h a) z a := fun a => by
    rw [← C.sum_seen world t h a fun z => bet t h (C.kind t h a) z a, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have h2 := (hs.coin_pos t h a).ne'
    simp only [run, Claim.pays, hall]
    field_simp
  rw [Fintype.sum_prod_type, sum_congr rfl fun a _ => h1 a]
  have hkinds : ∑ k ∈ univ.image (C.kind t h), all k = 1 := by
    rw [hall, sum_fiberwise_of_maps_to (fun a _ => mem_image_of_mem _ (mem_univ a)),
      hs.coin_sum]
  rw [← sum_fiberwise_of_maps_to (t := univ.image (C.kind t h))
    (fun a _ => mem_image_of_mem _ (mem_univ a)), ← mul_one ρ, ← hkinds, mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨a₀, -, ha₀⟩ := mem_image.mp hk
  -- All settings of this kind look like `a₀`, up to the factor `ρ`.
  calc ∑ a with C.kind t h a = k, all (C.kind t h a) *
        ∑ z, C.seen world t h a z * bet t h (C.kind t h a) z a
      = all k * ∑ z, ∑ a with C.kind t h a = k, C.seen world t h a z * bet t h k z a := by
        rw [sum_comm, mul_sum]
        exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    _ ≤ all k * ∑ z, ρ * C.seen world t h a₀ z := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (hall0 k)
        have h3 : 0 ≤ ρ * C.seen world t h a₀ z :=
          (hseen0 a₀ z).trans (hC t h a₀ a₀ rfl z)
        calc _ ≤ ∑ a with C.kind t h a = k, ρ * C.seen world t h a₀ z * bet t h k z a :=
              sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
                (hC t h a a₀ ((mem_filter.mp ha).2.trans ha₀.symm) z) (hb.nonneg t h k z a)
          _ ≤ ρ * C.seen world t h a₀ z := by
              rw [← mul_sum]
              exact mul_le_of_le_one_right h3 (hb.sum_le t h k z)
    _ = ρ * all k := by rw [← mul_sum, hseen1]; ring

open Classical in
/-- **The Blind Test**: a coin picks the setting, and somebody who sees only the moved outcome bets
on which setting it was. If the claim is true, one ever wins more than `1 / δ` times the stake with
a chance of at most `δ`. Nothing is assumed about the world: it may drift, remember and hide causes.
If the claim is only true up to the factor `ρ`, it costs `ρ` in each round. -/
theorem blind_test (hs : Sound coin world) (hρ : 0 < ρ) (hC : C.Holds world ρ) (hb : C.Fair bet)
    {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ (t : ℕ) (ht : t ≤ T),
      ρ ^ t / δ ≤ C.won coin bet t (upTo ht h)), probability (run coin world) T h ≤ δ := by
  exact seldom_rich hs.proper (Claim.pays_nonneg hs hb) hρ (Claim.pays_le hs hC hb) hδ T

/-! ## §2. The twin world -/

section Twin

variable (C : Claim A Y Z K) (coin : Coin A Y) (world : World A Y)

/-- The chance that the coin picks some setting of the kind `k`. -/
def Claim.all (t : ℕ) (h : Past A Y t) (k : K) : ℝ := ∑ a with C.kind t h a = k, coin t h a

/-- The chance to see `z` if one only knows the kind of the setting. -/
noncomputable def Claim.mean (t : ℕ) (h : Past A Y t) (k : K) (z : Z) : ℝ :=
  (∑ a with C.kind t h a = k, coin t h a * C.seen world t h a z) / C.all coin t h k

/-- **The Twin**: a world in which the claim is true, and which differs from the real one in nothing
that the claim does not speak of. -/
noncomputable def Claim.twin : World A Y := fun t h a y =>
  world t h a y * (C.mean coin world t h (C.kind t h a) (C.move t h a y) /
    C.seen world t h a (C.move t h a y))

/-- The bet of somebody who knows the world: Bayes' rule. -/
noncomputable def Claim.best : Bet A Y Z K := fun t h k z a =>
  coin t h a * C.seen world t h a z /
    ∑ a' with C.kind t h a' = k, coin t h a' * C.seen world t h a' z

variable {C coin world}

omit [Fintype Z] [DecidableEq K] in
theorem Claim.seen_pos (hs : Sound coin world) (t : ℕ) (h : Past A Y t) (a : A) (y : Y) :
    0 < C.seen world t h a (C.move t h a y) :=
  sum_pos (fun y _ => hs.world_pos t h a y) ⟨y, by simp⟩

omit [Fintype Z] [DecidableEq K] in
theorem Claim.seen_nonneg (hs : Sound coin world) (t : ℕ) (h : Past A Y t) (a : A) (z : Z) :
    0 ≤ C.seen world t h a z := sum_nonneg fun y _ => (hs.world_pos t h a y).le

omit [Fintype Z] [DecidableEq Z] in
theorem Claim.all_pos (hs : Sound coin world) (t : ℕ) (h : Past A Y t) (a : A) :
    0 < C.all coin t h (C.kind t h a) :=
  sum_pos (fun a _ => hs.coin_pos t h a) ⟨a, by simp⟩

omit [Fintype Z] in
theorem Claim.mix_pos (hs : Sound coin world) (t : ℕ) (h : Past A Y t) (a : A) (y : Y) :
    0 < ∑ a' with C.kind t h a' = C.kind t h a,
      coin t h a' * C.seen world t h a' (C.move t h a y) :=
  sum_pos' (fun a' _ => mul_nonneg (hs.coin_pos t h a').le (C.seen_nonneg hs t h a' _))
    ⟨a, by simp, mul_pos (hs.coin_pos t h a) (Claim.seen_pos hs t h a y)⟩

omit [Fintype Z] in
theorem Claim.mean_pos (hs : Sound coin world) (t : ℕ) (h : Past A Y t) (a : A) (y : Y) :
    0 < C.mean coin world t h (C.kind t h a) (C.move t h a y) :=
  div_pos (Claim.mix_pos hs t h a y) (Claim.all_pos hs t h a)

/-- What one may see after a setting, one may see after all others of its kind. This is so if `move`
can be undone. -/
def Claim.Reaches (C : Claim A Y Z K) : Prop :=
  ∀ t h a a', C.kind t h a = C.kind t h a' → ∀ y, ∃ y', C.move t h a' y' = C.move t h a y

omit [Fintype Z] in
/-- In the twin one sees the same after all settings of one kind. -/
theorem Claim.seen_twin (hs : Sound coin world) (hr : C.Reaches) (t : ℕ) (h : Past A Y t) (a : A)
    (z : Z) : C.seen (C.twin coin world) t h a z = C.mean coin world t h (C.kind t h a) z := by
  by_cases hz : ∃ y, C.move t h a y = z
  · obtain ⟨y, rfl⟩ := hz
    have h1 := (Claim.seen_pos (C := C) hs t h a y).ne'
    calc _ = ∑ y' with C.move t h a y' = C.move t h a y, world t h a y' *
          (C.mean coin world t h (C.kind t h a) (C.move t h a y) /
            C.seen world t h a (C.move t h a y)) :=
          sum_congr rfl fun y' hy => by rw [Claim.twin, (mem_filter.mp hy).2]
      _ = _ := by
          rw [← sum_mul]
          exact mul_div_cancel₀ _ h1
  · -- Nobody of this kind reaches `z`, so both sides are `0`.
    have h1 : ∀ a', C.kind t h a' = C.kind t h a → ∀ w : World A Y, C.seen w t h a' z = 0 :=
      fun a' ha w => sum_eq_zero fun y hy => by
        obtain ⟨y', hy'⟩ := hr t h a' a ha y
        exact absurd ⟨y', hy'.trans (mem_filter.mp hy).2⟩ hz
    rw [h1 a rfl, Claim.mean, sum_eq_zero, zero_div]
    exact fun a' ha => by rw [h1 a' (mem_filter.mp ha).2, mul_zero]

theorem Claim.sum_mean (hs : Sound coin world) (t : ℕ) (h : Past A Y t) (a : A) :
    ∑ z, C.mean coin world t h (C.kind t h a) z = 1 := by
  have h1 : ∀ a', ∑ z, C.seen world t h a' z = 1 := fun a' => by
    simpa [hs.world_sum] using (C.sum_seen world t h a' fun _ => 1).symm
  simp only [Claim.mean, ← sum_div]
  rw [sum_comm]
  simp only [← mul_sum, h1, mul_one]
  exact div_self (Claim.all_pos hs t h a).ne'

/-- **There Is a Twin**: it is a world like any other, and there the claim is true. -/
theorem Claim.twin_sound (hs : Sound coin world) (hr : C.Reaches) :
    Sound coin (C.twin coin world) ∧ C.Holds (C.twin coin world) 1 := by
  refine ⟨⟨hs.coin_pos, hs.coin_sum, fun t h a y => mul_pos (hs.world_pos t h a y)
    (div_pos (Claim.mean_pos hs t h a y) (Claim.seen_pos hs t h a y)), fun t h a => ?_⟩, ?_⟩
  · rw [← Claim.sum_mean (C := C) hs t h a,
      ← sum_congr rfl fun z _ => Claim.seen_twin hs hr t h a z]
    simpa using C.sum_seen (C.twin coin world) t h a fun _ => 1
  · intro t h a a' ha z
    rw [one_mul, Claim.seen_twin hs hr, Claim.seen_twin hs hr, ha]

omit [Fintype Z] in
theorem Claim.best_fair (hs : Sound coin world) : C.Fair (C.best coin world) where
  nonneg t h k z a := div_nonneg (mul_nonneg (hs.coin_pos t h a).le (C.seen_nonneg hs t h a z))
    (sum_nonneg fun a' _ => mul_nonneg (hs.coin_pos t h a').le (C.seen_nonneg hs t h a' z))
  sum_le t h k z := by
    simp only [Claim.best, ← sum_div]
    exact div_self_le_one _

omit [Fintype Z] in
/-- The best bet wins how much likelier the real world made what happened than the twin. -/
theorem Claim.pays_best (hs : Sound coin world) (t : ℕ) (h : Past A Y t) (o : A × Y) :
    C.pays coin (C.best coin world) t h o =
      run coin world t h o / run coin (C.twin coin world) t h o := by
  obtain ⟨a, y⟩ := o
  have h1 := (hs.coin_pos t h a).ne'
  have h2 := (hs.world_pos t h a y).ne'
  have h3 := (Claim.seen_pos (C := C) hs t h a y).ne'
  have h4 := (Claim.mix_pos (C := C) hs t h a y).ne'
  have h5 := (Claim.all_pos (C := C) hs t h a).ne'
  simp only [Claim.pays, Claim.best, run, Claim.twin, Claim.mean]
  rw [← Claim.all]
  field_simp

omit [Fintype Z] in
/-- **Blindness Costs Nothing**: somebody who knows the world and bets on the coin wins exactly the
likelihood ratio between the real world and the twin. No other evidence against the claim can be
expected to grow faster. -/
theorem won_best (hs : Sound coin world) : ∀ (t : ℕ) (h : Past A Y t),
    C.won coin (C.best coin world) t h =
      probability (run coin world) t h / probability (run coin (C.twin coin world)) t h
  | 0, _ => by simp [Claim.won, winnings, probability]
  | t + 1, h => by
    rw [Claim.won, winnings, ← Claim.won, won_best hs t, Claim.pays_best hs, probability,
      probability, mul_div_mul_comm]

end Twin

/-! ## §3. How many rounds one needs -/

section Rounds

variable {O : Type*} [Fintype O] {r q : Chances O} {e : ℝ}

/-- The second moment of the likelihood ratio grows by at most `1 + e` in each round. -/
private theorem second_moment (hq : ∀ t h o, 0 < q t h o)
    (he : ∀ t h, ∑ o, r t h o ^ 2 / q t h o ≤ 1 + e) (T : ℕ) :
    ∑ h, probability r T h ^ 2 / probability q T h ≤ (1 + e) ^ T := by
  induction T with
  | zero => simp [probability]
  | succ T ih =>
    have h0 : 0 ≤ 1 + e := le_trans (sum_nonneg fun o _ =>
      div_nonneg (sq_nonneg _) (hq 0 Fin.elim0 o).le) (he 0 Fin.elim0)
    have h1 : ∀ h : Fin (T + 1) → O, probability r (T + 1) h ^ 2 / probability q (T + 1) h =
        probability r (T + 1) h * (probability r (T + 1) h / probability q (T + 1) h) :=
      fun h => by ring
    simp only [h1]
    rw [sum_probability_succ]
    calc _ = ∑ h, probability r T h ^ 2 / probability q T h * ∑ o, r T h o ^ 2 / q T h o := by
          refine sum_congr rfl fun h _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun o _ => ?_
          rw [probability_snoc, probability_snoc]
          have := (run_pos hq T h).ne'
          have := (hq T h o).ne'
          field_simp
      _ ≤ ∑ h, probability r T h ^ 2 / probability q T h * (1 + e) :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (he T h)
            (div_nonneg (sq_nonneg _) (run_pos hq T h).le)
      _ ≤ (1 + e) ^ (T + 1) := by
          rw [← sum_mul, pow_succ]
          exact mul_le_mul_of_nonneg_right ih h0

/-- **Hard to Tell Apart**: two worlds give similar chances in each round. Then whatever seldom
happens in one of them cannot happen often in the other, unless one waits long enough. The chances
`q` need not add up to `1`. -/
theorem hard_to_tell (hq : ∀ t h o, 0 < q t h o)
    (he : ∀ t h, ∑ o, r t h o ^ 2 / q t h o ≤ 1 + e) {T : ℕ} (B : Finset (Fin T → O)) :
    (∑ h ∈ B, probability r T h) ^ 2 ≤ (1 + e) ^ T * ∑ h ∈ B, probability q T h := by
  have hq0 := fun h => run_pos hq T h
  calc _ ≤ (∑ h ∈ B, probability r T h ^ 2 / probability q T h) * ∑ h ∈ B, probability q T h :=
        sum_sq_le_sum_mul_sum_of_sq_le_mul _
          (fun h _ => div_nonneg (sq_nonneg _) (hq0 h).le) (fun h _ => (hq0 h).le)
          fun h _ => (div_mul_cancel₀ _ (hq0 h).ne').ge
    _ ≤ _ := mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (subset_univ B)
          fun h _ _ => div_nonneg (sq_nonneg _) (hq0 h).le).trans (second_moment hq he T))
        (sum_nonneg fun h _ => (hq0 h).le)

end Rounds

/-- How unlike the real world and the twin are in one round, if the claim is nearly true. -/
theorem Claim.twin_near (hs : Sound coin world) (hC : C.Holds world ρ) (t : ℕ)
    (h : Past A Y t) : ∑ o, run coin world t h o ^ 2 / run coin (C.twin coin world) t h o ≤
      1 + (ρ - 1) ^ 2 := by
  have h1 : ∀ a, ∑ y, run coin world t h (a, y) ^ 2 / run coin (C.twin coin world) t h (a, y) ≤
      coin t h a * (1 + (ρ - 1) ^ 2) := fun a => by
    set m : Z → ℝ := C.mean coin world t h (C.kind t h a) with hm
    set s : Z → ℝ := C.seen world t h a with hs'
    have hc := hs.coin_pos t h a
    have hkind : 0 < C.all coin t h (C.kind t h a) := Claim.all_pos hs t h a
    -- One sees `z` after `a` nearly as often as after the other settings of its kind.
    have hle : ∀ z, s z ≤ ρ * m z := fun z => by
      rw [hm, Claim.mean, mul_div_assoc', le_div_iff₀ hkind, Claim.all, mul_sum, mul_sum]
      refine sum_le_sum fun a' ha' => ?_
      nlinarith [hC t h a a' (mem_filter.mp ha').2.symm z, hs.coin_pos t h a']
    have hge : ∀ z, m z ≤ ρ * s z := fun z => by
      rw [hm, Claim.mean, div_le_iff₀ hkind, Claim.all, mul_sum]
      refine sum_le_sum fun a' ha' => ?_
      nlinarith [hC t h a' a (mem_filter.mp ha').2 z, hs.coin_pos t h a']
    have hs1 : ∑ z, s z = 1 := by
      simpa [hs.world_sum] using (C.sum_seen world t h a fun _ => 1).symm
    have hm1 : ∑ z, m z = 1 := Claim.sum_mean hs t h a
    have h2 : ∀ y, run coin world t h (a, y) ^ 2 / run coin (C.twin coin world) t h (a, y) =
        coin t h a * (world t h a y * (s (C.move t h a y) / m (C.move t h a y))) := fun y => by
      have h3 := (hs.world_pos t h a y).ne'
      have h4 : s (C.move t h a y) ≠ 0 := (Claim.seen_pos (C := C) hs t h a y).ne'
      have h5 : m (C.move t h a y) ≠ 0 := (Claim.mean_pos (C := C) hs t h a y).ne'
      simp only [run, Claim.twin, ← hm, ← hs']
      field_simp
    rw [sum_congr rfl fun y _ => h2 y, ← mul_sum, C.sum_seen world t h a fun z => s z / m z]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    calc ∑ z, s z * (s z / m z) ≤ ∑ z, (2 * s z - m z + (ρ - 1) ^ 2 * m z) := by
          refine sum_le_sum fun z _ => ?_
          have h6 : 0 ≤ s z := Claim.seen_nonneg hs t h a z
          rcases h6.eq_or_lt with h7 | h7
          · have h8 := hge z
            have h9 : 0 ≤ m z := div_nonneg (sum_nonneg fun a' _ =>
              mul_nonneg (hs.coin_pos t h a').le (Claim.seen_nonneg hs t h a' z)) hkind.le
            rw [← h7] at h8 ⊢
            have h10 : m z = 0 := le_antisymm (by linarith) h9
            simp [h10]
          · have h8 : 0 < m z := by
              have := hle z
              have h9 : 0 ≤ m z := div_nonneg (sum_nonneg fun a' _ =>
                mul_nonneg (hs.coin_pos t h a').le (Claim.seen_nonneg hs t h a' z)) hkind.le
              exact h9.lt_of_ne fun h10 => by rw [← h10, mul_zero] at this; linarith
            have hρ1 : 1 ≤ ρ := by
              by_contra hlt
              have := hle z
              have := hge z
              nlinarith [not_le.mp hlt, mul_pos h7 h8]
            have h9 : |s z - m z| ≤ (ρ - 1) * m z := by
              rw [abs_le]
              constructor
              · nlinarith [hge z, hle z]
              · linarith [hle z]
            have h10 : (s z - m z) ^ 2 ≤ ((ρ - 1) * m z) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h9 2
            rw [mul_div_assoc', div_le_iff₀ h8]
            nlinarith
      _ = 1 + (ρ - 1) ^ 2 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hs1, hm1]
          ring
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  rw [← sum_mul, hs.coin_sum, one_mul]

open Classical in
/-- **No Judge Is Faster**: let any judge look at `T` rounds and call the claim wrong after the
courses in `B`. If it is seldom unfair to a true claim, it seldom notices that the claim is wrong by
a small factor `ρ`, unless `T` is about `log (1 / δ) / (ρ - 1) ^ 2`. Here the settings may be chosen
in any way, even by looking at everything that happened before. -/
theorem no_judge_is_faster (hs : Sound coin world) (hr : C.Reaches) (hC : C.Holds world ρ) {δ : ℝ}
    {T : ℕ} (B : Finset (Past A Y T))
    (hB : ∀ world' : World A Y, Sound coin world' → C.Holds world' 1 →
      ∑ h ∈ B, probability (run coin world') T h ≤ δ) :
    (∑ h ∈ B, probability (run coin world) T h) ^ 2 ≤ (1 + (ρ - 1) ^ 2) ^ T * δ := by
  obtain ⟨h1, h2⟩ := Claim.twin_sound (C := C) hs hr
  exact (hard_to_tell h1.proper.pos (Claim.twin_near hs hC) B).trans
    (mul_le_mul_of_nonneg_left (hB _ h1 h2) (by positivity))

/-! ## §4. Claims that come late -/

section Late
variable {Θ : Type*} [Fintype Θ]

open Classical in
/-- **Late Claims**: one may look at everything first and choose the claims afterwards, if each of
them pays for its description. Let the shares of all claims that one could have made add up to at
most `1`. Then the chance that any true one among them is ever called wrong is at most `δ`. -/
theorem late_claims {r : Chances (A × Y)} (hr : Proper r)
    {pays : Θ → (t : ℕ) → Past A Y t → A × Y → ℝ} (h0 : ∀ θ t h o, 0 ≤ pays θ t h o)
    (h1 : ∀ θ t h, ∑ o, r t h o * pays θ t h o ≤ 1) {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ (θ : Θ) (t : ℕ) (ht : t ≤ T),
      1 / (share θ * δ) ≤ winnings (pays θ) t (upTo ht h)), probability r T h ≤ δ := by
  have hp := fun h => (probability_pos hr T h).le
  calc _ ≤ ∑ θ, ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ (t : ℕ) (ht : t ≤ T),
        1 / (share θ * δ) ≤ winnings (pays θ) t (upTo ht h)), probability r T h := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun h _ => ?_
        split_ifs with h2
        · obtain ⟨θ, h3⟩ := h2
          exact (le_of_eq (ite_eq_left h3).symm).trans (single_le_sum
            (f := fun θ => if ∃ (t : ℕ) (ht : t ≤ T), 1 / (share θ * δ) ≤
              winnings (pays θ) t (upTo ht h) then probability r T h else 0)
            (fun θ _ => by split_ifs <;> simp [hp h]) (mem_univ θ))
        · exact sum_nonneg fun θ _ => by split_ifs <;> simp [hp h]
    _ ≤ ∑ θ, share θ * δ := sum_le_sum fun θ _ => by
        simpa using seldom_rich hr (h0 θ) one_pos (h1 θ) (mul_pos (hs θ) hδ) T
    _ ≤ δ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left hδ.le hs1

end Late

/-! ## §5. The referee -/

section Referee

open Monitor Referee

variable {n : ℕ} {C : Claim (Fin n) Y Z K} {world : World (Fin n) Y}
  (weight : (t : ℕ) → Past (Fin n) Y t → Fin n → ℕ)
  (stake : (t : ℕ) → Past (Fin n) Y t → K → Z → Fin n → ℕ)

/-- A coin with whole numbers as weights. -/
noncomputable def coinOf : Coin (Fin n) Y := fun t h a => weight t h a / ∑ a', (weight t h a' : ℝ)

/-- What the referee is told about a round. -/
def Claim.round (C : Claim (Fin n) Y Z K) (t : ℕ) (h : Past (Fin n) Y t) (o : Fin n × Y) :
    Round n where
  coin := Vector.ofFn fun i => if C.kind t h i = C.kind t h o.1 then weight t h i else 0
  stake := Vector.ofFn fun i => if C.kind t h i = C.kind t h o.1 then
    stake t h (C.kind t h o.1) (C.move t h o.1 o.2) i else 0
  pick := o.1

/-- The referee's score after the past `h`. -/
def Claim.score (C : Claim (Fin n) Y Z K) : (t : ℕ) → Past (Fin n) Y t → Score
  | 0, _ => Score.one
  | t + 1, h => see (C.score t (Fin.init h)) (C.round weight stake t (Fin.init h) (h (Fin.last t)))

/-- The bet that the stakes stand for. Nobody who stakes nothing wins or loses. -/
noncomputable def Claim.betOf (C : Claim (Fin n) Y Z K) : Bet (Fin n) Y Z K := fun t h k z a =>
  let all := ∑ i with C.kind t h i = k, stake t h k z i
  if all = 0 then weight t h a / ∑ i with C.kind t h i = k, (weight t h i : ℝ)
  else stake t h k z a / (all : ℝ)

variable {weight stake}

omit [Fintype Y] [Fintype Z] [DecidableEq Z] in
theorem Claim.betOf_fair : C.Fair (C.betOf weight stake) where
  nonneg t h k z a := by
    unfold Claim.betOf
    dsimp only
    split_ifs <;> positivity
  sum_le t h k z := by
    unfold Claim.betOf
    dsimp only
    split_ifs
    · rw [← sum_div]
      exact div_self_le_one _
    · rw [← sum_div, Nat.cast_sum]
      exact div_self_le_one _

omit [Fintype Y] [Fintype Z] [DecidableEq Z] in
theorem Claim.score_holds (hw : ∀ t h a, 0 < weight t h a) : ∀ (t : ℕ) (h : Past (Fin n) Y t),
    (C.score weight stake t h).Holds (C.won (coinOf weight) (C.betOf weight stake) t h)
  | 0, _ => Score.one_holds
  | t + 1, h => by
    rw [Claim.score, Claim.won, winnings, ← Claim.won]
    have ih := Claim.score_holds hw t (Fin.init h)
    generalize Fin.init h = past at ih ⊢
    obtain ⟨a, y⟩ := h (Fin.last t)
    have hsum : ∀ f : Fin n → ℕ, total (Vector.ofFn fun i =>
        if C.kind t past i = C.kind t past a then f i else 0) =
        ∑ i with C.kind t past i = C.kind t past a, f i := fun f => by
      rw [total, List.sum_ofFn, sum_filter]
      exact sum_congr rfl fun i _ => by simp
    have hwa : (0 : ℝ) < weight t past a := Nat.cast_pos.mpr (hw t past a)
    have hall : (0 : ℝ) < ∑ i, (weight t past i : ℝ) :=
      sum_pos (fun i _ => Nat.cast_pos.mpr (hw t past i)) ⟨a, mem_univ a⟩
    have hkind : (0 : ℝ) < ∑ i with C.kind t past i = C.kind t past a, (weight t past i : ℝ) :=
      sum_pos (fun i _ => Nat.cast_pos.mpr (hw t past i)) ⟨a, by simp⟩
    simp only [see, Claim.round, hsum, Claim.pays, Claim.betOf, coinOf, ← sum_div]
    simp only [Vector.getElem_ofFn, Fin.getElem_fin, Fin.eta, ite_true]
    split_ifs with h1 h2 h2
    · convert ih using 1
      field_simp
    · rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 h2
      · exact absurd h3 (hw t past a).ne'
    · exact absurd (by rw [h2, zero_mul]) h1
    · convert ih.mul _ (Nat.pos_of_ne_zero h1) using 2
      push_cast
      have h3 : (∑ i with C.kind t past i = C.kind t past a,
          (stake t past (C.kind t past a) (C.move t past a y) i : ℝ)) ≠ 0 := by exact_mod_cast h2
      field_simp

open Classical in
/-- **The Referee Is Fair**: whatever the stakes are and however the world behaves, the program
ever calls a true claim wrong with a chance of at most `2 ^ (-bits)`. This is about the program
itself, with its rounding. -/
theorem wrong_le (hw : ∀ t h a, 0 < weight t h a) (hs : Sound (coinOf weight) world)
    (hC : C.Holds world 1) (bits T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past (Fin n) Y T => ∃ (t : ℕ) (ht : t ≤ T),
      wrong bits (C.score weight stake t (upTo ht h)) = true),
      probability (run (coinOf weight) world) T h ≤ 1 / 2 ^ bits := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hs.proper T h).le)
    (blind_test hs one_pos hC (Claim.betOf_fair (weight := weight) (stake := stake))
      (by positivity : (0 : ℝ) < 1 / 2 ^ bits) T)
  obtain ⟨t, ht, h1⟩ := (mem_filter.mp hh).2
  refine mem_filter.mpr ⟨mem_univ h, t, ht, ?_⟩
  simpa using Score.beats_sound (Claim.score_holds hw t _) Score.one_holds.2 h1

end Referee

end Rati.Market.Experiment
