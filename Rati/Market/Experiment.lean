/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Monitor
import Rati.Market.RefereeCore
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Rati.Market.Experiment

open Finset
open scoped BigOperators

variable {A Y Z K : Type*}

/-- Everything so far: what one did in each round, and what came out. -/
abbrev Past (A Y : Type*) (t : ℕ) := Fin t → A × Y

/-- With which chance one picks each setting. One may look at the past. -/
abbrev Coin (A Y : Type*) := (t : ℕ) → Past A Y t → A → ℝ

/-- With which chance each outcome follows on a setting. The world may look at the past. -/
abbrev World (A Y : Type*) := (t : ℕ) → Past A Y t → A → Y → ℝ

/-- First the coin is tossed, and then the world answers. -/
def run (coin : Coin A Y) (world : World A Y) : Chances (A × Y) :=
  fun t h o => coin t h o.1 * world t h o.1 o.2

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
    (t : ℕ) → Past A Y t → ℝ
  | 0, _ => 1
  | t + 1, h => C.won coin bet t (Fin.init h) * C.pays coin bet t (Fin.init h) (h (Fin.last t))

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

omit [Fintype Z] [DecidableEq Z] in
theorem Claim.won_nonneg (hs : Sound coin world) (hb : C.Fair bet) : ∀ t h, 0 ≤ C.won coin bet t h
  | 0, _ => zero_le_one
  | t + 1, _ => mul_nonneg (Claim.won_nonneg hs hb t _) (Claim.pays_nonneg hs hb t _ _)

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
  have hK : Evidence (run coin world) fun t h => C.won coin bet t h / ρ ^ t :=
    { start := fun h => by simp [Claim.won]
      nonneg := fun t h => div_nonneg (Claim.won_nonneg hs hb t h) (by positivity)
      fair := fun t h => by
        have h1 : ∀ o, run coin world t h o * (C.won coin bet (t + 1) (Fin.snoc h o) / ρ ^ (t + 1)) =
            C.won coin bet t h / ρ ^ (t + 1) *
              (run coin world t h o * C.pays coin bet t h o) := fun o => by
          simp only [Claim.won, Fin.init_snoc, Fin.snoc_last]
          ring
        simp only [h1, ← mul_sum]
        refine (mul_le_mul_of_nonneg_left (Claim.pays_le hs hC hb t h)
          (div_nonneg (Claim.won_nonneg hs hb t h) (by positivity))).trans (le_of_eq ?_)
        rw [pow_succ]
        field_simp }
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hs.proper T h).le) (truth_survives hs.proper hK hδ T)
  obtain ⟨t, ht, h1⟩ := (mem_filter.mp hh).2
  refine mem_filter.mpr ⟨mem_univ h, t, ht, ?_⟩
  have h2 : 0 < ρ ^ t := by positivity
  rw [le_div_iff₀ h2, one_div, ← div_eq_inv_mul]
  exact h1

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
  coin t h a * C.seen world t h a z / ∑ a' with C.kind t h a' = k, coin t h a' * C.seen world t h a' z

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
  · rw [← Claim.sum_mean (C := C) hs t h a, ← sum_congr rfl fun z _ => Claim.seen_twin hs hr t h a z]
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
  | 0, _ => by simp [Claim.won, probability]
  | t + 1, h => by
    rw [Claim.won, won_best hs t, Claim.pays_best hs, probability, probability, mul_div_mul_comm]

end Twin

/-! ## §3. How many rounds one needs -/

section Rounds

variable {O : Type*} [Fintype O] {r q : Chances O} {e : ℝ}

/-- The second moment of the likelihood ratio grows by at most `1 + e` in each round. -/
private theorem second_moment (hq : Proper q)
    (he : ∀ t h, ∑ o, r t h o ^ 2 / q t h o ≤ 1 + e) (T : ℕ) :
    ∑ h, probability r T h ^ 2 / probability q T h ≤ (1 + e) ^ T := by
  induction T with
  | zero => simp [probability]
  | succ T ih =>
    have h0 : 0 ≤ 1 + e := le_trans (sum_nonneg fun o _ =>
      div_nonneg (sq_nonneg _) (hq.pos 0 Fin.elim0 o).le) (he 0 Fin.elim0)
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
          have := (probability_pos hq T h).ne'
          have := (hq.pos T h o).ne'
          field_simp
      _ ≤ ∑ h, probability r T h ^ 2 / probability q T h * (1 + e) :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (he T h)
            (div_nonneg (sq_nonneg _) (probability_pos hq T h).le)
      _ ≤ (1 + e) ^ (T + 1) := by
          rw [← sum_mul, pow_succ]
          exact mul_le_mul_of_nonneg_right ih h0

/-- **Hard to Tell Apart**: two worlds give similar chances in each round. Then whatever seldom
happens in one of them cannot happen often in the other, unless one waits long enough. -/
theorem hard_to_tell (hq : Proper q)
    (he : ∀ t h, ∑ o, r t h o ^ 2 / q t h o ≤ 1 + e) {T : ℕ} (B : Finset (Fin T → O)) :
    (∑ h ∈ B, probability r T h) ^ 2 ≤ (1 + e) ^ T * ∑ h ∈ B, probability q T h := by
  have hq0 := fun h => probability_pos hq T h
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
  exact (hard_to_tell h1.proper (Claim.twin_near hs hC) B).trans
    (mul_le_mul_of_nonneg_left (hB _ h1 h2) (by positivity))

/-! ## §4. The referee -/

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
    rw [Claim.score, Claim.won]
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

/-! ## §5. What is missing -/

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

end Missing

end Rati.Market.Experiment
