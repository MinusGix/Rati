/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.WhoAsks
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Finding the Right Scale

By `WhoAsks.lean` a simple world can look like noise if one looks at the wrong scale. This file asks
what shows that one gets closer to the right one.

* **§1 What a wrong scale shows.** A world repeats itself every `p` steps, up to any noise, and
  somebody believes in a beat of `h` steps. They learn exactly as much as from the greatest common
  divisor of `h` and `p` (`wrong_scale`). So if `p` is prime, all wrong scales together show nothing
  (`all_wrong_scales`), and `p - 1` is no better than any other. If `p` has parts that show
  something, one finds it piece by piece (`hint_divides`, `piece_by_piece`). A bell is a world
  where they all do (`leftover_bell`, `bell_shows`).
* **§2 Look briefly first.** If what one sees is smooth, few guesses are enough for a short look
  (`short_looks_forgive`). Each reading says how to count the turns up to the next one, and no
  search is needed (`sharpen_close`, `ladder_of_scales`, `doubling_clock`), if one does not wait too
  long (`how_long_to_wait`). After a long gap no number of readings helps (`gap_hides`).
* **§3 Rather too long than too short.** In any world of cells a time that is a bit longer than a
  good one is nearly as good (`bit_too_long`). A bit shorter can be as bad as it gets
  (`above_and_below`). Some worlds have the same rule at all doubles of a good scale
  (`twice_the_scale`).

## Background

§1 is the Chinese remainder theorem for noisy worlds. §2 is how astronomers count the turns of
pulsars, and how phase estimation works.

## What is not covered

In §1 one looks for a long time, namely for a common multiple of the two beats, and knows the law.
The errors in §2 are bounded and not random.
-/

namespace Rati.Market

open Finset
open scoped BigOperators

/-! ## §1. What a wrong scale shows -/

section Beat

variable {Y : Type*} [Fintype Y] {N h p : ℕ} {f : ℕ → Y → ℝ}

/-- A world with a beat of `p` steps: at the time `t` the outcome is `y` with the chance
`f (t % p) y`. Each of the first `N` times counts the same. -/
noncomputable def beat (N p : ℕ) (f : ℕ → Y → ℝ) (t : Fin N) (y : Y) : ℝ := f (t % p) y / N

/-- Somebody who believes in a beat of `h` steps looks at this. For `h = 1` they see nothing. -/
def phase (h : ℕ) (t : Fin N) : ℕ := t % h

/-- It matters only which situations a look can tell apart. -/
theorem leftover_congr {X C D : Type*} [Fintype X] [DecidableEq C] [DecidableEq D]
    (r : X → Y → ℝ) {f : X → C} {g : X → D} (h : ∀ x x', f x' = f x ↔ g x' = g x) :
    leftover r f = leftover r g := by
  simp only [leftover, expects, shows, h]

private theorem count_times (hh : 0 < h) (hp : 0 < p) (hN : h.lcm p ∣ N) {b c : ℕ} (hb : b < p)
    (hc : c < h) : ((range N).filter fun t => t % h = c ∧ t % p = b).card =
      if b ≡ c [MOD h.gcd p] then N / h.lcm p else 0 := by
  split_ifs with h1
  · let z := Nat.chineseRemainder' h1.symm
    have h2 : ∀ t, (t % h = c ∧ t % p = b) ↔ t ≡ z [MOD h.lcm p] := fun t => by
      rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
      have h3 := z.2.1
      have h4 := z.2.2
      simp only [Nat.ModEq, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hb] at h3 h4 ⊢
      rw [h3, h4]
    simp only [h2]
    obtain ⟨m, rfl⟩ := hN
    have h5 := Nat.lcm_pos hh hp
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ h5]
    simp
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t _ h2 => h1 ?_)
    have h3 : t ≡ c [MOD h] := by rw [Nat.ModEq, h2.1, Nat.mod_eq_of_lt hc]
    have h4 : t ≡ b [MOD p] := by rw [Nat.ModEq, h2.2, Nat.mod_eq_of_lt hb]
    exact (h4.of_dvd (Nat.gcd_dvd_right h p)).symm.trans (h3.of_dvd (Nat.gcd_dvd_left h p))

omit [Fintype Y] in
private theorem shows_beat (h0 : 0 < N) (hh : 0 < h) (hp : 0 < p) (hN : h.lcm p ∣ N) {c : ℕ}
    (hc : c < h) (y : Y) : shows (beat N p f) (phase h) c y =
      (∑ b ∈ (range p).filter fun b => b ≡ c [MOD h.gcd p], f b y) / h.lcm p := by
  have h1 : shows (beat N p f) (phase h) c y =
      ∑ t ∈ (range N).filter fun t => t % h = c, f (t % p) y / N := by
    rw [shows, sum_filter, sum_filter, ← Fin.sum_univ_eq_sum_range
      (fun t => if t % h = c then f (t % p) y / N else 0)]
    rfl
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have hl : ((h.lcm p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hh hp).ne'
  rw [h1, ← sum_fiberwise_of_maps_to (t := range p) (g := fun t => t % p)
    fun t _ => mem_range.mpr (Nat.mod_lt t hp), sum_filter, sum_div]
  refine sum_congr rfl fun b hb => ?_
  rw [filter_filter, sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2.2], sum_const,
    count_times hh hp hN (mem_range.mp hb) hc]
  split_ifs
  · rw [nsmul_eq_mul, Nat.cast_div hN hl]
    field_simp
  · simp

/-- **A Wrong Scale Shows What It Shares With the Right One**: in a world with a beat of `p` steps
and any noise, somebody who believes in a beat of `h` steps learns just as much as from the greatest
common divisor of `h` and `p`. -/
theorem wrong_scale (h0 : 0 < N) (hh : 0 < h) (hp : 0 < p) (hN : h.lcm p ∣ N) :
    leftover (beat N p f) (phase h) = leftover (beat N p f) (phase (h.gcd p)) := by
  have hg : 0 < h.gcd p := Nat.gcd_pos_of_pos_left p hh
  have h1 : (h.gcd p).lcm p = p := Nat.lcm_eq_right (Nat.gcd_dvd_right h p)
  have h2 : (h.gcd p).gcd p = h.gcd p := Nat.gcd_eq_left (Nat.gcd_dvd_right h p)
  have h3 : ∀ (t : Fin N) y, shows (beat N p f) (phase (h.gcd p)) (phase (h.gcd p) t) y =
      (∑ b ∈ (range p).filter fun b => b ≡ phase h t [MOD h.gcd p], f b y) / p := fun t y => by
    have h4 := shows_beat (f := f) h0 hg hp (by rw [h1]; exact (Nat.dvd_lcm_right h p).trans hN)
      (c := phase (h.gcd p) t) (Nat.mod_lt _ hg) y
    rw [h4, h1, h2]
    simp only [phase, Nat.ModEq, Nat.mod_mod, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left h p)]
  have hl : ((h.lcm p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hh hp).ne'
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [leftover, leftover]
  refine sum_congr rfl fun t _ => sum_congr rfl fun y _ => ?_
  have h4 := fun y => shows_beat (f := f) h0 hh hp hN (c := phase h t) (Nat.mod_lt _ hh) y
  rw [expects, expects]
  simp only [h3, h4, ← sum_div]
  rw [div_div_div_cancel_right₀ hl, div_div_div_cancel_right₀ hp0]

/-- **The Right Scale Is the Best One**: no other beat leaves less to be surprised by. -/
theorem right_scale_best (hf : ∀ b y, 0 ≤ f b y) (hf1 : ∀ b, ∑ y, f b y = 1) (h0 : 0 < N)
    (hh : 0 < h) (hp : 0 < p) (hN : h.lcm p ∣ N) :
    leftover (beat N p f) (phase p) ≤ leftover (beat N p f) (phase h) := by
  have hr : IsLaw (beat N p f) := by
    refine ⟨fun t y => div_nonneg (hf _ _) (Nat.cast_nonneg N), ?_⟩
    have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    simp [beat, ← sum_div, hf1, h1]
  let look : ℕ → Fin N → Fin N := fun h t => ⟨t % h, (Nat.mod_le _ _).trans_lt t.2⟩
  have h1 : ∀ h, leftover (beat N p f) (phase h) = leftover (beat N p f) (look h) := fun h =>
    leftover_congr _ fun t t' => by simp [look, phase]
  have h2 : look (h.gcd p) = fun t => look (h.gcd p) (look p t) := by
    funext t
    simp [look, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right h p)]
  rw [wrong_scale h0 hh hp hN, h1, h1, h2]
  exact leftover_mono hr (look p) (look (h.gcd p))

/-- **A Hint Divides the Truth**: if a prime beat shows anything at all, it is a part of the right
one. -/
theorem hint_divides {l : ℕ} (hl : l.Prime) (h0 : 0 < N) (hp : 0 < p) (hN : l.lcm p ∣ N)
    (h1 : leftover (beat N p f) (phase l) ≠ leftover (beat N p f) (phase 1)) : l ∣ p := by
  by_contra h2
  rw [wrong_scale h0 hl.pos hp hN, (Nat.Prime.coprime_iff_not_dvd hl).mpr h2] at h1
  exact h1 rfl

/-- **Piece by Piece**: let `p` be a product of different primes, none above `B`, each of which
shows something. Then `p` is the product of all primes up to `B` that show something. So one finds
`p` with `B` looks. -/
theorem piece_by_piece {B : ℕ} (hp : Squarefree p) (h0 : 0 < N) (hN : ∀ l ≤ B, l.lcm p ∣ N)
    (hB : ∀ l ∈ p.primeFactors, l ≤ B ∧
      leftover (beat N p f) (phase l) ≠ leftover (beat N p f) (phase 1)) [DecidablePred fun l =>
        l.Prime ∧ leftover (beat N p f) (phase l) ≠ leftover (beat N p f) (phase 1)] :
    ∏ l ∈ (range (B + 1)).filter fun l =>
      l.Prime ∧ leftover (beat N p f) (phase l) ≠ leftover (beat N p f) (phase 1), l = p := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp.ne_zero
  refine Eq.trans (prod_congr ?_ fun _ _ => rfl) (Nat.prod_primeFactors_of_squarefree hp)
  ext l
  rw [mem_filter, mem_range, Nat.mem_primeFactors]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, hint_divides h2 h0 hp0 (hN l (by lia)) h3, hp0.ne'⟩
  · intro h1
    obtain ⟨h2, h3⟩ := hB l (Nat.mem_primeFactors.mpr h1)
    exact ⟨by lia, h1.1, h3⟩

/-- What a part `h` of the beat `p` leaves open: the average entropy of what follows from each
phase. -/
theorem leftover_part (hf1 : ∀ b, ∑ y, f b y = 1) (h0 : 0 < N) (hp : 0 < p) (hh : h ∣ p)
    (hN : p ∣ N) : leftover (beat N p f) (phase h) = (∑ c ∈ range h, ∑ y,
      Real.negMulLog ((∑ b ∈ (range p).filter fun b => b % h = c, f b y) * (h / p))) / h := by
  have hh0 : 0 < h := Nat.pos_of_dvd_of_pos hh hp
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh0.ne'
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hl : h.lcm p = p := Nat.lcm_eq_right hh
  have hg : h.gcd p = h := Nat.gcd_eq_left hh
  have h1 : ∀ c < h, ∀ y, shows (beat N p f) (phase h) c y =
      (∑ b ∈ (range p).filter fun b => b % h = c, f b y) / p := fun c hc y => by
    rw [shows_beat h0 hh0 hp (by rwa [hl]) hc, hl, hg]
    simp only [Nat.ModEq, Nat.mod_eq_of_lt hc]
  have h2 : ∀ c < h, ((range p).filter fun b => b % h = c).card = p / h := fun c hc => by
    have h3 := count_times (N := p) hh0 hh0 (by rwa [Nat.lcm_self]) hc hc
    simpa [Nat.ModEq] using h3
  have h3 : ∀ c < h, ∀ y, expects (beat N p f) (phase h) c y =
      (∑ b ∈ (range p).filter fun b => b % h = c, f b y) * (h / p) := fun c hc y => by
    have h4 : ∑ y, shows (beat N p f) (phase h) c y = 1 / h := by
      simp only [h1 c hc]
      rw [← sum_div, sum_comm]
      simp only [hf1, sum_const, h2 c hc, nsmul_eq_mul, mul_one]
      rw [Nat.cast_div hh hhR]
      field_simp
    rw [expects, h4, h1 c hc]
    field_simp
  rw [leftover, sum_comm, sum_div, sum_comm]
  rw [← sum_fiberwise_of_maps_to (t := range h) (g := phase h)
    fun t _ => mem_range.mpr (Nat.mod_lt _ hh0)]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.mp hc
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2], ← sum_mul]
  change shows (beat N p f) (phase h) c y * _ = _
  rw [h3 c hc, h1 c hc, Real.negMulLog, one_div, Real.log_inv]
  field_simp

/-- A bell that rings every `p` steps. -/
def bell (b : ℕ) (y : Bool) : ℝ := if (b = 0) = (y = true) then 1 else 0

/-- For a bell, a part `h` of the right beat leaves the entropy of a ring that is `h` times as
likely as before, at one of `h` times. -/
theorem leftover_bell (h0 : 0 < N) (hp : 0 < p) (hh : h ∣ p) (hN : p ∣ N) :
    leftover (beat N p bell) (phase h) = Real.binEntropy (h / p) / h := by
  have hh0 : 0 < h := Nat.pos_of_dvd_of_pos hh hp
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh0.ne'
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : ∀ b, bell b false = 1 - bell b true := fun b => by by_cases h : b = 0 <;> simp [bell, h]
  rw [leftover_part (fun b => by rw [Fintype.sum_bool, h1]; ring) h0 hp hh hN]
  congr 1
  have h2 : ∀ c < h, ((range p).filter fun b => b % h = c).card = p / h := fun c hc => by
    have h3 := count_times (N := p) hh0 hh0 (by rwa [Nat.lcm_self]) hc hc
    simpa [Nat.ModEq] using h3
  have h3 : ∀ c < h, ∑ b ∈ (range p).filter fun b => b % h = c, bell b true =
      if c = 0 then 1 else 0 := fun c hc => by
    simp only [bell, eq_iff_iff, iff_true]
    rw [sum_ite_eq' _ 0 fun _ => (1 : ℝ)]
    simp [hp, eq_comm]
  have h4 : ∀ c < h, ∑ b ∈ (range p).filter fun b => b % h = c, bell b false =
      p / h - if c = 0 then 1 else 0 := fun c hc => by
    simp only [h1]
    rw [sum_sub_distrib, h3 c hc, sum_const, h2 c hc, nsmul_eq_mul, mul_one, Nat.cast_div hh hhR]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hh0) fun c hc hc0 => by
    rw [Fintype.sum_bool, h3 c (mem_range.mp hc), h4 c (mem_range.mp hc), ite_eq_right hc0]
    have h5 : ((p : ℝ) / h - 0) * (h / p) = 1 := by field_simp; ring
    rw [h5]
    simp]
  rw [Fintype.sum_bool, h3 0 hh0, h4 0 hh0, ite_eq_left rfl, one_mul,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  congr 2
  field_simp

/-- **A Bell Shows All Parts of Its Beat**: so for a bell one finds the beat piece by piece. -/
theorem bell_shows (h0 : 0 < N) (hp : 0 < p) (hh : h ∣ p) (h1 : 1 < h) (hN : p ∣ N) :
    leftover (beat N p bell) (phase h) < leftover (beat N p bell) (phase 1) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hhR : (1 : ℝ) < h := by exact_mod_cast h1
  have hle : (h : ℝ) ≤ p := by exact_mod_cast Nat.le_of_dvd hp hh
  rw [leftover_bell h0 hp hh hN, leftover_bell h0 hp (one_dvd p) hN]
  have ha : (0 : ℝ) < 1 / h := by positivity
  have hb : (0 : ℝ) < 1 - 1 / h := by rw [sub_pos, div_lt_one (by linarith)]; exact hhR
  have hx : (h : ℝ) / p ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpR).mpr hle⟩
  have h2 := Real.strictConcave_binEntropy.2 hx ⟨le_rfl, zero_le_one⟩
    (by positivity : (h : ℝ) / p ≠ 0) ha hb (by ring)
  simp only [smul_eq_mul, Real.binEntropy_zero, mul_zero, add_zero] at h2
  have h3 : 1 / (h : ℝ) * (h / p) = 1 / p := by field_simp
  rw [h3] at h2
  rw [Nat.cast_one, div_one, div_eq_inv_mul, ← one_div]
  exact h2

/-- So for a bell that rings every `2310` steps it is enough to look at `2`, `3`, `5`, `7` and `11`,
and the same holds for every product of different primes. -/
theorem bell_piece_by_piece {B : ℕ} (hp : Squarefree p) (h0 : 0 < N) (hN : ∀ l ≤ B, l.lcm p ∣ N)
    (hB : ∀ l ∈ p.primeFactors, l ≤ B) [DecidablePred fun l =>
      l.Prime ∧ leftover (beat N p bell) (phase l) ≠ leftover (beat N p bell) (phase 1)] :
    ∏ l ∈ (range (B + 1)).filter fun l =>
      l.Prime ∧ leftover (beat N p bell) (phase l) ≠ leftover (beat N p bell) (phase 1), l = p :=
  piece_by_piece hp h0 hN fun l hl => ⟨hB l hl, (bell_shows h0 (Nat.pos_of_ne_zero hp.ne_zero)
    (Nat.dvd_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl).one_lt
    ((Nat.dvd_lcm_right l p).trans (hN l (hB l hl)))).ne⟩

private theorem same_phases (H : Finset ℕ) (s t : ℕ) :
    (∀ h ∈ H, s % h = t % h) ↔ s % H.lcm id = t % H.lcm id := by
  induction H using Finset.induction_on with
  | empty => simp [Nat.mod_one]
  | insert h H _ ih =>
    rw [forall_mem_insert, ih, lcm_insert]
    exact Nat.modEq_and_modEq_iff_modEq_lcm

/-- **All Wrong Scales Together Are Noise**: let the right beat be a prime number `p`. Then somebody
who looks at any number of beats at once, none of which is a multiple of `p`, learns nothing. It
does not matter how close they are to `p`. -/
theorem all_wrong_scales (hp : p.Prime) (H : Finset ℕ) (hH : ∀ h ∈ H, 0 < h ∧ ¬p ∣ h)
    (h0 : 0 < N) (hN : (H.lcm id).lcm p ∣ N) :
    leftover (beat N p f) (fun t => fun h : H => phase h.1 t) =
      leftover (beat N p f) (phase 1) := by
  have h1 : leftover (beat N p f) (fun t => fun h : H => phase h.1 t) =
      leftover (beat N p f) (phase (H.lcm id)) := leftover_congr _ fun t t' => by
    rw [funext_iff]
    simpa [phase] using same_phases H t' t
  have h2 : 0 < H.lcm id := Nat.pos_of_ne_zero fun h => by
    obtain ⟨h, h3, h4⟩ := Finset.lcm_eq_zero_iff.mp h
    exact (hH h h3).1.ne' h4
  have h3 : ¬p ∣ H.lcm id := by
    clear h1 h2 hN
    induction H using Finset.induction_on with
    | empty => simpa using hp.one_lt.ne'
    | insert h H _ ih =>
      rw [lcm_insert]
      intro h1
      rcases (Nat.Prime.dvd_mul hp).mp (h1.trans (Nat.lcm_dvd_mul h (H.lcm id))) with h2 | h2
      · exact (hH h (mem_insert_self h H)).2 h2
      · exact ih (fun h h3 => hH h (mem_insert_of_mem h3)) h2
  rw [h1, wrong_scale h0 h2 hp.pos hN, Nat.gcd_comm, (Nat.Prime.coprime_iff_not_dvd hp).mpr h3]

end Beat

/-! ## §2. Look briefly first -/

section Turns

variable {t s δ ε η φ : ℝ}

/-- `x` is a whole number up to an error of `η`. For a hand on a dial, `x` turns look nearly like
none. -/
def Whole (η x : ℝ) : Prop := ∃ n : ℤ, |x - n| ≤ η

/-- **Short Looks Forgive a Wrong Scale**: let what one sees be a smooth function of `t φ`, such as
a slow wave. Then `n + 1` guesses for `φ` are enough for a look of the length `T`, and the number of
guesses that one needs grows with this length. -/
theorem short_looks_forgive {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f) (h0 : 0 ≤ φ)
    (h1 : φ ≤ 1) {n : ℕ} (hn : 0 < n) (T : ℝ) : ∃ j ≤ n, ∀ t, 0 ≤ t → t ≤ T →
      |f (t * φ) - f (t * (j / n))| ≤ K * T / (2 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := abs_sub_round (n * φ)
  have h3 : 0 ≤ round (n * φ) := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by positivity)
  have h4 : round (n * φ) ≤ n := by
    rw [round_eq, ← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    nlinarith
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h3
  rw [hj] at h2 h4
  refine ⟨j, by exact_mod_cast h4, fun t ht hT => ?_⟩
  have h5 := hf.dist_le_mul (t * φ) (t * (j / n))
  rw [Real.dist_eq, Real.dist_eq] at h5
  refine h5.trans ?_
  have h6 : t * φ - t * (j / n) = t * (n * φ - ((j : ℤ) : ℝ)) / n := by
    push_cast
    field_simp
  rw [h6, abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos hn0, mul_div_assoc (K : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ K.2
  rw [div_le_div_iff₀ hn0 (by positivity)]
  have h7 := mul_le_mul hT h2 (abs_nonneg _) (ht.trans hT)
  nlinarith

/-- A dial turns `φ` times in a unit of time, and one has a guess for `φ`. At the time `t` the hand
is at `r`. This is the new guess: the number of full turns is the one that fits the old guess. -/
noncomputable def sharpen (guess t r : ℝ) : ℝ := (r + round (t * guess - r)) / t

/-- **No Search Is Needed if the Old Guess Is Good Enough** to count the turns. Then a reading at
the time `t` with an error of `ε` turns gives `φ` up to `ε / t`, however large `t` is. -/
theorem sharpen_close {guess r : ℝ} (ht : 0 < t) (hg : |guess - φ| ≤ δ)
    (hr : Whole ε (t * φ - r)) (h : t * δ + ε < 1 / 2) : |sharpen guess t r - φ| ≤ ε / t := by
  obtain ⟨n, hn⟩ := hr
  have h1 : |t * guess - r - n| < 1 / 2 := by
    have h2 : t * guess - r - n = t * (guess - φ) + (t * φ - r - n) := by ring
    have h3 := abs_add_le (t * (guess - φ)) (t * φ - r - n)
    rw [abs_mul, abs_of_pos ht] at h3
    have h4 := mul_le_mul_of_nonneg_left hg ht.le
    rw [h2]
    linarith
  have h2 : round (t * guess - r) = n := by
    rw [round_eq_iff]
    have h3 := abs_lt.mp h1
    constructor <;> linarith
  have h3 : sharpen guess t r - φ = -(t * φ - r - n) / t := by
    rw [sharpen, h2]
    field_simp
    ring
  rw [h3, abs_div, abs_neg, abs_of_pos ht]
  exact div_le_div_of_nonneg_right hn ht.le

/-- The guesses that one gets from readings `r k` at the times `t k`. -/
noncomputable def guesses (guess : ℝ) (t r : ℕ → ℝ) : ℕ → ℝ
  | 0 => guess
  | k + 1 => sharpen (guesses guess t r k) (t k) (r k)

/-- **A Ladder of Scales**: if no reading comes too long after the one before it, then every reading
is as good as if one had counted all turns. -/
theorem ladder_of_scales {guess : ℝ} {t r : ℕ → ℝ} (ht : ∀ k, 0 < t k) (hg : |guess - φ| ≤ δ)
    (hr : ∀ k, Whole ε (t k * φ - r k)) (h0 : t 0 * δ + ε < 1 / 2)
    (h : ∀ k, t (k + 1) * (ε / t k) + ε < 1 / 2) (k : ℕ) :
    |guesses guess t r (k + 1) - φ| ≤ ε / t k := by
  induction k with
  | zero => exact sharpen_close (ht 0) hg (hr 0) h0
  | succ k ih => exact sharpen_close (ht (k + 1)) ih (hr (k + 1)) (h k)

/-- **Each Reading Doubles the Precision**: wait twice as long each time. If every reading is right
up to less than a sixth of a turn, then `k + 1` of them give `φ` up to `ε / 2 ^ k`. -/
theorem doubling_clock {guess : ℝ} {r : ℕ → ℝ} (hg : |guess - φ| ≤ 1 / 3) (he : ε < 1 / 6)
    (hr : ∀ k, Whole ε (2 ^ k * φ - r k)) (k : ℕ) :
    |guesses guess (fun k => 2 ^ k) r (k + 1) - φ| ≤ ε / 2 ^ k := by
  refine ladder_of_scales (fun k => by positivity) hg hr (by norm_num; linarith) (fun k => ?_) k
  have h1 : (2 : ℝ) ^ (k + 1) * (ε / 2 ^ k) = 2 * ε := by
    rw [pow_succ]
    field_simp
  rw [h1]
  linarith

/-- **How Long One May Wait**: let `d` be the difference between two speeds that fit all turns up to
the time `s`, and also the reading at the time `t`. Then they fit all turns up to `t`, too, if `t`
is less than `1 / η - 1` times as long as `s`, and not beyond. -/
theorem how_long_to_wait (hs : 0 < s) (ht : 0 < t) (h0 : 0 < η) (h1 : η < 1 / 2) :
    (∀ d : ℝ, |s * d| ≤ η → Whole η (t * d) → |t * d| ≤ η) ↔ t < (1 / η - 1) * s := by
  have h2 : t < (1 / η - 1) * s ↔ t * η < s * (1 - η) := by
    rw [← mul_lt_mul_iff_left₀ h0]
    have h3 : (1 / η - 1) * s * η = s * (1 - η) := by field_simp
    rw [h3]
  rw [h2]
  constructor
  · intro h
    by_contra h3
    have h4 := h ((1 - η) / t) ?_ ⟨1, ?_⟩
    · rw [mul_div_cancel₀ _ ht.ne', abs_of_pos (by linarith)] at h4
      linarith
    · rw [abs_of_nonneg (mul_nonneg hs.le (div_nonneg (by linarith) ht.le)), ← mul_div_assoc,
        div_le_iff₀ ht]
      linarith
    · rw [mul_div_cancel₀ _ ht.ne']
      simp [abs_of_pos h0]
  · rintro h d h3 ⟨n, hn⟩
    have h4 : |t * d| < 1 - η := by
      rw [abs_mul, abs_of_pos hs] at h3
      rw [abs_mul, abs_of_pos ht]
      have h5 : s * (t * |d|) < s * (1 - η) := by nlinarith
      exact lt_of_mul_lt_mul_left h5 hs.le
    have h5 : |(n : ℝ)| < 1 := by
      have h6 := abs_sub_abs_le_abs_sub (n : ℝ) (t * d)
      rw [abs_sub_comm] at h6
      linarith
    have h6 : n = 0 := by
      rw [← Int.cast_abs] at h5
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast h5)
    simpa [h6] using hn

/-- **A Gap Hides the Count**: let one look as often as one likes up to the time `s`, and again
around the time `t`, up to `s` before and after it. If all readings have an error of `η / 2`, then
nobody can tell `φ` from `φ + n / t`, for all `n` with `|n| s ≤ η t`. -/
theorem gap_hides (ht : 0 < t) {n : ℤ} (hn : |(n : ℝ)| * s ≤ η * t) {u : ℝ}
    (hu : |u| ≤ s ∨ |u - t| ≤ s) : Whole η (u * (φ + n / t) - u * φ) := by
  have key : ∀ v : ℝ, |v| ≤ s → |v * (n / t)| ≤ η := fun v hv => by
    rw [abs_mul, abs_div, abs_of_pos ht, ← mul_div_assoc, div_le_iff₀ ht]
    nlinarith [abs_nonneg (n : ℝ)]
  rcases hu with hu | hu
  · refine ⟨0, ?_⟩
    have h1 : u * (φ + n / t) - u * φ - ((0 : ℤ) : ℝ) = u * (n / t) := by push_cast; ring
    rw [h1]
    exact key u hu
  · refine ⟨n, ?_⟩
    have h1 : u * (φ + n / t) - u * φ - n = (u - t) * (n / t) := by
      field_simp
      ring
    rw [h1]
    exact key _ hu

end Turns

/-! ## §3. Rather too long than too short -/

section Reach

variable {I A : Type*}

/-- To know what a cell shows after `h` steps, it is enough to know `l` cells now. -/
def Reach (step : (I → A) → I → A) (h l : ℕ) : Prop :=
  ∀ i, ∃ S : Finset I, S.card ≤ l ∧ Settles (fun j (x : I → A) => x j) S fun x => step^[h] x i

variable {step : (I → A) → I → A}

/-- Two times that are easy make a third one that is not much harder. -/
theorem Reach.add {h k l m : ℕ} (h1 : Reach step h l) (h2 : Reach step k m) :
    Reach step (h + k) (l * m) := by
  classical
  intro i
  obtain ⟨S, hS, h3⟩ := h1 i
  choose T hT h4 using h2
  refine ⟨S.biUnion T, (card_biUnion_le_card_mul _ _ m fun j _ => hT j).trans
    (Nat.mul_le_mul_right m hS), fun x x' hx => ?_⟩
  simp only [Function.iterate_add_apply]
  exact h3 _ _ fun j hj => h4 j x x' fun j' hj' => hx j' (mem_biUnion.mpr ⟨j, hj, hj'⟩)

/-- **A Bit Too Long Is Nearly Right**: in any world of cells, if `l` cells are enough for `h`
steps, and `m` cells for a single step, then `l * m ^ k` cells are enough for `h + k` steps. So a
good time can be noticed from above. -/
theorem bit_too_long {h l m : ℕ} (h1 : Reach step h l) (h2 : Reach step 1 m) :
    ∀ k, Reach step (h + k) (l * m ^ k)
  | 0 => by simpa using h1
  | k + 1 => by
    rw [← add_assoc, pow_succ, ← mul_assoc]
    exact (bit_too_long h1 h2 k).add h2

/-- The rule of `later`: each cell becomes the sum of itself and its right neighbour. -/
def withNeighbour (x : ℕ → ZMod 2) (i : ℕ) : ZMod 2 := x i + x (i + 1)

theorem later_eq_iterate (x : ℕ → ZMod 2) : ∀ h, later h x = withNeighbour^[h] x
  | 0 => rfl
  | h + 1 => by
    rw [Function.iterate_succ_apply', ← later_eq_iterate x h]
    rfl

theorem reach_iff {h l : ℕ} : Reach withNeighbour h l ↔ 2 ^ (Nat.digits 2 h).sum ≤ l := by
  simp only [Reach, ← later_eq_iterate, time_scales, forall_const]

/-- **A Bit Too Short Is Noise**: here `2 ^ k` steps need two cells, and `j` steps more need at most
`2 * 2 ^ j`, whatever `k` is. One step less needs `2 ^ k`. So from below nothing shows that a good
time is near. -/
theorem above_and_below (k j : ℕ) : Reach withNeighbour (2 ^ k + j) (2 * 2 ^ j) ∧
    ∀ l, Reach withNeighbour (2 ^ k - 1) l ↔ 2 ^ k ≤ l := by
  constructor
  · refine bit_too_long (fun i => ?_) (reach_iff.mpr (by simp)) j
    simpa only [later_eq_iterate] using (good_times (l := 2) k i).mpr le_rfl
  · intro l
    have h1 := fun i => bad_times (l := l) k i
    simp only [later_eq_iterate] at h1
    exact ⟨fun h => (h1 0).mp (h 0), fun h i => (h1 i).mpr h⟩

/-- **The Same Rule at Twice the Scale**: somebody who sees only every second cell in every second
frame sees a world with the same rule. So whoever has found one good time knows its doubles. -/
theorem twice_the_scale (x : ℕ → ZMod 2) (a : ℕ) : ∀ h i,
    later (2 * h) x (a + 2 * i) = later h (fun i => x (a + 2 * i)) i
  | 0, i => rfl
  | h + 1, i => by
    have h1 : ∀ b c d : ZMod 2, b + c + (c + d) = b + d := by decide
    have h2 : a + 2 * (i + 1) = a + 2 * i + 1 + 1 := by ring
    change later (2 * h) x (a + 2 * i) + later (2 * h) x (a + 2 * i + 1) +
      (later (2 * h) x (a + 2 * i + 1) + later (2 * h) x (a + 2 * i + 1 + 1)) =
        later h (fun i => x (a + 2 * i)) i + later h (fun i => x (a + 2 * i)) (i + 1)
    rw [h1, ← h2, twice_the_scale x a h i, twice_the_scale x a h (i + 1)]

end Reach

end Rati.Market
