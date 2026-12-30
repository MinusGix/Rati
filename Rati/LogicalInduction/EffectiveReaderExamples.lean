/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReader

/-!
# Examples of Boolean discount queries

For threshold and digit questions the size of the interval in `Room` matters.
Even if every finite subfamily has room, there need not be a single interval
for all of them. A single alternating predicate can also obstruct room.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

open Finset
open scoped Groups.Program
open Groups.Program (num_prim den_prim natAbs_prim)

variable {ι : Type*} {test : ι → ℚ → Bool} {c : ℚ}

/-- A fixed answer to each question throughout the interval suffices. -/
theorem thick_of_constant (v : ι → Bool)
    (same : ∀ i d, 0 < d → d < c → test i d = v i) : Thick test c := by
  intro S
  refine ⟨S.filter fun i => v i, fun l u lo lt hi => ?_⟩
  obtain ⟨d, ld, du⟩ := exists_between lt
  refine ⟨d, ld, du, ?_⟩
  simp [pattern, fun i => same i d (lo.trans ld) (du.trans hi)]

/-- One question cannot separate two adjacent open subintervals. -/
theorem Thick.straddles (h : Thick test c) (i : ι) {l t u : ℚ}
    (lo : 0 ≤ l) (lt : l < t) (tu : t < u) (hi : u ≤ c) :
    ∃ d e, l < d ∧ d < t ∧ t < e ∧ e < u ∧ test i d = test i e := by
  classical
  obtain ⟨b, hits⟩ := h {i}
  have one {x y : ℚ} (hx : 0 ≤ x) (xy : x < y) (hy : y ≤ c) :
      ∃ d, x < d ∧ d < y ∧ pattern test {i} d = b := by
    obtain ⟨a, xa, ay⟩ := exists_between xy
    obtain ⟨z, az, zy⟩ := exists_between ay
    obtain ⟨d, ad, dz, eq⟩ := hits a z (hx.trans_lt xa) az (zy.trans_le hy)
    exact ⟨d, xa.trans ad, dz.trans zy, eq⟩
  obtain ⟨d, ld, dt, hd⟩ := one lo lt (tu.le.trans hi)
  obtain ⟨e, te, eu, he⟩ := one (lo.trans lt.le) tu hi
  have mem : i ∈ pattern test {i} d ↔ i ∈ pattern test {i} e := by rw [hd, he]
  exact ⟨d, e, ld, dt, te, eu, Bool.eq_iff_iff.mpr (by simpa [pattern] using mem)⟩

/-- Query whether the current discount is below the selected threshold. -/
def threshold (t : ι → ℚ) (i : ι) (d : ℚ) : Bool := decide (d < t i)

theorem thick_threshold_iff (t : ι → ℚ) (c : ℚ) :
    Thick (threshold t) c ↔ ∀ i, 0 < t i → c ≤ t i := by
  constructor
  · intro h i pos
    by_contra! small
    obtain ⟨d, e, _, dt, te, _, eq⟩ := h.straddles i le_rfl pos small le_rfl
    simp [threshold, dt, not_lt.mpr te.le] at eq
  · intro h
    apply thick_of_constant (fun i => decide (0 < t i))
    intro i d pos small
    exact Bool.eq_iff_iff.mpr (by
      simp only [threshold, decide_eq_true_eq]
      exact ⟨pos.trans, fun ht => small.trans_le (h i ht)⟩)

theorem room_threshold_iff (t : ι → ℚ) :
    Room (threshold t) ↔ ∃ ε : ℚ, 0 < ε ∧ ∀ i, 0 < t i → ε ≤ t i := by
  constructor
  · rintro ⟨c, pos, _, h⟩
    exact ⟨c, pos, (thick_threshold_iff t c).mp h⟩
  · rintro ⟨ε, pos, h⟩
    exact ⟨min ε 1, lt_min pos one_pos, min_le_right _ _,
      (thick_threshold_iff t _).mpr fun i hi => (min_le_left _ _).trans (h i hi)⟩

theorem room_threshold_of_finite [Finite ι] (t : ι → ℚ) : Room (threshold t) := by
  let := Fintype.ofFinite ι
  let S := univ.filter fun i => 0 < t i
  apply (room_threshold_iff t).mpr
  by_cases h : S.Nonempty
  · obtain ⟨i, hi, least⟩ := S.exists_min_image t h
    exact ⟨t i, (mem_filter.mp hi).2, fun j hj => least j (mem_filter.mpr ⟨mem_univ j, hj⟩)⟩
  · exact ⟨1, one_pos, fun i hi => (h ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩).elim⟩

/-- Any family of exact equality tests has room. Each finite selection
excludes only finitely many discounts from its all-false pattern. -/
theorem room_equal (t : ι → ℚ) : Room (fun i d => decide (d = t i)) := by
  refine ⟨1, one_pos, le_rfl, fun S => ⟨∅, fun l u _ lt _ => ?_⟩⟩
  let T := insert u ((S.image t).filter (l < ·))
  have mem : u ∈ T := mem_insert_self _ _
  obtain ⟨m, hm, least⟩ := T.exists_min_image id ⟨u, mem⟩
  have lm : l < m := (mem_insert.mp hm).elim (fun eq => eq ▸ lt) (fun h => (mem_filter.mp h).2)
  obtain ⟨d, ld, dm⟩ := exists_between lm
  refine ⟨d, ld, dm.trans_le (least u mem), ?_⟩
  ext i
  simp only [pattern, mem_filter, decide_eq_true_eq, notMem_empty, iff_false]
  exact fun hi => dm.not_ge (least d (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_image.mpr ⟨i, hi.1, hi.2.symm⟩, ld⟩)))

theorem room_zero : Room (fun _ : Unit => fun d : ℚ => decide (d = 0)) :=
  room_equal (fun _ => 0)

/-- Successive reciprocal bands accumulate at zero. -/
def alternating (d : ℚ) : Bool := decide (⌊1 / |d|⌋₊ % 2 = 0)

private theorem abs_frac (d : ℚ) : |d| = (d.num.natAbs : ℚ) / d.den := by
  rw [Rat.abs_def, Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]

open Primrec in
theorem alternating_prim : Primrec alternating := by
  have step : Primrec fun d : ℚ => ⌊1 / |d|⌋₊ := by
    refine (nat_div.comp den_prim (natAbs_prim.comp num_prim)).of_eq fun d => ?_
    rw [abs_frac, one_div_div, Rat.natFloor_natCast_div_natCast]
  exact (Primrec.eq.comp (nat_mod.comp step (.const 2)) (.const 0)).decide

private theorem reciprocal_band {n : ℕ} {d : ℚ} (np : 0 < n)
    (lo : 1 / ((n : ℚ) + 1) < d) (hi : d < 1 / n) : ⌊1 / |d|⌋₊ = n := by
  have dp : 0 < d := lt_trans (by positivity) lo
  rw [abs_of_pos dp, Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ dp, mul_comm]
    exact ((lt_div_iff₀ (by positivity : (0 : ℚ) < n)).mp hi).le
  · rw [div_lt_iff₀ dp, mul_comm]
    exact (div_lt_iff₀ (by positivity : (0 : ℚ) < n + 1)).mp lo

theorem not_room_alternating : ¬ Room (fun _ : Unit => alternating) := by
  rintro ⟨c, pos, _, thick⟩
  obtain ⟨n, large⟩ := exists_nat_gt (1 / c)
  have np : (0 : ℚ) < n := lt_trans (by positivity) large
  have high : 1 / (n : ℚ) < c := by
    rw [div_lt_iff₀ np, mul_comm]
    exact (div_lt_iff₀ pos).mp large
  have dec (m : ℕ) (p : (0 : ℚ) < m) : 1 / ((m : ℚ) + 1) < 1 / m :=
    one_div_lt_one_div_of_lt p (by linarith)
  obtain ⟨d, e, ld, dt, te, eu, same⟩ := thick.straddles ()
    (by positivity) (dec (n + 1) (by positivity)) (by simpa using dec n np) high.le
  have a := reciprocal_band (n := n + 1) (by omega) ld dt
  have b := reciprocal_band (n := n) (by exact_mod_cast np) (by simpa using te) eu
  have parity : (n + 1) % 2 = 0 ↔ n % 2 = 0 := by
    simpa only [alternating, a, b, decide_eq_decide] using same
  omega

/-- Digit zero is the first binary place after the point. Dyadic discounts
use their terminating expansion. -/
def digit (k : ℕ) (d : ℚ) : Bool := decide (⌊2 ^ (k + 1) * |d|⌋₊ % 2 = 1)

open Primrec in
theorem digit_prim : Primrec₂ digit := by
  have pow : Primrec fun k : ℕ => (2 : ℕ) ^ k := by
    refine (nat_rec₁ (1 : ℕ) (nat_mul.comp₂ Primrec₂.right (Primrec₂.const 2))).of_eq ?_
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, ← ih]
  have step : Primrec fun p : ℕ × ℚ => ⌊2 ^ (p.1 + 1) * |p.2|⌋₊ := by
    refine (nat_div.comp (nat_mul.comp (pow.comp (succ.comp fst))
      (natAbs_prim.comp (num_prim.comp snd))) (den_prim.comp snd)).of_eq fun p => ?_
    rw [abs_frac, ← mul_div_assoc, ← Nat.cast_ofNat (R := ℚ),
      ← Nat.cast_pow, ← Nat.cast_mul, Rat.natFloor_natCast_div_natCast]
  exact (Primrec.eq.comp (nat_mod.comp step (.const 2)) (.const 1)).decide

private theorem digit_low (k : ℕ) {d : ℚ} (pos : 0 < d)
    (lo : d < 1 / 2 ^ (k + 1)) : digit k d = false := by
  rw [digit, abs_of_pos pos, Nat.floor_eq_zero.mpr (by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp lo)]
  rfl

private theorem digit_high (k : ℕ) {d : ℚ}
    (lo : 1 / 2 ^ (k + 1) < d) (hi : d < 2 / 2 ^ (k + 1)) : digit k d = true := by
  have pos : 0 < d := lt_trans (by positivity) lo
  have h : ⌊2 ^ (k + 1) * d⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by positivity), Nat.cast_one, one_add_one_eq_two, mul_comm]
    exact ⟨((div_lt_iff₀ (by positivity)).mp lo).le, (lt_div_iff₀ (by positivity)).mp hi⟩
  rw [digit, abs_of_pos pos, h]
  rfl

theorem thick_digit_iff (t : ι → ℕ) (c : ℚ) :
    Thick (fun i => digit (t i)) c ↔ ∀ i, c ≤ 1 / 2 ^ (t i + 1) := by
  constructor
  · intro h i
    by_contra! small
    have lt : 1 / (2 : ℚ) ^ (t i + 1) < 2 / 2 ^ (t i + 1) :=
      div_lt_div_of_pos_right one_lt_two (by positivity)
    obtain ⟨d, e, pos, dt, te, eu, eq⟩ := h.straddles i le_rfl
      (by positivity) (lt_min small lt) (min_le_left _ _)
    rw [digit_low (t i) pos dt, digit_high (t i) te (lt_min_iff.mp eu).2] at eq
    contradiction
  · intro h
    exact thick_of_constant (fun _ => false) fun i _ pos small =>
      digit_low (t i) pos (small.trans_le (h i))

/-- A family of digit positions has room exactly when the positions are bounded. -/
theorem room_digit_iff (t : ι → ℕ) :
    Room (fun i => digit (t i)) ↔ BddAbove (Set.range t) := by
  constructor
  · rintro ⟨c, pos, _, h⟩
    obtain ⟨k, large⟩ := pow_unbounded_of_one_lt (1 / c) one_lt_two
    refine ⟨k, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_contra! gt
    have small := (thick_digit_iff t c).mp h i
    have up : (2 : ℚ) ^ (t i + 1) ≤ 1 / c := by
      rw [le_div_iff₀ pos, mul_comm]
      exact (le_div_iff₀ (by positivity)).mp small
    exact (not_le_of_gt large) ((pow_le_pow_right₀ one_le_two (by omega)).trans up)
  · rintro ⟨k, bound⟩
    refine ⟨1 / 2 ^ (k + 1), by positivity,
      one_div_le_one_div_of_le one_pos (one_le_pow₀ one_le_two) |>.trans (by simp),
      (thick_digit_iff t _).mpr fun i => ?_⟩
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (bound (Set.mem_range_self i))))

theorem room_digit_of_finite [Finite ι] (t : ι → ℕ) : Room (fun i => digit (t i)) :=
  (room_digit_iff t).mpr (Set.finite_range t).bddAbove

theorem not_room_digit : ¬ Room digit := by
  intro h
  obtain ⟨k, bound⟩ := (room_digit_iff id).mp h
  exact (Nat.not_succ_le_self k) (bound (Set.mem_range_self (k + 1)))

/-- Parity of the reduced denominator gives two dense cells. -/
def evenDen (d : ℚ) : Bool := decide (d.den % 2 = 0)

theorem evenDen_prim : Primrec evenDen :=
  (Primrec.eq.comp (Primrec.nat_mod.comp den_prim (.const 2)) (.const 0)).decide

private theorem grid (b : ℕ) (hb : 1 < b) {l u : ℚ} (lo : 0 < l) (lt : l < u) :
    ∃ (d : ℚ) (k : ℕ), l < d ∧ d < u ∧ d.den ∣ b ^ k := by
  have h : 1 < (b : ℚ) := by exact_mod_cast hb
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (u - l)) h
  let N := b ^ k
  have pos : 0 < (N : ℚ) := by
    unfold N
    positivity
  have gap : 1 < N * (u - l) := by
    rw [show (N : ℚ) = (b : ℚ) ^ k from Nat.cast_pow b k]
    exact (div_lt_iff₀ (sub_pos.mpr lt)).mp hk
  let m := ⌊l * N⌋₊ + 1
  refine ⟨(m : ℚ) / N, k, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ pos, show (m : ℚ) = (⌊l * N⌋₊ : ℚ) + 1 from Nat.cast_succ _]
    exact Nat.lt_floor_add_one _
  · rw [div_lt_iff₀ pos, show (m : ℚ) = (⌊l * N⌋₊ : ℚ) + 1 from Nat.cast_succ _]
    linarith [Nat.floor_le (mul_pos lo pos).le]
  · have dvd := Rat.den_dvd m N
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at dvd
    exact Int.ofNat_dvd.mp dvd

/-- Both values occur in every open interval of positive discounts below one. -/
theorem evenDen_dense (a : Bool) {l u : ℚ} (lo : 0 < l) (lt : l < u) (hi : u < 1) :
    ∃ d : ℚ, l < d ∧ d < u ∧ evenDen d = a := by
  cases a with
  | false =>
    obtain ⟨d, k, ld, du, dvd⟩ := grid 3 (by decide) lo lt
    have odd : ¬ 2 ∣ d.den := fun h =>
      (by decide : 2 ≠ 1) (((by decide : Nat.Coprime 2 3).pow_right k).eq_one_of_dvd (h.trans dvd))
    exact ⟨d, ld, du, by simp [evenDen, ← Nat.dvd_iff_mod_eq_zero, odd]⟩
  | true =>
    obtain ⟨d, k, ld, du, dvd⟩ := grid 2 (by decide) lo lt
    have ne : d.den ≠ 1 := by
      intro h
      have p : (0 : ℚ) < d.num := (Rat.intCast_num_of_den_eq_one h).symm ▸ lo.trans ld
      have s : (d.num : ℚ) < 1 := (Rat.intCast_num_of_den_eq_one h).symm ▸ du.trans hi
      have p' : 0 < d.num := by exact_mod_cast p
      have s' : d.num < 1 := by exact_mod_cast s
      omega
    have even : d.den % 2 = 0 := by
      by_contra h
      have cop : Nat.Coprime 2 d.den := by
        unfold Nat.Coprime
        rw [Nat.gcd_rec, show d.den % 2 = 1 by omega]
        decide
      exact ne ((cop.symm.pow_right k).eq_one_of_dvd dvd)
    exact ⟨d, ld, du, by simp [evenDen, even]⟩

private theorem room_of_dense_false {q : ℚ → Bool}
    (hits : ∀ {l u : ℚ}, 0 < l → l < u → u < 1 → ∃ d, l < d ∧ d < u ∧ q d = false) :
    Room (fun _ : Unit => q) := by
  refine ⟨1, one_pos, le_rfl, fun S => ⟨∅, fun _ _ lo lt hi => ?_⟩⟩
  obtain ⟨d, ld, du, eq⟩ := hits lo lt hi
  exact ⟨d, ld, du, by simp [pattern, eq]⟩

theorem room_evenDen : Room (fun _ : Unit => evenDen) :=
  room_of_dense_false (evenDen_dense false)

/-- Any family of questions computed from the answers to a fixed finite selection
inherits room. -/
theorem Room.readout {κ : Type*} (room : Room test) (S : Finset ι)
    (f : κ → Finset ι → Bool) : Room (fun i d => f i (pattern test S d)) := by
  obtain ⟨c, pos, cap, h⟩ := room
  obtain ⟨b, hits⟩ := h S
  refine ⟨c, pos, cap, fun T => ⟨T.filter fun i => f i b, fun l u lo lt hi => ?_⟩⟩
  obtain ⟨d, ld, du, eq⟩ := hits l u lo lt hi
  exact ⟨d, ld, du, by rw [pattern, eq]⟩

/-- The first question reads denominator parity. The second flips that answer
on alternating reciprocal bands. Together they reveal the band parity. -/
def masked (b : Bool) (d : ℚ) : Bool :=
  bif b && alternating d then !evenDen d else evenDen d

open Primrec in
theorem masked_prim : Primrec₂ masked :=
  (Primrec.and.comp fst (alternating_prim.comp snd)).cond
    (Primrec.not.comp (evenDen_prim.comp snd)) (evenDen_prim.comp snd)

theorem masked_dense (b a : Bool) {l u : ℚ} (lo : 0 < l) (lt : l < u) (hi : u < 1) :
    ∃ d : ℚ, l < d ∧ d < u ∧ masked b d = a := by
  have pos := lo.trans lt
  let n := ⌊1 / u⌋₊
  have np : 0 < n := Nat.floor_pos.mpr ((le_div_iff₀ pos).mpr (by simpa using hi.le))
  have low : 1 / ((n : ℚ) + 1) < u := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one (1 / u))
  have high : u ≤ 1 / (n : ℚ) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ pos).mp (Nat.floor_le (by positivity : 0 ≤ 1 / u))
  let flip := b && decide (n % 2 = 0)
  obtain ⟨d, hd, du, eq⟩ := evenDen_dense (bif flip then !a else a)
    (lo.trans_le (le_max_left _ _)) (max_lt lt low) hi
  obtain ⟨ld, band⟩ := max_lt_iff.mp hd
  have sign : (b && alternating d) = flip := by
    rw [alternating, reciprocal_band np band (du.trans_le high)]
  refine ⟨d, ld, du, ?_⟩
  rw [masked, sign, eq]
  cases flip <;> simp

theorem room_masked (b : Bool) : Room (fun _ : Unit => masked b) :=
  room_of_dense_false (masked_dense b false)

theorem not_room_masked : ¬ Room masked := by
  intro room
  apply not_room_alternating
  have h := room.readout univ (fun (_ : Unit) s => decide (false ∈ s) ^^ decide (true ∈ s))
  convert h using 1
  funext _ d
  cases a : alternating d <;> cases e : evenDen d <;> simp [pattern, masked, a, e]

end Rati.LogicalInduction.Universal.Effective.Reader
