/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Bridge.ApproximateMemory
public import Rati.Bridge.PreferenceMemory
public import Rati.Physics.StreamClock
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.ModEq

/-!
# When can the tail of a preference be forgotten?

A sharp bound for decreasing value per use and an obstruction for
arbitrarily fine increments of exposure. See `docs/APPROXIMATE_MEMORY.md`.
-/

@[expose] public section

namespace Rati.Bridge.ApproximateMemory

open Rati.Physics Rati.Bridge.TemporalCompression

/-- Each long run of the same symbol shares a state with a short one.
The update has no external clock. -/
theorem short_history {X : Type} {n : ℕ} {store : List X → Fin (n + 1)}
    (u : Updatable store) (x : X) (j : ℕ) :
    ∃ i ≤ n, store (List.replicate i x) = store (List.replicate j x) := by
  obtain ⟨step, hs⟩ := u
  let g := fun m => step m x
  have visits (t : ℕ) : store (List.replicate t x) = g^[t] (store []) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [List.replicate_succ', hs, ih, Function.iterate_succ_apply']
  obtain ⟨i, hi, hit⟩ := Stream.Reader.short_run g (store []) j
  rw [Fintype.card_fin] at hi
  exact ⟨i, Nat.le_of_lt_succ hi, by rw [visits, visits, hit]⟩

section Uses

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Only a true observation consumes a use. -/
def uses (r : ℕ → R) (h : List Bool) := r (h.count true)

/-- An arbitrary sequence of values admits a bounded register exactly
when the tail has small variation within each phase of a finite cycle. -/
theorem phase_iff (r : ℕ → R) {ε : R} (pos : 0 ≤ ε) (n : ℕ) :
    (∃ store : List Bool → Fin (n + 1), Updatable store ∧ Within (offer (uses r)) ε store) ↔
      ∃ a p : ℕ, 0 < p ∧ a + p ≤ n + 1 ∧
        ∀ i j, a ≤ i → a ≤ j → i ≡ j [MOD p] → r i ≤ r j + 2 * ε := by
  constructor
  · rintro ⟨store, u, ok⟩
    obtain ⟨a, ha, hit⟩ := short_history u true (n + 1)
    let p := n + 1 - a
    have ap : a + p = n + 1 := by omega
    refine ⟨a, p, by omega, ap.le, ?_⟩
    let s (i : ℕ) := store (List.replicate i true)
    have cycle (i : ℕ) (hi : a ≤ i) : s i = s (i + p) := by
      have eq := u.append hit (List.replicate (i - a) true)
      rw [← List.replicate_add, ← List.replicate_add, show a + (i - a) = i by omega,
        show n + 1 + (i - a) = i + p by omega] at eq
      exact eq
    have later (i j : ℕ) (hi : a ≤ i) (le : i ≤ j) (eq : i ≡ j [MOD p]) : s i = s j := by
      obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add le).mp eq
      clear le eq
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact ih.trans (cycle _ (by omega))
    intro i j hi hj eq
    have same : store (List.replicate i true) = store (List.replicate j true) := by
      rcases le_total i j with le | le
      · exact later i j hi le eq
      · exact (later j i hj le eq.symm).symm
    have close := (safe_offer_iff _ _ _).mp ((within_iff u _ _).mp ok) _ _ same []
    simpa [uses] using close
  · rintro ⟨a, p, hp, size, narrow⟩
    let code (i : ℕ) := if i < a then i else a + i % p
    have bound (i : ℕ) : code i < n + 1 := by
      have := Nat.mod_lt i hp
      unfold code
      split <;> omega
    let store (h : List Bool) : Fin (n + 1) := ⟨_, bound (h.count true)⟩
    have cases' {i j : ℕ} (eq : code i = code j) : i = j ∨ a ≤ i ∧ a ≤ j ∧ i ≡ j [MOD p] := by
      unfold code at eq
      change i = j ∨ a ≤ i ∧ a ≤ j ∧ i % p = j % p
      split_ifs at eq <;> omega
    have u : Updatable store := by
      apply (updatable_iff store).mpr
      intro h k eq x
      apply Fin.ext
      change code ((h ++ [x]).count true) = code ((k ++ [x]).count true)
      rw [List.count_append, List.count_append]
      rcases cases' (i := h.count true) (j := k.count true) (congrArg Fin.val eq) with e | ⟨hi,hj,e⟩
      · rw [e]
      · unfold code
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show
          (h.count true + [x].count true) % p = (k.count true + [x].count true) % p from
            e.add_right _]
    refine ⟨store, u, (within_iff u _ _).mpr ((safe_offer_iff _ _ _).mpr ?_)⟩
    intro h k eq z
    simp only [uses, List.count_append]
    rcases cases' (i := h.count true) (j := k.count true) (congrArg Fin.val eq) with e | ⟨hi,hj,e⟩
    · rw [e]
      exact le_add_of_nonneg_right (by positivity)
    · exact narrow _ _ (by omega) (by omega) (e.add_right _)

/-- For nonincreasing prices of the next use, the first n counts and
one tail state are optimal among all machines with n+1 states. -/
theorem uses_iff (r : ℕ → R) (decreasing : Antitone r) (ε : R) (n : ℕ) :
    (∃ store : List Bool → Fin (n + 1), Updatable store ∧ Within (offer (uses r)) ε store) ↔
      ∀ j, r n ≤ r j + 2 * ε := by
  constructor
  · rintro ⟨store, u, ok⟩ j
    obtain ⟨i, hi, same⟩ := short_history u true j
    have close := (safe_offer_iff _ _ _).mp ((within_iff u _ _).mp ok) _ _ same []
    exact (decreasing hi).trans (by simpa [uses] using close)
  · intro tail
    have u : Updatable (Satiation.counter n) := ⟨_, Satiation.counter_step n⟩
    refine ⟨_, u, (within_iff u _ _).mpr ((safe_offer_iff _ _ _).mpr ?_)⟩
    intro h k eq z
    have same : n - h.count true = n - k.count true := congrArg Fin.val eq
    simp only [uses, List.count_append]
    by_cases long : n ≤ h.count true
    · exact (decreasing (long.trans (Nat.le_add_right _ _))).trans (tail _)
    · rw [show h.count true = k.count true by omega]
      linarith only [tail n]

/-- A positive tolerance is achievable exactly when some tail has
oscillation at most twice that tolerance. -/
theorem fading_iff (r : ℕ → R) (decreasing : Antitone r) (ε : R) :
    (∃ n, ∃ store : List Bool → Fin (n + 1), Updatable store ∧ Within (offer (uses r)) ε store) ↔
      ∃ n, ∀ j, r n ≤ r j + 2 * ε :=
  exists_congr fun n => uses_iff r decreasing ε n

end Uses

/-- Example with no final use of positive value. -/
def marginal (n : ℕ) : ℚ := 1 / (n + 1 : ℚ)

theorem marginal_iff (ε : ℚ) (n : ℕ) :
    (∃ store : List Bool → Fin (n + 1), Updatable store ∧ Within (offer (uses marginal)) ε store) ↔
      marginal n ≤ 2 * ε := by
  have dec : Antitone marginal := by
    intro i j h
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr h) _
  rw [uses_iff _ dec]
  constructor
  · intro tail
    by_contra! lt
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
    exact (not_lt_of_ge (tail j)) (by unfold marginal at *; linarith only [hj])
  · intro bound j
    exact bound.trans (le_add_of_nonneg_left (by unfold marginal; positivity))

theorem marginal_finite {ε : ℚ} (h : 0 < ε) :
    ∃ n, ∃ store : List Bool → Fin (n + 1),
      Updatable store ∧ Within (offer (uses marginal)) ε store := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 2 * ε by positivity)
  exact ⟨n, (marginal_iff ε n).mpr hn.le⟩

/-- A timestamp increment can be arbitrarily small. -/
abbrev Duration := {d : ℚ // 0 ≤ d}

def elapsed (h : List Duration) : ℚ := (h.map Subtype.val).sum

def exposure (h : List Duration) : ℚ := min 1 (elapsed h)

private theorem elapsed_nonneg (h : List Duration) : 0 ≤ elapsed h := by
  induction h with
  | nil => simp [elapsed]
  | cons x h ih => simpa [elapsed] using add_nonneg x.property ih

private theorem exposure_nonneg (h : List Duration) : 0 ≤ exposure h :=
  le_min zero_le_one (elapsed_nonneg h)

/-- Once merged, two exact trajectories never move further apart. -/
theorem exposure_close {h k : List Duration} {δ : ℚ} (pos : 0 ≤ δ)
    (close : exposure h ≤ exposure k + δ) (z : List Duration) :
    exposure (h ++ z) ≤ exposure (k ++ z) + δ := by
  have add (a : List Duration) : elapsed (a ++ z) = elapsed a + elapsed z := by
    simp [elapsed]
  have hz := elapsed_nonneg z
  simp only [exposure, add, min_def] at *
  split_ifs at * <;> linarith

/-- A finite grid works if the suffix is supplied intact at readout. -/
theorem exposure_once {ε : ℚ} (pos : 0 < ε) :
    (delayed (offer exposure) ε).FitsIn (⌊1 / (2 * ε)⌋₊ + 1) := by
  have width : 0 < 2 * ε := by positivity
  let grid (h : List Duration) : Fin (⌊1 / (2 * ε)⌋₊ + 1) :=
    ⟨⌊exposure h / (2 * ε)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (min_le_left _ _) width.le))⟩
  refine ⟨grid, (delayed_iff _ _ _).mpr ((safe_offer_iff _ _ _).mpr ?_)⟩
  intro h k eq
  apply exposure_close width.le
  have same : ⌊exposure h / (2 * ε)⌋₊ = ⌊exposure k / (2 * ε)⌋₊ := congrArg Fin.val eq
  have hi := Nat.lt_floor_add_one (exposure h / (2 * ε))
  rw [same] at hi
  have lo := Nat.floor_le (div_nonneg (exposure_nonneg k) width.le)
  have lt := hi.trans_le (add_le_add_left lo 1)
  rw [show exposure k / (2 * ε) + 1 = (exposure k + 2 * ε) / (2 * ε) by
    rw [add_div, div_self width.ne']] at lt
  exact ((div_lt_div_iff_of_pos_right width).mp lt).le

private theorem repeated (t : ℕ) (x : Duration) :
    exposure (List.replicate t x) = min 1 (t * x.val) := by
  simp [exposure, elapsed, List.sum_replicate, nsmul_eq_mul]

/-- Every finite online memory does as badly in the worst case as
ignoring the input and using the midpoint of the full range. -/
theorem exposure_online_iff (ε : ℚ) (n : ℕ) :
    (∃ store : List Duration → Fin (n + 1), Updatable store ∧ Within (offer exposure) ε store) ↔
      1 ≤ 2 * ε := by
  constructor
  · rintro ⟨store, u, ok⟩
    by_contra! small
    have gap := sub_pos.mpr small
    obtain ⟨j, hj⟩ := exists_nat_gt ((n : ℚ) / (1 - 2 * ε))
    have denom : 0 < (j : ℚ) + 1 := by positivity
    let x : Duration := ⟨1 / (j + 1 : ℚ), by positivity⟩
    obtain ⟨i, hi, same⟩ := short_history u x (j + 1)
    have close := (safe_offer_iff _ _ _).mp ((within_iff u _ _).mp ok) _ _ same.symm []
    simp only [List.append_nil, repeated] at close
    have full : ((j + 1 : ℕ) : ℚ) * x.val = 1 := by
      simp [x, denom.ne']
    rw [full, min_self] at close
    have low : (i : ℚ) * x.val < 1 - 2 * ε := by
      change (i : ℚ) * (1 / (j + 1 : ℚ)) < _
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ denom]
      linarith only [Nat.cast_le (α := ℚ) |>.mpr hi, (div_lt_iff₀ gap).mp hj, gap]
    exact (not_lt_of_ge close) (by linarith only [(min_le_right 1 _).trans_lt low])
  · intro large
    have u : Updatable (fun _ : List Duration => (0 : Fin (n + 1))) :=
      ⟨fun s _ => s, fun _ _ => rfl⟩
    refine ⟨_, u, (within_iff u _ _).mpr ((safe_offer_iff _ _ _).mpr ?_)⟩
    intro h k _ z
    exact (min_le_left _ _).trans (large.trans (le_add_of_nonneg_left (exposure_nonneg _)))

end Rati.Bridge.ApproximateMemory
