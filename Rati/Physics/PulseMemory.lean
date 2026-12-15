/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.Stream

/-!
# Exact memory at the shortest reliable horizon

With e erasures and f wrong reports, e+2f+1 separate sources suffice.
We construct one reader attaining the minimum number of states at every
tick, allowing even its competitors to use a clock.
-/

@[expose] public section

namespace Rati.Physics.Stream

def horizon (e f : ℕ) := e + 2 * f + 1

/-- Once the threshold cannot be reached, merge all losing counts. -/
def floorCount (e f t : ℕ) := t - (e + f + 1)

def score (e f : ℕ) (xs : Log) : ℕ :=
  min (f + 1) (max (floorCount e f xs.length) (xs.count (some true)))

/-- The number of different states required after t reports. -/
def profile (e f t : ℕ) := min t (f + 1) - floorCount e f t + 1

/-- One register, with the time supplied by the schedule. -/
def counter (e f : ℕ) : Reader (Fin (f + 2)) where
  start := 0
  step t s a :=
    ⟨min (f + 1) (max (floorCount e f (t + 1))
      (s.val + if a == some true then 1 else 0)), Nat.lt_succ_of_le (min_le_left _ _)⟩
  finish s := decide (s.val = f + 1)

theorem counter_state (e f : ℕ) (xs : Log) :
    ((counter e f).state xs).val = score e f xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [Reader.state, Reader.advance, counter, score, floorCount]
  | append_singleton xs a ih =>
    rw [Reader.state_step]
    change min _ (max _ (((counter e f).state xs).val + _)) = _
    rw [ih]
    simp only [score, floorCount, List.length_append, List.length_singleton, List.count_append,
      List.count_singleton]
    split <;> omega

theorem counter_exact (e f : ℕ) : (counter e f).Exact e f (horizon e f) := by
  intro b xs len valid
  change decide (((counter e f).state xs).val = f + 1) = b
  rw [counter_state]
  have total := counts xs
  unfold horizon at len
  unfold score floorCount
  cases b
  · apply decide_eq_false
    simp only [Valid, Bool.not_false] at valid
    omega
  · apply decide_eq_true
    simp only [Valid, Bool.not_true] at valid
    omega

private theorem score_range {e f t : ℕ} (time : t ≤ horizon e f) {xs : Log}
    (len : xs.length = t) :
    floorCount e f t ≤ score e f xs ∧ score e f xs ≤ min t (f + 1) := by
  have := List.count_le_length (a := some true) (l := xs)
  unfold horizon at time
  unfold score floorCount
  omega

theorem counter_upper {e f t : ℕ} (time : t ≤ horizon e f) :
    (counter e f).width t ≤ profile e f t := by
  classical
  let R := {s // (counter e f).Reached t s}
  have bounds (s : R) : floorCount e f t ≤ s.val.val ∧ s.val.val ≤ min t (f + 1) := by
    obtain ⟨xs, len, eq⟩ := s.property
    rw [← eq, counter_state]
    exact score_range time len
  let label : R → Fin (profile e f t) := fun s =>
    ⟨s.val.val - floorCount e f t, by have := bounds s; unfold profile; omega⟩
  have inj : Function.Injective label := by
    intro x y he
    have h : x.val.val - floorCount e f t = y.val.val - floorCount e f t :=
      congrArg Fin.val he
    apply Subtype.ext
    apply Fin.ext
    have := bounds x
    have := bounds y
    omega
  exact (Fintype.card_le_of_injective label inj).trans (Fintype.card_fin _).le

/-- Witness histories put the erasures immediately after the first f+1
live reports. Each state at the cut is forced by some such history. -/
private def reports (ones zeros gaps : ℕ) : Log :=
  List.replicate ones (some true) ++ List.replicate zeros (some false) ++ List.replicate gaps none

private theorem reports_spec (i j k : ℕ) :
    (reports i j k).length = i + j + k ∧ (reports i j k).count (some true) = i ∧
    (reports i j k).count (some false) = j ∧ (reports i j k).count none = k := by
  simp [reports, List.count_replicate, Nat.add_assoc]

/-- The same continuation can certify false after x and true after y. -/
def Opposed (e f remaining : ℕ) (x y : Log) : Prop :=
  ∃ z : Log, z.length = remaining ∧ Valid e f false (x ++ z) ∧ Valid e f true (y ++ z)

/-- Count how many ones, zeros and erasures can still be appended under
both explanations. These three allowances completely decide the conflict. -/
theorem opposed_iff (e f remaining : ℕ) (x y : Log) :
    Opposed e f remaining x y ↔
      x.count (some true) ≤ f ∧ y.count (some false) ≤ f ∧
      max (x.count none) (y.count none) ≤ e ∧
      remaining ≤ (f - x.count (some true)) + (f - y.count (some false)) +
        (e - max (x.count none) (y.count none)) := by
  simp only [Opposed, Valid, List.count_append, Bool.not_true, Bool.not_false]
  constructor
  · rintro ⟨z, len, no, yes⟩
    have := counts z
    omega
  · rintro ⟨hx, hy, gaps, size⟩
    let u := min remaining (f - x.count (some true))
    let v := min (remaining - u) (f - y.count (some false))
    refine ⟨reports u v (remaining - u - v), ?_⟩
    obtain ⟨len, ones, zeros, missing⟩ := reports_spec u v (remaining - u - v)
    rw [len, ones, zeros, missing]
    omega

theorem Opposed.distinct {M : Type} {r : Reader M} {e f n : ℕ}
    {x y : Log} (h : Opposed e f (n - x.length) x y) (ok : r.Exact e f n)
    (time : x.length = y.length) (within : x.length ≤ n) : r.state x ≠ r.state y := by
  obtain ⟨z, len, no, yes⟩ := h
  have a := ok false (x ++ z) (by rw [List.length_append]; omega) no
  have b := ok true (y ++ z) (by rw [List.length_append]; omega) yes
  intro eq
  rw [r.same_future time eq, b] at a
  contradiction

/-- At the shortest horizon without erasures, every exact reader must
distinguish every pair distinguished by the counter. -/
theorem score_forced {M : Type} {r : Reader M} {f : ℕ}
    (ok : r.Exact 0 f (horizon 0 f)) {x y : Log} (time : x.length = y.length)
    (within : x.length ≤ horizon 0 f) (hx : x.count none = 0) (hy : y.count none = 0)
    (eq : r.state x = r.state y) : score 0 f x = score 0 f y := by
  have cx := counts x
  have cy := counts y
  have left : ¬ Opposed 0 f (horizon 0 f - x.length) x y :=
    fun h => h.distinct ok time within eq
  have right : ¬ Opposed 0 f (horizon 0 f - y.length) y x :=
    fun h => h.distinct ok time.symm (time ▸ within) eq.symm
  rw [opposed_iff] at left right
  unfold score floorCount
  unfold horizon at *
  omega

/-- The lower bound holds at every tick for arbitrary clocked readers. -/
theorem profile_lower {M : Type} [Fintype M] {r : Reader M} {e f t : ℕ}
    (ok : r.Exact e f (horizon e f)) (time : t ≤ horizon e f) :
    profile e f t ≤ r.width t := by
  classical
  let lo := floorCount e f t
  let live := min t (f + 1) + lo
  have room : live ≤ t ∧ t - live ≤ e ∧ live ≤ 2 * f + 1 := by
    unfold live lo floorCount
    unfold horizon at time
    omega
  let history (i : Fin (profile e f t)) :=
    reports (lo + i.val) (live - (lo + i.val)) (t - live)
  have spec (i : Fin (profile e f t)) :
      (history i).length = t ∧ (history i).count (some true) = lo + i.val ∧
      (history i).count (some false) = live - (lo + i.val) ∧
      (history i).count none = t - live := by
    obtain ⟨len, rest⟩ := reports_spec (lo + i.val) (live - (lo + i.val)) (t - live)
    refine ⟨len.trans ?_, rest⟩
    have hi := i.isLt
    unfold profile at hi
    unfold live lo
    omega
  have separate (i j : Fin (profile e f t)) (lt : i < j) :
      r.state (history i) ≠ r.state (history j) := by
    obtain ⟨li, oi, zi, gi⟩ := spec i
    obtain ⟨lj, oj, zj, gj⟩ := spec j
    apply Opposed.distinct _ ok (li.trans lj.symm) (li.le.trans time)
    rw [opposed_iff, li, oi, zj, gi, gj]
    have hj := j.isLt
    unfold profile at hj
    change i.val < j.val at lt
    unfold live lo floorCount
    unfold horizon at time ⊢
    unfold floorCount at hj
    omega
  let label (i : Fin (profile e f t)) : {s // r.Reached t s} :=
    ⟨r.state (history i), history i, (spec i).1, rfl⟩
  have inj : Function.Injective label := by
    intro i j eq
    have same : r.state (history i) = r.state (history j) := congrArg Subtype.val eq
    exact le_antisymm (le_of_not_gt fun h => separate j i h same.symm)
      (le_of_not_gt fun h => separate i j h same)
  exact (Fintype.card_fin _).symm.le.trans (Fintype.card_le_of_injective label inj)

theorem counter_width {e f t : ℕ} (time : t ≤ horizon e f) :
    (counter e f).width t = profile e f t :=
  le_antisymm (counter_upper time) (profile_lower (counter_exact e f) time)

theorem peak_lower {M : Type} [Fintype M] {r : Reader M} {e f : ℕ}
    (ok : r.Exact e f (horizon e f)) : f + 2 ≤ Fintype.card M := by
  have h := (profile_lower ok (t := f + 1) (by unfold horizon; omega)).trans (r.width_le _)
  unfold profile floorCount at h
  omega

end Rati.Physics.Stream
