/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupSchedule
import Rati.LogicalInduction.UniversalGroupTruncate
import Rati.LogicalInduction.UniversalWeights

/-!
# Paying for a round of asynchronous readings

Start with the actual quotes of the enabled claims. Freeze each quote
at its reported value when read. At each step the unfrozen claims
contribute at most the target's overnight variation. Just one coordinate
can incur a new observation error. Silent coordinates must pay exactly
zero on the feasible tail and clipping restores this exact equality.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}
variable {block : ℕ → ℕ} {y z g : ℕ → R} {d : R}

theorem available (base : S.Nonempty) (i : ℕ) :
    (0 : ℕ → R) ∈ (stream R S).atDay i := by
  obtain ⟨F, mem⟩ := base
  exact ⟨by simp, F, mem, fun _ _ => rfl⟩

private theorem silent (base : S.Nonempty) (ok : Respects ((stream R S).atDay i) eval p)
    (off : ¬ ∃ F ∈ S, j ∈ F) : p j = 0 := by
  have price (a : R) : 0 ≤ a * p j := by
    rw [← value_single]
    apply ok _ _ _ ⟨_, available base i⟩
    intro w hw
    obtain ⟨F, hF, vanishes⟩ := hw.2
    simp [eval, vanishes j (fun hj => off ⟨F, hF, hj⟩)]
  linarith [price 1, price (-1)]

private theorem charged (base : S.Nonempty)
    (ok : Respects ((stream R S).atDay i) eval p)
    (err : |y i - p (Refresh.slot i)| ≤ (1 / 2 : R) ^ i)
    {u : Portfolio ℕ R} (nn : 0 ≤ d) (width : Spread ((stream R S).atDay i) eval u d) :
    |u (Refresh.slot i) * (clip y i - p (Refresh.slot i))| ≤ (2 * (1 / 2 : R) ^ i) * d := by
  let j := Refresh.slot i
  by_cases onClaim : ∃ F ∈ S, j ∈ F
  · have profile : Pi.single j (1 : R) ∈ (stream R S).atDay i := by
      obtain ⟨F, hF, mem⟩ := onClaim
      refine ⟨fun k => ?_, F, hF, fun k hk => Pi.single_eq_of_ne (by grind) _⟩
      by_cases eq : k = j
      · simp [eq]
      simp [Pi.single_eq_of_ne eq]
    have lo := width _ (available base i) _ profile
    have hi := width _ profile _ (available base i)
    simp only [eval, id_eq, value_single_left, mul_one, value_zero_left] at lo hi
    have size : |u j| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
    have err' : |clip y i - p j| ≤ 2 * (1 / 2 : R) ^ i := by
      change |y i - p j| ≤ _ at err
      unfold clip
      split
      · next small =>
        have triangle := abs_sub_le 0 (y i) (p j)
        rw [zero_sub (y i), abs_neg] at triangle
        linarith
      exact err.trans (by linarith [abs_nonneg (y i - p j)])
    rw [abs_mul, mul_comm]
    exact mul_le_mul err' size (abs_nonneg _) (by positivity)
  have eq := silent base ok (j := Refresh.slot i) onClaim
  rw [eq, sub_zero] at err
  rw [clip, ite_eq_left err, eq, sub_zero, mul_zero, abs_zero]
  positivity

/-- During a single round, unsampled coordinates continue to move. -/
private def tape (block : ℕ → ℕ) (k : ℕ) (P : Market ℕ R) (y : ℕ → R) : Market ℕ R :=
  fun i j => if block j ≤ k then
    if readDate k j < i then clip y (readDate k j) else P i j
    else 0

omit [IsStrictOrderedRing R] in
private theorem change (block : ℕ → ℕ) (k i : ℕ) (P : Market ℕ R) (y : ℕ → R) :
    tape block k P y (i + 1) - tape block k P y i =
      (fun j => if block j ≤ k ∧ i < readDate k j then (P (i + 1) - P i) j else 0) +
      (fun j => if block j ≤ k ∧ readDate k j = i then
        (Pi.single (Refresh.slot i) (clip y i - P i (Refresh.slot i)) : ℕ → R) j else 0) := by
  funext j
  simp only [Pi.sub_apply, Pi.add_apply, tape]
  by_cases active : block j ≤ k
  · rcases lt_trichotomy (readDate k j) i with past | now | future
    · simp [active, past, past.trans (Nat.lt_succ_self _), past.ne, past.not_gt]
    · have eq : Refresh.slot i = j := now ▸ slot_date k j
      simp [active, now, eq]
    simp [active, future, future.ne', future.not_gt,
      Nat.not_lt.mpr (show i + 1 ≤ readDate k j from future)]
  simp [active]

private theorem step (base : S.Nonempty) (ok : Respects ((stream R S).atDay i) eval (P i))
    (err : |y i - P i (Refresh.slot i)| ≤ (1 / 2 : R) ^ i)
    (move : Within ((stream R S).atDay i) eval (P i) (P (i + 1)) d)
    (block : ℕ → ℕ) (k : ℕ) :
    Within ((stream R S).atDay i) eval (tape block k P y i) (tape block k P y (i + 1))
      (d + 2 * (1 / 2 : R) ^ i) := by
  intro u a nn width
  rw [abs_sub_comm, ← value_sub_left, change, value_add_left, add_mul]
  apply (abs_add_le ..).trans
  rw [← value_mask_position (fun j => block j ≤ k ∧ i < readDate k j),
    ← value_mask_position (fun j => block j ≤ k ∧ readDate k j = i),
    value_sub_left, value_single_left]
  exact add_le_add (move.symm _ _ nn (mask_spread _ width))
    (charged base ok err nn (mask_spread _ width))

/-- Compare a single snapshot with the synchronous quote at the start
of its round. A different support law may be used for each round. -/
theorem snapshot_error (base : S.Nonempty) (late : ∀ j, j < block j)
    (ok : ∀ i ≥ m, Respects ((stream R S).atDay i) eval (P i))
    (moves : NearOn (stream R S) eval P (fun i => P (i + 1)) m g)
    (accept : (Refresh.coordinates R).Accepts P y) (hk : m ≤ k ^ 2) :
    Within ((stream R S).atDay (k ^ 2)) eval (fun j => if block j ≤ k then P (k ^ 2) j else 0)
      (snapshot block y k) (∑ i ∈ Ico (k ^ 2) ((k + 1) ^ 2), (g i + 2 * (1 / 2 : R) ^ i)) := by
  have along : NearOn (stream R S) eval (tape block k P y)
      (fun i => tape block k P y (i + 1)) m (fun i => g i + 2 * (1 / 2 : R) ^ i) := by
    intro i hi
    apply step base (ok i hi) _ (moves i hi)
    simpa only [Refresh.coordinates, Probe.scan, Probe.questions, value_single, one_mul,
      Refresh.slot] using accept i
  have first : tape block k P y (k ^ 2) =
      (fun j => if block j ≤ k then P (k ^ 2) j else 0) := by
    funext j
    by_cases onClaim : block j ≤ k
    · simp [tape, onClaim, (read_bounds ((late j).trans_le onClaim)).1.not_gt]
    simp [tape, onClaim]
  have final : tape block k P y ((k + 1) ^ 2) = snapshot block y k := by
    funext j
    by_cases onClaim : block j ≤ k
    · simp [tape, snapshot, onClaim, (read_bounds ((late j).trans_le onClaim)).2]
    simp [tape, snapshot, onClaim]
  rw [← first, ← final]
  exact within_of_steps along hk (rounds.monotone (Nat.le_succ k))

/-- Total discrepancy from a synchronous reading has a summable
bound, independent of how many quotes are read in each round. -/
theorem snapshot_close [Archimedean R] (base : S.Nonempty) (late : ∀ j, j < block j)
    (safe : IsLogicalInductorStream (stream R S) eval Set.univ P)
    (accept : (Refresh.coordinates R).Accepts P y) :
    Close (stream R S) eval (fun k j => if block j ≤ k then P (k ^ 2) j else 0)
      (snapshot block y) := by
  obtain ⟨m, g, cost, moves⟩ := (variation_of_li safe).steps fun i => ⟨_, available base i⟩
  obtain ⟨a, ok⟩ := (daily_of_safe safe).feasible
  have budget := cost.add ((Refresh.dyadic_cost R).scale (show (0 : R) ≤ 2 by norm_num))
  refine ⟨max m a, _, budget.blocks rounds.monotone, fun k hk => ?_⟩
  exact snapshot_error base late (m := max m a) (fun i hi => ok i ((le_max_right ..).trans hi))
    (fun i hi => moves i ((le_max_left ..).trans hi)) accept (hk.trans (rounds.id_le k))

end Rati.LogicalInduction.Universal.Groups
