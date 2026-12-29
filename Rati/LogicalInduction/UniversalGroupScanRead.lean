/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupScanClock

/-!
# Asynchronous readings under changing evidence

Freeze the support law at the first day of a round. All later worlds
match its finite patterns, which is enough for any finite portfolio.
A comparison across two windows then measures both the sampling error
and the subsequent drift in units of the final day's spread.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {W : WorldStream (ℕ → ℚ)} {P Q : Market ℕ ℚ} {q : Portfolio ℕ ℚ}
  {m n k i j : ℕ} {block wait : ℕ → ℕ} {C d : ℚ}

variable {S : Set (Finset ℕ)} {g y : ℕ → ℚ}

/-- Fill any support pattern that is still possible on day `i`. -/
theorem Boxes.local_subset (boxes : Boxes W) (sub : ∀ F ∈ S, Together W i F) :
    (stream ℚ S).atDay n ⊆ W.atDay i := by
  rintro v ⟨bound, F, hF, off⟩
  obtain ⟨w, hw, active⟩ := sub F hF
  exact boxes.fill i w hw v bound fun j h => off j fun hj => active j hj h

/-- For a fixed finite portfolio the later world may be replaced by
one of finite support using only the evidence at the earlier date. -/
private theorem finite_match (boxes : Boxes W) (earlier : m ≤ i) {w : ℕ → ℚ}
    (hw : w ∈ W.atDay i) (q : Portfolio ℕ ℚ) :
    ∃ v ∈ (stream ℚ {F | Together W m F}).atDay i, value v q = value w q := by
  let F := q.support.filter (fun j => w j ≠ 0)
  let v (j : ℕ) := if j ∈ F then w j else 0
  have together : Together W m F :=
    ⟨w, W.anti earlier hw, fun j hj => (mem_filter.mp hj).2⟩
  refine ⟨v, ⟨fun j => ?_, F, together, fun j hj => ite_eq_right hj⟩, value_congr fun j hj => ?_⟩
  · unfold v
    split
    · exact boxes.cube i w hw j
    simp
  by_cases h : w j = 0
  · simp [v, h]
  exact ite_eq_left (mem_filter.mpr ⟨hj, h⟩)

private theorem synchronous (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (late : ∀ j, j < block j) (ok : ∀ i ≥ m, Respects (W.atDay i) eval (P i))
    (moves : NearOn W eval P (fun i => P (i + 1)) m g)
    (accept : (Refresh.coordinates ℚ).Accepts P y) (hk : m ≤ k ^ 2) :
    Within (W.atDay (k ^ 2)) eval (fun j => if block j ≤ k then P (k ^ 2) j else 0)
      (snapshot block y k) (∑ i ∈ Ico (k ^ 2) ((k + 1) ^ 2), (g i + 2 * (1 / 2 : ℚ) ^ i)) := by
  let S := {F | Together W (k ^ 2) F}
  have base : S.Nonempty := ⟨∅, (live _).elim fun w hw => ⟨w, hw, by simp⟩⟩
  have respects (i : ℕ) (hi : k ^ 2 ≤ i) : Respects ((stream ℚ S).atDay i) eval (P i) := by
    intro q b low _
    apply ok i (hk.trans hi) _ _ _ (live _)
    intro w hw
    obtain ⟨v, hv, eq⟩ := finite_match boxes hi hw q
    exact (low _ hv).trans_eq eq
  have along : NearOn (stream ℚ S) eval P (fun i => P (i + 1)) (k ^ 2) g := by
    intro i hi q d nn width
    apply moves i (hk.trans hi) _ _ nn
    intro w hw z hz
    obtain ⟨v, hv, eq⟩ := finite_match boxes hi hw q
    obtain ⟨u, hu, eq'⟩ := finite_match boxes hi hz q
    change value w q - value z q ≤ d
    rw [← eq, ← eq']
    exact width _ hv _ hu
  intro q d nn width
  exact snapshot_error base late respects along accept le_rfl q d nn
    (width.mono (boxes.local_subset fun _ h => h))

private theorem two_rounds (cost : FiniteCost g) :
    FiniteCost (fun k => ∑ i ∈ Ico (k ^ 2) ((k + 2) ^ 2), g i) := by
  have next : Monotone (fun k : ℕ => (k + 1) ^ 2) :=
    fun _ _ h => rounds.monotone (Nat.succ_le_succ h)
  have total := (cost.blocks rounds.monotone).add (cost.blocks next)
  have eq (k : ℕ) :
      ∑ i ∈ Ico (k ^ 2) ((k + 1) ^ 2), g i + ∑ i ∈ Ico ((k + 1) ^ 2) ((k + 1 + 1) ^ 2), g i =
        ∑ i ∈ Ico (k ^ 2) ((k + 2) ^ 2), g i :=
    sum_Ico_consecutive g (rounds.monotone (Nat.le_succ k)) (rounds.monotone (Nat.le_succ (k + 1)))
  simpa only [eq] using total

private theorem round_error (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (late : ∀ j, j < block j) (ok : ∀ i ≥ m, Respects (W.atDay i) eval (P i))
    (cost : FiniteCost g) (moves : NearOn W eval P (fun i => P (i + 1)) m g)
    (accept : (Refresh.coordinates ℚ).Accepts P y) (hk : m ≤ k ^ 2) :
    let B := ∑ i ∈ Ico (k ^ 2) ((k + 2) ^ 2), (g i + 2 * (1 / 2 : ℚ) ^ i)
    Within (W.atDay (k ^ 2)) eval (fun j => if block j ≤ k then P (publication k) j else 0)
      (snapshot block y k) (B + B) := by
  intro B
  have le : k ^ 2 ≤ publication k :=
    (rounds.monotone (Nat.le_succ k)).trans (start_le_end _)
  have endDay : publication k ≤ (k + 2) ^ 2 := Nat.sub_le _ 1
  have nn (i : ℕ) : 0 ≤ g i + 2 * (1 / 2 : ℚ) ^ i :=
    add_nonneg (cost.1 i) (by positivity)
  have drift : Within (W.atDay (k ^ 2)) eval (P (k ^ 2)) (P (publication k)) B := by
    apply (within_of_steps moves hk le).mono
    refine (sum_le_sum (g := fun i => g i + 2 * (1 / 2 : ℚ) ^ i)
      fun _ _ => le_add_of_nonneg_right (by positivity)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right endDay) (fun i _ _ => nn i)
  have masked : Within (W.atDay (k ^ 2)) eval (fun j => if block j ≤ k then P (k ^ 2) j else 0)
      (fun j => if block j ≤ k then P (publication k) j else 0) B := by
    intro q d nonneg width
    rw [← value_mask_position, ← value_mask_position]
    exact drift _ _ nonneg (boxes.mask_spread _ width)
  apply masked.symm.trans
  apply (synchronous boxes live late ok moves accept hk).mono
  exact sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico_right (rounds.monotone (Nat.le_succ (k + 1)))) (fun i _ _ => nn i)

/-- Measuring all errors at the end of publication costs at most
twice the two-round variation budget times the square of the window
factor. A zero-spread direction is reproduced exactly. -/
theorem WindowEstimate.snapshot_close (bound : WindowEstimate W wait C) (one : 1 ≤ C)
    (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (late : ∀ j, j < block j) (delay : ∀ j, wait (j + 1) < block j)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (accept : (Refresh.coordinates ℚ).Accepts P y) :
    Close (publications W) eval
      (fun k j => if block j ≤ k then P (publication k) j else 0) (snapshot block y) := by
  obtain ⟨m, g, cost, moves⟩ := (variation_of_li safe).steps live
  obtain ⟨n, ok⟩ := (daily_of_safe safe).feasible
  have budget := two_rounds
    (cost.add ((Refresh.dyadic_cost ℚ).scale (show (0 : ℚ) ≤ 2 by norm_num)))
  have c := zero_le_one.trans one
  refine ⟨max (max m n) 1, _, budget.scale (show 0 ≤ 2 * C ^ 2 by positivity), ?_⟩
  intro k hk q d nn width
  have after : max m n ≤ k ^ 2 := ((le_max_left ..).trans hk).trans (rounds.id_le _)
  have pos : 0 < k := (le_max_right ..).trans hk
  have compare := round_error boxes live late (m := max m n)
    (fun i hi => ok i ((le_max_right ..).trans hi)) cost
    (fun i hi => moves i ((le_max_left ..).trans hi)) accept after
  have masked := bound.mask one boxes delay pos nn width
  have h := compare _ _ (mul_nonneg c (mul_nonneg c nn)) masked
  have keep (p : ℕ → ℚ) (off : ∀ j, ¬ block j ≤ k → p j = 0) :
      value p (mask_position (fun j => block j ≤ k) q) = value p q := by
    rw [value_mask_position]
    apply value_congr
    intro j _
    split
    · rfl
    exact (off j ‹_›).symm
  rw [keep _ (fun _ h => ite_eq_right h),
    keep (snapshot block y k) (fun _ h => ite_eq_right h)] at h
  exact h.trans_eq (by ring)

end Rati.LogicalInduction.Universal.Groups
