/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoad

/-!
# A permanent residual loss

In every world at most one claim falls short of face value. On its
observation date that claim can pay zero. From tomorrow onward the
minimum attainable payoff is exactly `r`. The recovered fraction of
the risk budget is likewise `r`.

Feasible stakes fill the unit box for every parameter value. Hence
all finite costs have uniform tails even at `r = 0`, when no positive
fraction of risk is guaranteed to return.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load.Residual

open Finset

abbrev World := Option (ℕ × Bool)

/-- A true flag marks a temporary zero-payoff world. Both the all-true
world and each false-flagged world survive forever. -/
def stream : WorldStream World where
  atDay n := {w | ∀ i, w = some (i, true) → n ≤ i}
  anti := fun _ _ le _ hw i eq => le.trans (hw i eq)

def pay (r : ℚ) : World → ℕ → ℚ
  | none, _ => 1
  | some (i, temporary), j => if j = i then (if temporary then 0 else r) else 1

variable {r : ℚ} {a x : ℕ → ℚ}

theorem survives (r : ℚ) : none ∈ stream.limit ∧ ∀ i, pay r none i = 1 :=
  ⟨Set.mem_iInter.mpr fun _ _ eq => (nomatch eq), fun _ => rfl⟩

theorem permanent (i : ℕ) : some (i, false) ∈ stream.limit :=
  Set.mem_iInter.mpr fun _ _ eq => by simp at eq

theorem temporary_iff (n i : ℕ) : some (i, true) ∈ stream.atDay n ↔ n ≤ i := by
  simp [stream]

theorem unit (lo : 0 ≤ r) (hi : r ≤ 1) (w : World) (i : ℕ) :
    0 ≤ pay r w i ∧ pay r w i ≤ 1 := by
  rcases w with _ | ⟨j, b⟩
  · simp [pay]
  by_cases h : i = j <;> cases b <;> simp [pay, h, lo, hi]

theorem openDays (lo : 0 ≤ r) (hi : r ≤ 1) : OpenDays stream (pay r) :=
  ⟨fun n w _ => unit lo hi w n, fun n =>
    ⟨some (n, true), (temporary_iff n n).mpr le_rfl, by simp [pay]⟩⟩

/-- Once the zero-payoff world drops out, the only possible payoffs
are the residual value and full face value. -/
theorem after (r : ℚ) {i n : ℕ} (lt : i < n) {w : World} (hw : w ∈ stream.atDay n) :
    pay r w i = r ∨ pay r w i = 1 := by
  rcases w with _ | ⟨j, b⟩
  · exact .inr rfl
  by_cases eq : i = j
  · subst j
    cases b with
    | false => exact .inl (by simp [pay])
    | true => exact (lt.not_ge ((temporary_iff _ _).mp hw)).elim
  exact .inr (by simp [pay, eq])

/-- The best uniform lower bound on a claim is known exactly at every date. -/
theorem lower_iff (lo : 0 ≤ r) (hi : r ≤ 1) (i n : ℕ) (b : ℚ) :
    (∀ w ∈ stream.atDay n, b ≤ pay r w i) ↔ b ≤ if n ≤ i then 0 else r := by
  split
  · next le =>
    refine ⟨fun h => ?_, fun bound w _ => bound.trans (unit lo hi w i).1⟩
    simpa [pay] using h _ ((temporary_iff n i).mpr le)
  · next late =>
    constructor
    · intro h
      simpa [pay] using h _ (stream.limit_subset n (permanent i))
    intro bound w hw
    rcases after r (lt_of_not_ge late) hw with eq | eq <;> rw [eq]
    · exact bound
    exact bound.trans hi

/-- Every claim has a permanent witness to the same strictly positive shortfall. -/
theorem no_approach (lt : r < 1) (i : ℕ) :
    ¬ ∀ ε : ℚ, 0 < ε → ∃ n, ∀ w ∈ stream.atDay n, 1 - ε ≤ pay r w i := by
  intro near
  obtain ⟨n, bound⟩ := near ((1 - r) / 2) (by linarith)
  have le := bound _ (stream.limit_subset n (permanent i))
  simp [pay] at le
  linarith

theorem settles_iff : Settles stream (pay r) ↔ r = 1 := by
  constructor
  · intro done
    obtain ⟨n, eq⟩ := done 0
    simpa [pay] using eq _ (stream.limit_subset n (permanent 0))
  rintro rfl i
  refine ⟨i + 1, fun w hw => ?_⟩
  exact or_self_iff.mp (after 1 (Nat.lt_succ_self i) hw)

/-- A live world can charge at most one coordinate of the position. -/
private theorem exposure (r : ℚ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (k : ℕ)
    (w : World) {b : ℚ} (hi : b ≤ 1) (floor : ∀ i < k, b ≤ pay r w i) :
    ∑ i ∈ range k, x i * (1 - pay r w i) ≤ 1 - b := by
  rcases w with _ | ⟨j, flag⟩
  · simpa [pay] using sub_nonneg.mpr hi
  have eq : ∑ i ∈ range k, x i * (1 - pay r (some (j, flag)) i) =
      ∑ i ∈ range k, if i = j then x i * (1 - pay r (some (j, flag)) i) else 0 := by
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    · next ne => simp [pay, ne]
  simp only [eq, sum_ite_eq', mem_range]
  split
  · next active =>
    have le := sub_le_sub_left (floor j active) (1 : ℚ)
    exact (mul_le_mul_of_nonneg_left le (box j).1).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hi) (box j).2)
  exact sub_nonneg.mpr hi

theorem feasible_iff (lo : 0 ≤ r) (hi : r ≤ 1) :
    Feasible stream (pay r) x ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  constructor
  · exact fun hx i => ⟨hx.1 i, hx.le_one (openDays lo hi) i⟩
  intro box
  refine ⟨fun i => (box i).1, fun n w _ => ?_⟩
  simpa using exposure r box (n + 1) w zero_le_one (fun i _ => (unit lo hi w i).1)

theorem full (lo : 0 ≤ r) (hi : r ≤ 1) : Feasible stream (pay r) (fun _ => 1) :=
  (feasible_iff lo hi).mpr fun _ => ⟨zero_le_one, le_rfl⟩

/-- The first day after the prefix already releases fraction `r` of
the risk budget, uniformly over all feasible stakes. -/
theorem released (lo : 0 ≤ r) (hi : r ≤ 1) (hx : Feasible stream (pay r) x)
    (k : ℕ) (w : World) (hw : w ∈ stream.atDay k) :
    ∑ i ∈ range k, x i * (1 - pay r w i) ≤ 1 - r := by
  refine exposure r ((feasible_iff lo hi).mp hx) k w hi fun i lt => ?_
  exact (lower_iff lo hi i k r).mpr (by rw [ite_eq_right lt.not_ge]) w hw

/-- No further waiting can improve the uniform guarantee beyond `r`. -/
theorem rate_iff (lo : 0 ≤ r) (hi : r ≤ 1) (q : ℚ) :
    (∀ x, Feasible stream (pay r) x → ∀ k, ∃ n ≥ k,
      ∀ w ∈ stream.atDay n, ∑ i ∈ range k, x i * (1 - pay r w i) ≤ 1 - q) ↔ q ≤ r := by
  constructor
  · intro recover
    obtain ⟨n, _, bound⟩ := recover _ (full lo hi) 1
    have le := bound _ (stream.limit_subset n (permanent 0))
    simp [pay] at le
    linarith
  intro le x hx k
  exact ⟨k, le_rfl, fun w hw => (released lo hi hx k w hw).trans (sub_le_sub_left le 1)⟩

theorem renews_iff (lo : 0 ≤ r) (hi : r ≤ 1) : Renews stream (pay r) ↔ 0 < r := by
  constructor
  · rintro ⟨q, pos, _, recover⟩
    exact pos.trans_le ((rate_iff lo hi q).mp recover)
  exact fun pos => ⟨r, pos, hi, (rate_iff lo hi r).mpr le_rfl⟩

/-- Every nonnegative cost is tested by the simultaneous unit stake. -/
theorem cost_iff (lo : 0 ≤ r) (hi : r ≤ 1) : Cost stream (pay r) a ↔ FiniteCost a := by
  constructor
  · rintro ⟨nn, B, bound⟩
    exact ⟨nn, B, fun n => by simpa using bound _ (full lo hi) n⟩
  rintro ⟨nn, B, cap⟩
  exact ⟨nn, B, fun x hx n => (sum_le_sum fun i _ =>
    mul_le_of_le_one_left (nn i) (hx.le_one (openDays lo hi) i)).trans (cap n)⟩

theorem tails_iff (lo : 0 ≤ r) (hi : r ≤ 1) : Tails stream (pay r) a ↔ FiniteCost a := by
  refine ⟨fun h => (cost_iff lo hi).mp h.1, fun cost => ⟨(cost_iff lo hi).mpr cost, ?_⟩⟩
  intro m ε pos
  obtain ⟨B, bound⟩ := cost.2
  obtain ⟨n, late, tiny⟩ := quiet_tail cost.1 bound m pos
  refine ⟨n, late, fun x hx t ht => ?_⟩
  exact (sum_le_sum fun i _ => mul_le_of_le_one_left (cost.1 i)
    (hx.le_one (openDays lo hi) i)).trans (tiny n le_rfl t ht)

/-- Positive partial recovery suffices even with a permanent shortfall. -/
theorem partial_recovery (pos : 0 < r) (lt : r < 1) :
    Renews stream (pay r) ∧ ¬ Settles stream (pay r) :=
  ⟨(renews_iff pos.le lt.le).mpr pos, fun done => lt.ne (settles_iff.mp done)⟩

/-- At zero recovery every bounded cost still has uniform tails. -/
theorem zero_recovery :
    ¬ Renews stream (pay 0) ∧ ∀ a, Cost stream (pay 0) a → Tails stream (pay 0) a :=
  ⟨fun h => (lt_irrefl 0) ((renews_iff le_rfl zero_le_one).mp h),
    fun _ h => (tails_iff le_rfl zero_le_one).mpr ((cost_iff le_rfl zero_le_one).mp h)⟩

end Rati.LogicalInduction.Universal.Effective.Load.Residual
