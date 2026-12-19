import Rati.Bridge.FixedPrice

/-! Run with `lake build examples/LifetimeRegret.lean`. -/

open Rati.Bridge.LifetimeRegret.Consumption Filter

namespace LifetimeRegretExamples

noncomputable section

/-- The remaining extra value after n purchases is 1/(n+1). -/
def extra (i : ℕ) : ℝ := 1 / ((i + 1 : ℝ) * (i + 2))

theorem pos (i : ℕ) : 0 ≤ extra i := by unfold extra; positivity

theorem dec : Antitone extra := by
  intro i j le
  unfold extra
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem fade : Tendsto extra atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat pos ?_
  intro i
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])

theorem total (n : ℕ) : pool extra n = 1 - 1 / (n + 1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pool_succ, ih, extra, Nat.cast_succ, show (n : ℝ) + 1 + 1 = n + 2 by ring]
    field_simp
    ring

-- Variable prices. One state has a finite lifetime bound, even though
-- full memory cannot guarantee less than 1/4 against all price paths.
example : Guarantees extra baseline 1 := by
  apply baseline_bound pos
  intro i
  rw [total]
  exact sub_le_self _ (by positivity)

example {M : Type} {C : Buyer M} {B : ℝ} (h : Guarantees extra C B) : 1/4 ≤ B := by
  have := h.foresight pos fade
  norm_num [extra] at this
  exact this

-- At a fixed positive price the optimal budget with m states is 1/m.
theorem sharp (n : ℕ) (B : ℝ) :
    (∃ C : Buyer (Fin (n + 1)), Fixed extra C B) ↔ 1 / (n + 1 : ℝ) ≤ B := by
  rw [fixed_iff pos dec fade]
  simp only [total]
  constructor
  · intro cap
    by_contra! bad
    obtain ⟨t, ht⟩ := exists_nat_one_div_lt (sub_pos.mpr bad)
    linarith only [cap t, ht]
  · intro enough t
    linarith only [enough, show 0 < 1 / (t + 1 : ℝ) by positivity]

example : Fixed extra (counter extra) 0 := counter_exact dec

example (n : ℕ) : ¬ ∃ C : Buyer (Fin (n + 1)), Fixed extra C 0 :=
  mt (sharp n 0).mp (not_le_of_gt (by positivity))

example : ∃ C : Buyer (Fin 10), Fixed extra C (1/10) :=
  (sharp 9 _).mpr (by norm_num)

example : ¬ ∃ C : Buyer (Fin 9), Fixed extra C (1/10) :=
  mt (sharp 8 _).mp (by norm_num)

-- Replenishing the same opportunity arbitrarily many times destroys
-- the finite bound, even with a visible reset and a fresh fixed price.
example (n : ℕ) : ¬ ∃ C : Buyer (Fin (n + 1)), ∃ reset B,
    (renew extra C reset).Bounded C.start B :=
  mt (renewal_iff pos dec fade n).mp (ne_of_gt (by unfold extra; positivity))

-- The single-choice example from ApproximateMemory now fails at every
-- finite lifetime budget, already on constant positive prices.
def slow (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)

example : Fixed slow (counter slow) 0 := by
  apply counter_exact
  intro i j le
  unfold slow
  gcongr

example (n : ℕ) (C : Buyer (Fin n)) (B : ℝ) : ¬ Fixed slow C B := by
  intro h
  have cap := h.tests.tail (fun i => by unfold slow; positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨t, high⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (pool slow (Fintype.card (Fin n) - 1) + B))).exists
  exact high.not_ge (cap t)

end

end LifetimeRegretExamples
