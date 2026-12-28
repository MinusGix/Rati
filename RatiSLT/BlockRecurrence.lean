/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BlockTilt

/-! # Large increments recur on adaptive information blocks

The bets have disjoint activity at each node, without an
independence assumption on block contents or waiting times.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {M ε β : ℝ}

def positions (H : ProbePlan) (r β ε : ℝ) (j : ℕ) : Weight :=
  (H.block (r ^ j) (r ^ (j + 1))).bet j (tiltSize r β j) (ε * tiltSize r β j)

theorem positions_separate (H : ProbePlan) (hr : 1 < r) (β ε : ℝ) :
    Separate (H.positions r β ε) := by
  intro i j hij n a
  have ht := pow_le_pow_right₀ hr.le (m := i + 1) (n := j)
  by_cases hi : r ^ i ≤ H.clock n a ∧ H.clock n a < r ^ (i + 1)
  · right
    apply bet_idle
    rw [block_pick, ite_eq_right]
    intro hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.2.not_ge ((ht h).trans hj.1)
    exact hj.2.not_ge ((pow_le_pow_right₀ hr.le (Nat.succ_le_of_lt h)).trans hi.1)
  left
  apply bet_idle
  rw [block_pick, ite_eq_right hi]

theorem excursion_at_hits (hb : H.Bounded) (hr : 1 < r) (hl : 2 ≤ r ^ j)
    (ht : TiltBudget j (width r j) (tiltSize r β j) ε)
    {k : ℕ} (hi : Hit (fun n => H.timePath X n ω) (r ^ j) i)
    (hk : Hit (fun n => H.timePath X n ω) (r ^ (j + 1)) k) (hn : k ≤ n)
    (h : H.positions r β ε j n (history X n ω) < 1) :
    (1 - 4 * ε) * β * scale r j ≤ H.scorePath 0 X k ω - H.scorePath 0 X i ω := by
  have hp : r ^ j < r ^ (j + 1) := sub_pos.mp (width_pos hr j)
  have he := block_values hp hi hk hn
  have hm : width r j - 1 ≤
      (H.block (r ^ j) (r ^ (j + 1))).info n (history X n ω) := by
    rw [he.1, width]
    linarith only [hb.overshoot hl hi, hk.1]
  have hu := ht.excursion (hb.block _ _) hm (hb.block_upper hp _) h
  rw [mul_assoc, tiltSize_scale hr, ← mul_assoc] at hu
  rw [← he.2]
  exact hu

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_excursions (hx : Follows P H 0 X) (hb : H.Bounded)
    (hr : 1 < r) (hβ : 0 < β) (hε : 0 < ε) (hc : (1 + 5 * ε) * β ^ 2 ≤ 2) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop,
      ∀ i k, Hit (fun n => H.timePath X n ω) (r ^ j) i →
        Hit (fun n => H.timePath X n ω) (r ^ (j + 1)) k →
        (1 - 4 * ε) * β * scale r j ≤ H.scorePath 0 X k ω - H.scorePath 0 X i ω := by
  have hh := eventual_budget hr hβ hε hc
  have he := capital_recurrence (D := H.law 0) hx (H.coherent 0)
    (H.positions_separate hr β ε) entry
    (hh.mono fun j hj =>
      ⟨hj.capital hb (sub_pos.mp (width_pos hr j)) rfl, bet_entry _ _ _ _⟩) entry_vanishes
  have hl := (tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_ge_atTop 2)
  filter_upwards [he] with ω hω
  refine (hω.and_eventually (hh.and hl)).mono fun j hj i k hi hk => ?_
  obtain ⟨n, hn, hnk⟩ := (hj.1.and_eventually (eventually_ge_atTop k)).exists
  exact excursion_at_hits hb hr hj.2.2 hj.2.1 hi hk hnk hn

end Rati.SLT.DiscountProbe.ProbePlan
