/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPeakSchedule

/-!
# One fixed schedule for all evaluation priors
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure Rati.Learning

namespace Uncertain
variable {n : Noise} {N : ℕ} [NeZero N]

/-- The schedule uses simultaneous marks just once and the best
disagreement mark on every other round. Its order is immaterial.
It can be fixed before the prior family and task are known. -/
theorem single_use (z : Disclosure.bit.limit.p < n.p) (N : ℕ) [NeZero N] :
    ∃ s : Fin N → Mode, Choice.frequency s .both = 1/(N : ℝ) ∧
      ∀ (μ : Law Bool) (i : Binary.Report), μ.p i.2 = rate n →
      ∀ (W : Priors) (t d : ℝ), Range n i W t d →
        ((∃ ε < regret n t d, Scheduled n μ i W s ε) ↔ threshold n t d < N) := by
  have k : 1 ≤ N := NeZero.pos N
  have p : (0 : ℝ) < N := Nat.cast_pos.mpr k
  obtain ⟨s,e⟩ := Choice.realize (mark n) .both k
  refine ⟨s,?_,fun μ i r W t d h => ?_⟩
  · rw [e]
    simp [Choice.draw,ProbDist.dirac,(mark_distinct n).symm]
  refine ⟨?_,fun a => ?_⟩
  · rintro ⟨ε,x,y⟩
    exact (schedule_improves h r z N).mp ⟨ε,x,s,y⟩
  have g := pair_losses h r z
  let u := (losses n t d).1
  let v := (losses n t d).2
  have b : v < N * u := (div_lt_iff₀ g.posX).mp a
  have j : Choice.bound u v N 1 < u := by
    rw [Choice.bound,Nat.cast_one,max_lt_iff]
    refine ⟨mul_lt_of_lt_one_left g.posX (sub_lt_self _ (by positivity)),?_⟩
    rw [one_div,inv_mul_lt_iff₀ p]
    exact b
  refine ⟨_,j.trans_eq (losses_first h.pos h.positive z).1,?_⟩
  unfold Scheduled LotteryGuarantee
  rw [e]
  exact (g.draw_iff _ _).mpr ⟨le_max_left _ _,le_max_right _ _⟩

/-- These quantifiers let a single prearranged schedule cover even
nonconvex prior families. Noise and the optimal coin are known. -/
def ImprovesAll (N : ℕ) [NeZero N] :=
  ∀ n : Noise, Disclosure.bit.limit.p < n.p → ∃ s : Fin N → Mode,
    ∀ (μ : Law Bool) (i : Binary.Report), μ.p i.2 = rate n →
    ∀ (W : Priors) (t d : ℝ), Range n i W t d →
      ∃ ε < regret n t d, Scheduled n μ i W s ε

theorem fixed_iff : ImprovesAll N ↔ 41 ≤ N := by
  constructor
  · intro h
    refine (uniform_lengths N).1.mp (fun m z c a => ?_)
    let μ := coin (rate m) (rate_mem m).1 ((rate_mem m).2.trans (by norm_num))
    obtain ⟨s,u⟩ := h m z
    have b := contaminated m (true,true) a
    obtain ⟨ε,x,y⟩ := u μ (true,true) rfl _ _ _ b
    exact (schedule_improves (μ := μ) b rfl z N).mp ⟨ε,x,s,y⟩
  intro h m z
  obtain ⟨s,_,v⟩ := single_use z N
  exact ⟨s,fun μ i e W t d r => (v μ i e W t d r).mpr
    ((universal_bound z r.pos r.positive).trans_lt
      (last_thresholds.1.2.trans_le (by exact_mod_cast h)))⟩

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
