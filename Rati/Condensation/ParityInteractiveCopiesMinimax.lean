/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesRegret

/-!
# Minimax regret over every later decision problem
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning

/-- After the opening, marked report and repeat-on-miss rule are
fixed, commit to the hit reply before choosing a prior, action space
or reward. Compare with choosing the best available reply later. -/
def Protects (n : Noise) (μ : Law Bool) (i : Binary.Report) (m : Mode) (ε : ℝ) :=
  Repeats n m ∧ ∀ k, Repeats n k →
    ∀ (A : Type) [Fintype A] [Nonempty A] (prior : ProbDist (Bool × Bool) ℝ)
      (u : Bool × Bool → A → ℝ), Channel.UnitPayoff u →
    (Dialogue.signal μ μ (record i k)).bayesValue prior u ≤
      (Dialogue.signal μ μ (record i m)).bayesValue prior u + ε

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {m : Mode} {ε : ℝ}
  (a : μ.p i.2 = rate n)

include a

theorem protects_iff :
    Protects n μ i m ε ↔ Repeats n m ∧ ∀ k, Repeats n k → penalty (rate n) m k ≤ ε := by
  constructor
  · rintro ⟨h,d⟩
    refine ⟨h,fun k b => ?_⟩
    rw [← a,← penalty_eq (i := i) h.1 b.1]
    obtain ⟨prior,u,r,t⟩ := (Channel.worst_problem (Dialogue.signal μ μ (record i m))
      (Dialogue.signal μ μ (record i k))).1
    exact t.trans_le (sub_le_iff_le_add'.mpr (d k b _ prior u r))
  rintro ⟨h,d⟩
  refine ⟨h,fun k b A _ _ prior u r => ?_⟩
  have t := d k b
  rw [← a,← penalty_eq (i := i) h.1 b.1] at t
  exact (Channel.simulates_iff_deficiency.mpr t).bayes
    (Channel.deficiency_nonneg.trans t) prior r

theorem protects_regret : Protects n μ i m (regret n) ↔ Repeats n m ∧ Robust n m := by
  rw [protects_iff a]
  refine and_congr_right fun h => ⟨fun d => ?_,fun r _ b => regret_upper h r b⟩
  obtain ⟨k,v,_,e⟩ := regret_lower h
  exact e (d k v)

/-- The exact worst-case loss of deciding the hit rule in advance.
The benchmark also pays the optimal price. -/
theorem minimax (b : switchNoise.p ≤ n.p) :
    IsLeast {ε | ∃ m, Protects n μ i m ε} (regret n) := by
  obtain ⟨m,h,r⟩ := exists_robust b
  refine ⟨⟨m,(protects_regret a).mpr ⟨h,r⟩⟩,?_⟩
  rintro ε ⟨k,d⟩
  obtain ⟨y,t⟩ := (protects_iff a).mp d
  obtain ⟨l,v,e,_⟩ := regret_lower y
  exact e.trans (t l v)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
