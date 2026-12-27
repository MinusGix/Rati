/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPriorMinimax
import Rati.Learning.PriorFamily

/-!
# The exact value of advance commitment under partial prior information
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning
namespace Uncertain

/-- Choose one reply for every permitted prior, action set and
bounded reward. -/
def Protects (n : Noise) (μ : Law Bool) (i : Binary.Report) (W : Priors) (m : Mode) (ε : ℝ) :=
  ∀ w ∈ W, Prior.Protects n μ i w m ε

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {W : Priors} {t d ε : ℝ} {m k : Mode}
  (h : Range n i W t d) (e : μ.p i.2 = rate n)

include h

theorem cost_bound (m k : Mode) :
    (∀ w ∈ W, priorCost (rate n) (w (i.1, i.1)) (w (i.1, !i.1)) m k ≤ ε) ↔
      cost (rate n) t d m k ≤ ε := by
  obtain ⟨⟨v,b,z⟩,g⟩ := greatest_factor h m
  refine ⟨fun r => ?_,fun a w u => ?_⟩
  · unfold cost
    rw [← z]
    exact r v b
  exact (mul_le_mul_of_nonneg_right (g (mem_image_of_mem _ u))
    (penalty_nonneg (rate_mem n).1.le m k)).trans a

include e

/-- One prior and one test realize the entire worst gap. -/
theorem gains (a : m ≠ .full) (b : k ≠ .full) :
    IsGreatest ((Dialogue.signal μ μ (record i m)).gainsOn
      (Dialogue.signal μ μ (record i k)) ((fun w : ProbDist (Bool × Bool) ℝ => w.prob) '' W))
      (cost (rate n) t d m k) := by
  have f (w : ProbDist (Bool × Bool) ℝ) := prior_cost (μ := μ) (i := i) w a b
  simp only [e] at f
  constructor
  · obtain ⟨v,p,z⟩ := (greatest_factor h m).1
    refine mem_iUnion₂.mpr ⟨v.prob,⟨v,p,rfl⟩,?_⟩
    rw [cost,← z]
    exact (f v).1
  intro u r
  obtain ⟨_,⟨w,p,rfl⟩,y⟩ := mem_iUnion₂.mp r
  exact ((f w).2 y).trans ((cost_bound h m k).mpr le_rfl w p)

theorem protects_iff :
    Protects n μ i W m ε ↔ Repeats n m ∧ ∀ k, Repeats n k → cost (rate n) t d m k ≤ ε := by
  simp only [Protects,Prior.protects_iff e,← cost_bound h]
  obtain ⟨w,g⟩ := h.nonempty
  exact ⟨fun a => ⟨(a w g).1,fun k f v b => (a v b).2 k f⟩,
    fun ⟨a,b⟩ v f => ⟨a,fun k u => b k u v f⟩⟩

/-- Exact loss and every minimizer. In the last phase the second
informative mark ties precisely when d ≥ t/(2-q). -/
theorem minimax (v : switchNoise.p ≤ n.p) :
    IsLeast {ε | ∃ m, Protects n μ i W m ε} (regret n t d) ∧
    ∀ m, Protects n μ i W m (regret n t d) ↔ Repeats n m ∧ Robust n t d m := by
  have f (m) : Protects n μ i W m (regret n t d) ↔ Repeats n m ∧ Robust n t d m := by
    rw [protects_iff h e]
    refine and_congr_right fun a => ⟨fun u => ?_,fun r _ c => regret_upper h.pos h.positive a r c⟩
    obtain ⟨k,p,_,l⟩ := regret_lower h.pos h.positive a
    exact l (u k p)
  obtain ⟨m,a,r⟩ := exists_robust (t := t) (d := d) v
  refine ⟨⟨⟨m,(f m).mpr ⟨a,r⟩⟩,?_⟩,f⟩
  rintro z ⟨k,b⟩
  obtain ⟨u,l⟩ := (protects_iff h e).mp b
  obtain ⟨j,p,g,_⟩ := regret_lower h.pos h.positive u
  exact g.trans (l j p)

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
