/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelCode
import Rati.Condensation.ParityMaskEntries
import Rati.Condensation.WeightedScores

/-!
# Continuity of prices at fixed private laws
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set TwoReader Local

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V}

variable (μ : Law U) (ν : Law V) (c : Code U V)

/-- A continuous expression in real noise, used only on (0,1/2)
for the interpretation as an actual price. -/
def curve (p : ℝ) :=
  let w := Table.entries p μ.p ν.p
  let s := send c.1 c.2
  let a := Weighted.entropy w (fun z => (s z,z.1)) - Weighted.entropy w Prod.fst
  let b := Weighted.entropy w (fun z => (s z,z.2)) - Weighted.entropy w Prod.snd
  max (max a b) (log 2 - binEntropy p + a + b - Weighted.entropy w s)

theorem continuous_curve : Continuous (curve μ ν c) := by
  have a : Continuous (fun p => Table.entries p μ.p ν.p) :=
    Table.continuous_entries.comp (show Continuous (fun p : ℝ => (p,μ.p.prob,ν.p.prob))
      by fun_prop)
  have h {S : Type} (s : World U V → S) : Continuous
      (fun p => Weighted.entropy (Table.entries p μ.p ν.p) s) :=
    (Weighted.continuous_entropy s).comp a
  unfold curve
  dsimp only
  apply Continuous.max
  · exact Continuous.max ((h _).sub (h _)) ((h _).sub (h _))
  exact (((continuous_const.sub (show Continuous binEntropy by fun_prop)).add ((h _).sub (h _))).add
    ((h _).sub (h _))).sub (h _)

theorem curve_eq (n : Noise) : curve μ ν c n.p = price n μ ν c := by
  have eq (z) : (Axis.table n (Axis.ofMask μ) (Axis.ofMask ν)).mass id z =
      Table.entries n.p μ.p ν.p z := Axis.ofMask_push n μ ν z
  simp only [curve,Weighted.entropy_eq eq,Function.comp_id,price,table,maxExcess,
    tableCosts,Law.given]

/-- For a continuous benchmark the winning set is open in noise. -/
theorem open_wins {t : ℝ → ℝ} (cont : Continuous t) :
    IsOpen {p | ∃ c, curve μ ν c p < t p} := by
  rw [Set.ofPred_exists]
  exact isOpen_iUnion fun c => isOpen_lt (continuous_curve μ ν c) cont

theorem beats_curve {t : ℝ} : Beats n μ ν t ↔ ∃ c, curve μ ν c n.p < t := by
  simp only [beats_iff,curve_eq]

end Rati.Condensation.NoisyParity.Masks.Parallel
