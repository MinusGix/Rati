/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelGrowth
import Rati.Condensation.ParityParallelCode

/-!
# Every pair of messages that beats the bit goes on beating it
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set TwoReader Local

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V}

/-- Both individual savings over disclosure are monotone, and for
a separate pair the joint saving is their sum plus the transcript
entropy minus one bit. This term is monotone too. -/
theorem price_growth (μ : Law U) (ν : Law V) (c : Code U V) (up : n.p < m.p) :
    price m μ ν c - binEntropy m.p ≤ price n μ ν c - binEntropy n.p := by
  let x := Axis.ofMask μ
  let y := Axis.ofMask ν
  have a := charge_growth μ ν c.1 up
  have b := charge_growth ν μ c.2 up
  have h := transcript_mono x y c.1 c.2 up
  simp only [price,table,maxExcess,tableCosts,given_left,given_right,← max_sub_sub_right]
  exact max_le_max (max_le_max b a) (by linarith only [a,b,h])

theorem Beats.bit_mono (h : Beats n μ ν (binEntropy n.p)) (up : n.p < m.p) :
    Beats m μ ν (binEntropy m.p) := by
  obtain ⟨c,hc⟩ := beats_iff.mp h
  exact beats_iff.mpr ⟨c,sub_neg.mp ((price_growth μ ν c up).trans_lt (sub_neg.mpr hc))⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
