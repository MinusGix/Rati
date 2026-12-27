/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractivePrices
import Rati.Condensation.ParityInteractiveOnePeak
import Rati.Condensation.ParityDialoguePeak
import Rati.Condensation.ParityDialogueNumbers
import Rati.Condensation.ParityBinaryPeak
import Rati.Condensation.ParityParallelAtomBounds
import Rati.Condensation.ParityParallelPeak
import Rati.Condensation.ParityBlockLink
import Rati.Condensation.ParityBlockPeak

/-!
# Comparing the hardest noises and prices across seven models
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority

/-- Six one-pair models and the long-word limit. The first four
retain the entire public transcript. The joint encoders see both
reports. The last entry is a limit per pair. -/
inductive Model
  | plain | single | separate | conversation | commonBinary | joint | limit

namespace Model

open Interactive

def cost (n : Noise) : Model → ℝ
  | plain => Parallel.plain n
  | single => price n 1
  | separate => Parallel.value n
  | conversation => Dialogue.value n
  | commonBinary => commonValue Bool n.p
  | joint => optimum n
  | limit => Words.binaryRate n.p

def hardest : Model → Noise
  | plain => Parallel.pivot
  | single => OneWay.switchNoise
  | separate => Parallel.threshold
  | conversation => Dialogue.switchNoise
  | commonBinary => Diagonal.crossing
  | joint => crossingNoise
  | limit => Words.peakNoise

def height (a : Model) := cost a.hardest a

theorem plain_peak (n : Noise) :
    Parallel.plain n ≤ Parallel.plain Parallel.pivot ∧
      (Parallel.plain n = Parallel.plain Parallel.pivot ↔ n.p = Parallel.pivot.p) := by
  rw [Parallel.plain_bit le_rfl]
  rcases le_or_gt n.p Parallel.pivot.p with l|h
  · rw [Parallel.plain_bit l]
    exact ⟨Parallel.flip_le l,⟨fun e => l.antisymm (le_of_not_gt fun k =>
      (Parallel.flip_lt k).ne e),fun e => by rw [e]⟩⟩
  rw [Parallel.plain_silence h.le]
  have lt : log 2 - binEntropy n.p < binEntropy Parallel.pivot.p := by
    linarith only [Parallel.pivot_eq,Parallel.flip_lt h]
  exact ⟨lt.le,iff_of_false lt.ne h.ne'⟩

private theorem pack {n m : Noise} {f : Noise → ℝ} {z : ℝ}
    (b : f n ≤ z ∧ (f n = z ↔ n.p = m.p)) (e : f m = z) :
    f n ≤ f m ∧ (f n = f m ↔ n = m) := by
  rw [e,b.2,Noise.p_injective.eq_iff]
  exact ⟨b.1,Iff.rfl⟩

/-- Each model has exactly one hardest noise. -/
theorem peak (a : Model) (n : Noise) :
    cost n a ≤ height a ∧ (cost n a = height a ↔ n = hardest a) := by
  cases a with
  | plain => exact pack (f := Parallel.plain) (plain_peak n) rfl
  | single =>
    change price n 1 ≤ price OneWay.switchNoise 1 ∧
      (price n 1 = price OneWay.switchNoise 1 ↔ n = OneWay.switchNoise)
    rw [OneWay.before le_rfl]
    exact OneWay.peak n
  | separate => exact pack (f := Parallel.value) (Parallel.peak n) rfl
  | conversation => exact Dialogue.peak n
  | commonBinary =>
    exact pack (f := fun p => commonValue Bool p.p) (binary_peak n)
      ((binary_peak Diagonal.crossing).2.mpr rfl)
  | joint => exact pack (f := optimum) (Masks.peak n) ((Masks.peak crossingNoise).2.mpr rfl)
  | limit => exact pack (f := fun p => Words.binaryRate p.p) (Words.peak n) Words.peak_value

/-- Their order in noise, including the tribonacci point for long words. -/
theorem locations :
    (hardest separate).p < (hardest conversation).p ∧
    (hardest conversation).p < (hardest single).p ∧
    (hardest single).p < (hardest plain).p ∧
    (hardest plain).p < (hardest limit).p ∧
    (hardest limit).p < (hardest joint).p ∧
    (hardest joint).p < (hardest commonBinary).p :=
  ⟨Dialogue.threshold_lt_switch,OneWay.order.1,OneWay.order.2,
    Parallel.pivot_bracket.2.trans (lt_trans (by norm_num [Parallel.pivotHi]) Words.peak_bounds.1),
    Words.peak_before_star,Diagonal.after_star⟩

/-- A reply and the joint encoder with identical binary masks
exchange places at the unrestricted gate switch. -/
theorem comparison (n : Noise) :
    cost n limit < cost n joint ∧
    (cost n joint, cost n commonBinary) =
      (min (binEntropy n.p / 2) (cost n conversation), min (binEntropy n.p / 2) (cost n separate)) ∧
    cost n conversation < cost n separate ∧
    (cost n separate < cost n single ↔ (hardest separate).p < n.p) ∧
    (cost n single < cost n plain ↔ (hardest single).p < n.p) ∧
    (cost n conversation < cost n commonBinary ↔ (hardest joint).p < n.p) :=
  ⟨Words.below_one_pair n,congrArg Prod.swap (Dialogue.gate_pair n),
    Dialogue.beats_separate n,separate_gain n,OneWay.helps_iff,Dialogue.versus_binary n⟩

/-- Strict order of the worst-case prices. The peak heights and
peak locations give different orderings. -/
theorem heights :
    height limit < height joint ∧ height joint < height commonBinary ∧
    height commonBinary < height conversation ∧ height conversation < height separate ∧
    height separate < height single ∧ height single < height plain := by
  refine ⟨(Words.below_one_pair Words.peakNoise).trans_le (peak joint _).1,?_,?_,
    (Dialogue.beats_separate Dialogue.switchNoise).trans_le (peak separate _).1,?_,?_⟩
  · change optimum crossingNoise < commonValue Bool Diagonal.crossing.p
    rw [(Masks.peak _).2.mpr rfl,(binary_peak _).2.mpr rfl]
    exact div_lt_div_of_pos_right (Parallel.flip_lt (n := crossingNoise) Diagonal.after_star)
      (by norm_num)
  · exact binary_peak_bracket.2.trans (lt_trans (by norm_num) Dialogue.switch_price.1)
  · change Parallel.value Parallel.threshold < price OneWay.switchNoise 1
    rw [Parallel.before le_rfl,OneWay.before le_rfl]
    exact Parallel.flip_lt (Dialogue.threshold_lt_switch.trans OneWay.order.1)
  · change price OneWay.switchNoise 1 < Parallel.plain Parallel.pivot
    rw [OneWay.before le_rfl,Parallel.plain_bit le_rfl]
    exact Parallel.flip_lt OneWay.order.2

end Model

end Rati.Condensation.NoisyParity.Masks
