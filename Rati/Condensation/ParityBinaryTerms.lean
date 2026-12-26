/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryAllowance
import Rati.Condensation.ParityBinaryTangent

/-!
# Scalar conditions for both marking patterns

The rates follow from stationarity. For a single line we need a
bound on the price of losing the intersection. For two lines the
marked cost is instead checked at the corners of a rectangle.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Tangent
open Priority

variable {n : Noise} {x y z a b : ℝ}

/-- Price of the only charged reader when there is one mark per reader. -/
def whole (n : Noise) (x : ℝ) := 2 * marginalGain n x x / sideSlope n x

/-- Price of each reader when the marks ignore the bit. -/
def splitRate (n : Noise) (x : ℝ) := marginalGain n x x / flatSlope x

def excess (x r : ℝ) := r * (1 - log x - 2 * log 2) - log (1 - 2*x)

/-- Conditions independent of the law of the shared record. -/
structure Terms (n : Noise) (x : ℝ) : Prop extends Window n x where
  gain : 0 < marginalGain n x x
  sharp : 0 < sideSlope n x
  dull : 0 < flatSlope x
  single : Enough (2 * (1 - n.p)) (x * (2 * (1 - n.p))) (whole n x)
  double : Enough (2 * (1 - n.p)) x (2 * splitRate n x)
  rare : whole n x * (1 - log (x * (2 * n.p))) ≤ 1.37
  usual : whole n x * (1 - log (x * (2 * (1 - n.p)))) * (2 * (1 - n.p)) ≤ 1.48
  first : excess x (splitRate n x) ≤ log 2
  second : excess x (splitRate n x) + log (2 * (1 - n.p)) ≤ log 2 + 2 * information n

namespace Terms
variable (h : Terms n x)
include h

theorem whole_pos : 0 < whole n x := div_pos (mul_pos two_pos h.gain) h.sharp
theorem split_pos : 0 < splitRate n x := div_pos h.gain h.dull

theorem balance : whole n x * sideSlope n x = 2 * marginalGain n x x :=
  div_mul_cancel₀ _ h.sharp.ne'

theorem half_balance : splitRate n x * flatSlope x = marginalGain n x x :=
  div_mul_cancel₀ _ h.dull.ne'

theorem narrow : x ∈ Ioc (0 : ℝ) (1 / 8) :=
  ⟨h.width.1,by linarith only [h.width.2]⟩

variable {g : ℝ} (hg : g ∈ Icc (2 * n.p) (2 * (1 - n.p)))
include hg

theorem loss : whole n x * (1 - log (x * g)) ≤ 1.37 := by
  have a := log_le_log (mul_pos h.width.1 (mul_pos two_pos n.pos))
    (mul_le_mul_of_nonneg_left hg.1 h.width.1.le)
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left a _) h.whole_pos.le) h.rare

/-- Reserve one percent of the price so that equality controls the joint remainder. -/
theorem bill :
    (1.01 * whole n x) * binEntropy (x * g) ≤ 1.386 * (x * g) ∧
    (1.01 * whole n x) * binEntropy (x * g) ≤ 1.5 * x := by
  have m : x*g ∈ Ioc (0:ℝ) 0.14 := h.cell false hg
  have u := (entropy_bounds (Ioc_subset_Icc_self (show x*g ∈ Ioc (0:ℝ) 1 from
    ⟨m.1,m.2.trans (by norm_num)⟩))).2
  rw [envelope_eq] at u
  have k := mul_le_mul_of_nonneg_left u h.whole_pos.le
  constructor
  · linarith only [k,mul_le_mul_of_nonneg_right (h.loss hg) m.1.le,m.1]
  have t : x * (2 * (1-n.p)) ∈ Ioc (0:ℝ) 0.14 :=
    h.cell false ⟨by linarith [n.small],le_rfl⟩
  have d := binEntropy_strictMonoOn.monotoneOn
    (show x*g ∈ Icc (0:ℝ) 2⁻¹ from ⟨m.1.le,by linarith only [m.2]⟩)
    ⟨t.1.le,by linarith only [t.2]⟩ (mul_le_mul_of_nonneg_left hg.2 h.width.1.le)
  have b := d.trans (entropy_bounds ⟨t.1.le,by linarith only [t.2]⟩).2
  rw [envelope_eq] at b
  linarith only [mul_le_mul_of_nonneg_left b h.whole_pos.le,
    mul_le_mul_of_nonneg_left h.usual h.width.1.le,h.width.1]

end Terms

end Tangent

end Rati.Condensation.NoisyParity.Masks.Binary
