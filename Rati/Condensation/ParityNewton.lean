/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLinearSystem

/-!
# The simultaneous update for the priority crossing

Work with twice the three discrepancies. The first does not involve
the right mark, and the last uses the entropy of the three flags.
All arithmetic, including the approximate derivative, is rational.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Rati.Condensation.Bracket

namespace Point

variable {K : Type} [Field K] (x : Point K)

/-- The probability of the second announcement. -/
def mass := (1 - (1 - x.p)*x.q)*x.r / 2

/-- The probability of silence. -/
def quiet := 1 - x.q/2 - x.mass

theorem real_mass (x : Point ℚ) : x.real.mass = (x.mass : ℝ) := by simp [mass, real]

theorem real_quiet (x : Point ℚ) : x.real.quiet = (x.quiet : ℝ) := by
  simp [quiet, real, mass]

end Point

variable (b : ℕ) (x : Point ℚ)

/-- Minus the residuals, in the order side, left, total. -/
def rhs : Point ℚ :=
  let H := binaryBits b
  let h := H x.p
  let s := atomBits b (x.q/2) + atomBits b x.mass + atomBits b x.quiet
  ⟨h - H (x.p*x.q) - H ((1-x.p)*x.q),
   h - H (x.p*x.r) - (1-x.q)*H ((1-x.p)*x.r),
   2 * logBits b 2 - 2*s - h⟩

/-- The two slopes of the three-way entropy on the probability simplex. -/
def firstSlope := logBits b x.quiet - logBits b (x.q/2)

def otherSlope := logBits b x.quiet - logBits b x.mass

/-- Approximate the derivative using the same log routine as for the values. -/
def jacobian : Rows ℚ :=
  let s := binarySlope b
  let u := s x.p
  let z := otherSlope b x
  ⟨u - x.q*(s (x.p*x.q) - s ((1-x.p)*x.q)),
   x.p * s (x.p*x.q) + (1-x.p)*s ((1-x.p)*x.q),
   u - x.r*(s (x.p*x.r) - (1-x.q)*s ((1-x.p)*x.r)),
   binaryBits b ((1-x.p)*x.r),
   x.p*s (x.p*x.r) + (1-x.q)*(1-x.p)*s ((1-x.p)*x.r),
   u + z*x.r*x.q,
   firstSlope b x - z*x.r*(1-x.p),
   z*(1-(1-x.p)*x.q)⟩

def step : Point ℚ :=
  let v := (jacobian b x).solve (rhs b x)
  ⟨chop b (x.p + v.p), chop b (x.q + v.q), chop b (x.r + v.r)⟩

/-- Each round doubles the number of guaranteed bits beyond the first 19. -/
def digits (n : ℕ) := 19 + 40 * 2^n

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
