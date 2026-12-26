/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagUnion

/-!
# Stochastic observations of two majority flags

The flag geometry uses only a deterministic pair of decisions. Their
underlying observation can be randomized in each cell. Keeping these
two objects separate lets the same estimates apply to finite label
tables and to conditional label distributions.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- A conditional probability of speaking with the same majority decisions as E. -/
structure Observation where
  d : I × J → ℝ
  d_mem : ∀ w, d w ∈ Icc (0 : ℝ) 1
  rows : ∀ i, E.majority i = if 1/2 ≤ (E.cond i).expect (fun j => d (i,j)) then 1 else 0
  cols : ∀ j, E.swap.majority j = if 1/2 ≤ (E.swap.cond j).expect (fun i => d (i,j)) then 1 else 0

def observed : E.Observation := ⟨E.d,E.d_mem,fun _ => rfl,fun _ => rfl⟩

namespace Observation
variable {E} (f : E.Observation)

def swap : E.swap.Observation := ⟨fun w => f.d w.swap,fun w => f.d_mem w.swap,f.cols,f.rows⟩

def mass := E.P.expect f.d

def freq (i : I) := (E.cond i).expect (fun j => f.d (i,j))

theorem freq_mem (i : I) : f.freq i ∈ Icc (0 : ℝ) 1 :=
  ⟨mean_nonneg _ (fun j => (f.d_mem (i,j)).1),
    ((E.cond i).expect_mono (fun j => (f.d_mem (i,j)).2)).trans_eq ((E.cond i).expect_const 1)⟩

theorem flag (i : I) : E.majority i = if 1/2 ≤ f.freq i then 1 else 0 := f.rows i

/-- A rare label with neither reader flagged. -/
def stray := E.P.expect (fun w => f.d w * (1 - E.union w))

/-- The frequent label despite at least one flag. -/
def erasure := E.P.expect (fun w => (1 - f.d w) * E.union w)

/-- A silent column flag in an unflagged row. -/
def hidden (w : I × J) := (1 - f.d w) * (1 - E.majority w.1) * E.swap.majority w.2

def hiddenMass := E.P.expect f.hidden

theorem stray_nonneg : 0 ≤ f.stray := mean_nonneg _ fun w =>
  mul_nonneg (f.d_mem w).1 (sub_nonneg.mpr (E.ideal.d_mem w).2)

theorem erasure_nonneg : 0 ≤ f.erasure := mean_nonneg _ fun w =>
  mul_nonneg (sub_nonneg.mpr (f.d_mem w).2) (E.ideal.d_mem w).1

theorem hidden_nonneg (w : I × J) : 0 ≤ f.hidden w :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr (f.d_mem w).2)
    (sub_nonneg.mpr (E.majority_mem w.1).2)) (E.swap.majority_mem w.2).1

theorem hiddenMass_nonneg : 0 ≤ f.hiddenMass := mean_nonneg _ f.hidden_nonneg

theorem hidden_total : f.hiddenMass + f.swap.hiddenMass ≤ f.erasure := by
  rw [hiddenMass,hiddenMass,mean_swap,← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro w
  change (1-f.d w)*(1-E.majority w.1)*E.swap.majority w.2 +
    (1-f.d w)*(1-E.swap.majority w.2)*E.majority w.1 ≤ (1-f.d w)*E.union w
  rw [union]
  linarith only [mul_nonneg (sub_nonneg.mpr (f.d_mem w).2)
    (mul_nonneg (E.majority_mem w.1).1 (E.swap.majority_mem w.2).1)]

theorem mass_split : f.mass - E.ideal.mass = f.stray - f.erasure := by
  change E.P.expect f.d - E.P.expect E.union = _
  rw [stray,erasure,← ProbDist.expect_sub,← ProbDist.expect_sub]
  apply congrArg E.P.expect
  funext w
  ring

theorem erasure_swap : f.swap.erasure = f.erasure := by
  rw [erasure,mean_swap]
  simp only [union_swap]
  rfl

theorem stray_swap : f.swap.stray = f.stray := by
  rw [stray,mean_swap]
  simp only [union_swap]
  rfl

end Observation
end RareEvent

end Rati.Condensation.NoisyParity.Masks.Weak
