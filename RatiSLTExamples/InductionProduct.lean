/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionThreshold
import RatiSLT.InductionRegion
import SLT.VolumeScaling.LFoldProduct

/-!
# Trading and search on the product coin in every dimension

For d+1 factors the zero set consists of intersecting coordinate
hyperplanes. The existing sharp sublevel volume gives the logarithmic
term in realized profit and a reciprocal logarithmic factor in search
work. The same model crosses the settlement threshold when the cost or
the clock changes.
-/

noncomputable section
namespace Rati.SLT.ProductDisclosure

open Rati.SLT.Disclosure Filter MeasureTheory SingularLearningTheory Asymptotics

abbrev Parameter (d : ℕ) := Fin (d + 1) → ℝ

def box (d : ℕ) : Set (Parameter d) := Set.univ.pi fun _ => Set.Icc (-1) 1

def K (d : ℕ) (w : Parameter d) : ℝ := (∏ i, w i)^2

def evidence (d : ℕ) := Z volume (box d) (K d)

theorem regular (d : ℕ) : Volume volume (box d) (K d) (1/2) (d+1) := by
  have hc : IsCompact (box d) := isCompact_univ_pi fun _ => isCompact_Icc
  exact ⟨(hasLLCOn_prod_sq d).hasLLCExponentsOn (by positivity), hc.measurableSet,
    hc.measure_lt_top.ne, by unfold K; fun_prop, fun _ _ => sq_nonneg _⟩

theorem unit {d : ℕ} (w : Parameter d) (hw : w ∈ box d) : K d w ≤ 1 := by
  have a := abs_prod_le_one hw
  unfold K
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) a

theorem profit_rate (d : ℕ) :
    (fun n => profit (missing (evidence d)) (fun _ => 1) n -
      (Real.log n / 2 - d * Real.log (Real.log n))) =O[atTop] (fun _ => (1:ℝ)) := by
  refine (regular d).one_share.congr (fun n => ?_) (fun _ => rfl)
  unfold evidence
  ring

theorem search_rate (d : ℕ) :
    effort (evidence d) =Θ[atTop]
      (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * Real.log n ^ (-(d:ℝ))) := by
  unfold evidence
  simpa only [show (1:ℝ) - (d + 1) = -(d:ℝ) by ring] using (regular d).query_rate

theorem effort_test (d n : ℕ) (B : ℝ) :
    ((regular d).evidence.oracle n).Can B ↔ effort (evidence d) n ≤ B :=
  (regular d).evidence.query n B

theorem phase (d : ℕ) {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    (∃ q, Efficient q ∧ Settled (curve volume (box d) (fun w => K d w ^ a) (K d) r) q) ↔
      r * a ≤ 1 :=
  (regular d).loss_power (by norm_num) unit ha hr

/-- A single explicit rescaling always produces a high-likelihood
candidate, even before any sampling. This changes the proposal and
does not generate the unrestricted posterior. -/
def shrink {d : ℕ} (n : ℕ) (w : Parameter d) : Parameter d :=
  fun i => if i = 0 then w i / (n+1) else w i

theorem shrunk {d : ℕ} (n : ℕ) {w : Parameter d} (hw : w ∈ box d) :
    shrink n w ∈ box d ∧ (n:ℝ) * K d (shrink n w) ≤ 1 := by
  have e : (∏ i, shrink n w i) = (∏ i, w i) / (n+1) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [shrink, div_mul_eq_mul_div]
  constructor
  · intro i hi
    have hi' := hw i hi
    simp only [shrink]
    split
    · rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> linarith [hi'.1, hi'.2, Nat.cast_nonneg (α := ℝ) n]
    exact hi'
  · rw [K, e, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hu := unit w hw
    unfold K at hu
    nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Rati.SLT.ProductDisclosure
