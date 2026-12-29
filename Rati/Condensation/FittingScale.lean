/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingScore

/-!
# Scaled scores at the boundary of the simplex

A score may grow logarithmically on rare letters. Weighting it
by the square root of the probability makes its contribution
vanish there. The same scale controls changes of expectations.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

variable {ν : ℕ → Law E} {s : ℕ → E → ℝ} {v : E → ℝ}

def scale (μ : Law E) (l : E → ℝ) := fun i => √(μ.p i) * l i

theorem Envelope.lower (h : Envelope f) (μ : Law E) (P : ProbDist E ℝ) :
    f P ≤ f μ.p + √(chi P.prob μ.p.prob * (9 * Fintype.card E)) + chi P.prob μ.p.prob := by
  obtain ⟨l,g,b⟩ := h μ P
  have k := (shift_square μ P l).trans (mul_le_mul_of_nonneg_left g.moment (chi_nonneg μ _))
  exact b.trans (add_le_add (by linarith only [le_sqrt_of_sq_le k,g.below]) le_rfl)

theorem absCont_of_le (c : ∀ i, Q i ≤ 2 * P i) : AbsCont Q P := by
  intro i a e
  exact a ((Q.nonneg i).antisymm' (by linarith only [c i,e]))

theorem chi_limit_ac (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i)))
    (c : AbsCont Q P) :
    Tendsto (fun j => chi Q.prob (ν j).p.prob) atTop (𝓝 (chi Q.prob P.prob)) := by
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  by_cases e : P i = 0
  · have a : Q i = 0 := Classical.byContradiction fun h => c i h e
    have k (y : ℝ) : (0 - y)^2 / y = y := by
      by_cases h : y = 0
      · simp [h]
      field_simp
      ring
    simp only [a,k]
    exact t i
  exact ((tendsto_const_nhds (x := Q i) |>.sub (t i)).pow 2).div (t i) e

theorem chi_limit (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i)))
    (c : ∀ i, Q i ≤ 2 * P i) :
    Tendsto (fun j => chi Q.prob (ν j).p.prob) atTop (𝓝 (chi Q.prob P.prob)) :=
  chi_limit_ac t (absCont_of_le c)

theorem chi_vanish (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i))) :
    Tendsto (fun j => chi P.prob (ν j).p.prob) atTop (𝓝 0) := by
  simpa only [chi_same] using chi_limit (Q := P) t (fun i => by linarith only [P.nonneg i])

theorem bounded_vanish (c : ∀ j, Score f (ν j) (s j)) (i : E)
    (t : Tendsto (fun j => (ν j).p i) atTop (𝓝 0)) :
    Tendsto (fun j => scale (ν j) (s j) i) atTop (𝓝 0) := by
  have k : Tendsto (fun j => 6 * negMulLog (√((ν j).p i))) atTop (𝓝 0) := by
    simpa using ((continuous_negMulLog.tendsto _).comp t.sqrt).const_mul 6
  refine squeeze_zero_norm (fun j => ?_) k
  rw [Real.norm_eq_abs,scale,abs_mul,abs_of_nonneg (sqrt_nonneg _),negMulLog,
    log_sqrt ((ν j).p.nonneg i)]
  linarith only [mul_le_mul_of_nonneg_left ((c j).bound i) (sqrt_nonneg ((ν j).p i))]

theorem score_limit_ac (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i)))
    (u : ∀ i, Tendsto (fun j => scale (ν j) (s j) i) atTop (𝓝 (v i))) :
    ∃ l, Tendsto (fun j => (ν j).p.expect (s j)) atTop (𝓝 (P.expect l)) ∧
      (∀ i, 0 < P i → v i = √(P i) * l i) ∧
      ∀ Q : ProbDist E ℝ, AbsCont Q P →
        Tendsto (fun j => Q.expect (s j)) atTop (𝓝 (Q.expect l)) := by
  let l := fun i => v i / √(P i)
  have e (i : E) (b : 0 < P i) : v i = √(P i) * l i :=
    (mul_div_cancel₀ _ (sqrt_pos.mpr b).ne').symm
  refine ⟨l,?_,e,fun Q c => ?_⟩
  · refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have eq (i) (j) : (ν j).p i * s j i = √((ν j).p i) * scale (ν j) (s j) i := by
      rw [scale,← mul_assoc,mul_self_sqrt ((ν j).p.nonneg _)]
    have k : P i * l i = √(P i) * v i := by
      rcases (P.nonneg i).eq_or_lt with a|a
      · simp [← a]
      rw [e i a,← mul_assoc,mul_self_sqrt (P.nonneg _)]
    simp only [eq,k]
    exact (t i).sqrt.mul (u i)
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  rcases (P.nonneg i).eq_or_lt with a|a
  · have k : Q i = 0 := Classical.byContradiction fun h => c i h a.symm
    simp [k]
  have o (j) : scale (ν j) (s j) i / √((ν j).p i) = s j i :=
    mul_div_cancel_left₀ _ (sqrt_pos.mpr ((ν j).pos i)).ne'
  have r := (u i).div (t i).sqrt (sqrt_pos.mpr a).ne'
  change Tendsto (fun j => scale (ν j) (s j) i / √((ν j).p i)) atTop (𝓝 (l i)) at r
  simp only [o] at r
  exact r.const_mul (Q i)

theorem score_limit (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i)))
    (u : ∀ i, Tendsto (fun j => scale (ν j) (s j) i) atTop (𝓝 (v i))) :
    ∃ l, Tendsto (fun j => (ν j).p.expect (s j)) atTop (𝓝 (P.expect l)) ∧
      (∀ i, 0 < P i → v i = √(P i) * l i) ∧
      ∀ Q : ProbDist E ℝ, (∀ i, Q i ≤ 2 * P i) →
        Tendsto (fun j => Q.expect (s j)) atTop (𝓝 (Q.expect l)) := by
  obtain ⟨l,a,b,h⟩ := score_limit_ac t u
  exact ⟨l,a,b,fun Q c => h Q (absCont_of_le c)⟩

end Rati.Condensation.TwoReader.Histogram.Fitting
