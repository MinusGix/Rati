/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingGap

/-!
# A criterion for eliminating the square-root term

Either one fixed source has a square-root gap at every length
up to a constant, or the leading coefficient vanishes uniformly
over the entire simplex. Agreement of the local supporting scores
on each support distinguishes these cases.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

variable {n : ℕ} [NeZero n]

def SmallBias (f : ProbDist E ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (P : ProbDist E ℝ) (n : ℕ) [NeZero n],
    bias f P n ≤ ε * √(n:ℝ) + C

theorem no_gap (s : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n : ℕ) [NeZero n],
    bias f P n ≤ ε * √(n:ℝ) + C) : ¬ RootGap f P := by
  rintro ⟨c,C,p,k⟩
  obtain ⟨B,b⟩ := s (c/2) (half_pos p)
  have v : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,u,r⟩ := ((v.eventually (eventually_gt_atTop ((B+C)/(c/2)))).and
    (eventually_gt_atTop 0)).exists
  have : NeZero n := ⟨r.ne'⟩
  linarith only [(div_lt_iff₀ (half_pos p)).mp u,b n,k n]

theorem SmallBias.no_gap (s : SmallBias f) (P : ProbDist E ℝ) : ¬ RootGap f P := by
  apply Fitting.no_gap
  intro ε e
  obtain ⟨C,b⟩ := s ε e
  exact ⟨C,b P⟩

theorem bias_limit (f : ProbDist E ℝ → ℝ) (h : Envelope f)
    {ν : ℕ → Law E} (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i)))
    (n : ℕ) [NeZero n] :
    Tendsto (fun j => bias f (ν j).p n) atTop (𝓝 (bias f P n)) := by
  refine Tendsto.sub ?_ ((h.limit t).const_mul (n:ℝ))
  refine tendsto_finsetSum Finset.univ fun w _ => ?_
  simp only [ProbDist.iid_apply]
  exact (tendsto_finsetProd Finset.univ fun i _ => t (w i)).mul_const _

theorem small_of_agreement (h : Envelope f) (a : ∀ P, Agrees f P) : SmallBias f := by
  intro ε e
  obtain ⟨C,_,r⟩ := uniform_empirical_of_agreement h a e
  refine ⟨C,fun P n _ => ?_⟩
  obtain ⟨A,_,ρ,p,k⟩ := realize P
  obtain ⟨ν,t⟩ := approximate ρ p
  rw [k] at t
  apply le_of_tendsto (bias_limit f h t n)
  refine Eventually.of_forall fun j => ?_
  unfold bias
  rw [sub_le_iff_le_add]
  exact (r (ν j) n).trans_eq (by ac_rfl)

theorem criterion (h : Envelope f) (b : ∀ Q, 0 ≤ f Q) :
    SmallBias f ↔ ∀ P, Agrees f P :=
  ⟨fun s P => Classical.byContradiction fun k => s.no_gap P (disagrees b k),small_of_agreement h⟩

theorem dichotomy (h : Envelope f) (b : ∀ Q, 0 ≤ f Q) :
    ¬ SmallBias f ↔ ∃ P, RootGap f P := by
  constructor
  · intro s
    rw [criterion h b] at s
    obtain ⟨P,k⟩ := not_forall.mp s
    exact ⟨P,disagrees b k⟩
  rintro ⟨P,k⟩ s
  exact s.no_gap P k

end Rati.Condensation.TwoReader.Histogram.Fitting
