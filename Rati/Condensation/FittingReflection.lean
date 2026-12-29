/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingScore

/-!
# Reflecting a law about a reference distribution

A mixture of a law and its reflection recovers the reference.
Averaging the two gross prices can save at most the entropy
deficit. The original report credits can only reduce that gain.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

open Experiment

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

def reflect (μ : Law E) (Q : ProbDist E ℝ) (b : ∀ i, Q i ≤ 2 * μ.p i) :
    ProbDist E ℝ where
  prob i := 2 * μ.p i - Q i
  nonneg i := sub_nonneg.mpr (b i)
  sum_eq_one := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,μ.p.sum_eq_one,Q.sum_eq_one]; ring

variable (b : ∀ i, Q i ≤ 2 * μ.p i)

theorem reflect_chi :
    chi (reflect μ Q b).prob μ.p.prob = chi Q.prob μ.p.prob := by
  unfold chi
  exact Finset.sum_congr rfl fun i _ => by unfold reflect; dsimp; ring

theorem reflect_expect (l : E → ℝ) :
    (reflect μ Q b).expect l = 2 * μ.p.expect l - Q.expect l := by
  simp only [expect,reflect,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem reflect_bind :
    (ProbDist.uniform : ProbDist Bool ℝ).bind (fun i => if i then Q else reflect μ Q b) = μ.p := by
  ext j
  rw [bind_apply,Fintype.sum_bool]
  simp [reflect]
  ring

theorem entropy_chi_error (μ : Law E) (Q : ProbDist E ℝ) {X : Type} (x : E → X) :
    Q.expect (surprise μ x) - Weighted.entropy Q.prob x ∈ Icc (0:ℝ) (chi Q.prob μ.p.prob) := by
  obtain ⟨A,_,ρ,z,e⟩ := realize Q
  rw [← expect_mass ρ z e,Weighted.entropy_eq (congrFun e)]
  have d := surprise_map_lower μ ρ z x
  rw [e] at d
  exact ⟨sub_nonneg.mpr (surprise_map_upper μ ρ z x),d.trans (divergence_bound μ Q.nonneg)⟩

theorem reflect_entropy {X : Type} (x : E → X) :
    2 * μ.H x - (Weighted.entropy Q.prob x + Weighted.entropy (reflect μ Q b).prob x)
      ∈ Icc 0 (2 * chi Q.prob μ.p.prob) := by
  have l := entropy_chi_error μ Q x
  have r := entropy_chi_error μ (reflect μ Q b) x
  rw [reflect_expect,average_surprise,reflect_chi] at r
  constructor <;> linarith only [l.1,l.2,r.1,r.2]

variable {X D : Type} [Fintype D] [Nonempty D] {t : ℝ}

theorem reflect_weighted (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) :
    2 * weightedPrice μ x K t w ≤ weightedRate x K t w Q +
      weightedRate x K t w (reflect μ Q b) + 2 * chi Q.prob μ.p.prob := by
  let R := reflect μ Q b
  have base (i : Option Bool) :
      profileBase x Q i + profileBase x R i ≤ 2 * accountBase μ x i := by
    cases i with
    | some j => exact sub_nonneg.mp (reflect_entropy b (x j)).1
    | none => exact sub_nonneg.mp (reflect_entropy b (reports x)).1
  have u := w.expect_mono base
  rw [expect_add,expect_const_mul] at u
  have k := (gross_jensen x K a w (ProbDist.uniform : ProbDist Bool ℝ)
    (fun i => if i then Q else R)).2
  rw [reflect_bind b] at k
  have g : Weighted.entropy μ.p.prob id = μ.H id := Weighted.entropy_eq μ.push_id id
  have avg (f : Bool → ℝ) : ProbDist.uniform.expect f = f true / 2 + f false / 2 := by
    simp [expect,div_eq_mul_inv,mul_comm]
  rw [avg] at k
  simp only [ite_true,Bool.false_eq_true,ite_false,g,gross_positive] at k
  unfold weightedGross at k
  linarith! only [k,u,(reflect_entropy b id).2]

end Rati.Condensation.TwoReader.Histogram.Fitting
