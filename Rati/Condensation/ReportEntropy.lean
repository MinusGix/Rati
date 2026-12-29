/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.GrossAccount
import Rati.Condensation.EmpiricalRate
import Rati.Condensation.DesignEnvelope

/-!
# Report entropies on the closed probability simplex

The expected entropy of an empirical report is at most its
true entropy. The difference over a whole word is at most the
source alphabet size minus one.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Relative

variable {E F X : Type} [Fintype E] [Fintype F] {n : ℕ} [NeZero n]

def profileBase (x : Bool → E → X) (P : ProbDist E ℝ) : Option Bool → ℝ
  | some j => Weighted.entropy P.prob (x j)
  | none => Weighted.entropy P.prob (reports x)

theorem profileBase_mass (x : Bool → E → X) (κ : Law F) (p : F → E)
    {P : ProbDist E ℝ} (e : κ.mass p = P.prob) (i : Option Bool) :
    profileBase x P i = accountBase κ (fun j => x j ∘ p) i := by
  cases i with
  | some j => exact Weighted.entropy_eq (congrFun e) (x j)
  | none => exact Weighted.entropy_eq (congrFun e) (reports x)

theorem profileBase_sample (x : Bool → E → X) (u : Sample E n) (i : Option Bool) :
    profileBase x (Law.empirical u) i = accountBase (position n) (fun j => x j ∘ u) i := by
  classical
  apply profileBase_mass
  funext e
  simp [Law.empirical,Law.mass,position,ProbDist.map_apply]

theorem sample_expect (u : Sample E n) (f : E → ℝ) :
    (position n).p.expect (f ∘ u) = (Law.empirical u).expect f := by
  classical
  apply expect_mass
  funext e
  simp [Law.empirical,Law.mass,position,ProbDist.map_apply]

theorem empirical_base (μ : Law E) (x : Bool → E → X) (i : Option Bool) :
    (μ.iid n).p.expect (fun z => profileBase x (Law.empirical z) i) ≤ accountBase μ x i := by
  have avg {Y : Type} (y : E → Y) :
      (μ.iid n).p.expect (fun z => (position n).H (y ∘ z)) ≤ μ.H y := by
    refine ((μ.iid n).p.expect_mono fun z => surprise_map_upper μ (position n) z y).trans_eq ?_
    simp_rw [sample_expect]
    exact empirical_unbiased μ n _
  simp_rw [profileBase_sample]
  cases i with
  | some j => exact avg (x j)
  | none => exact avg (reports x)

variable (μ : Law E) (n : ℕ) [NeZero n]

theorem empirical_entropy {Y : Type} (y : E → Y) :
    n * (μ.H y - (μ.iid n).p.expect (fun z => Weighted.entropy (Law.empirical z).prob y))
      ∈ Icc (0:ℝ) (Fintype.card E - 1 : ℝ) := by
  classical
  have m (z : Sample E n) : (position n).mass z = (Law.empirical z).prob := by
    funext e
    simp [Law.empirical,Law.mass,position,ProbDist.map_apply]
  have d (z : Sample E n) : (Law.empirical z).expect (surprise μ y) -
      Weighted.entropy (Law.empirical z).prob y ∈
        Icc (0:ℝ) (chi (Law.empirical z).prob μ.p.prob) := by
    rw [Weighted.entropy_eq (congrFun (m z)),← sample_expect]
    refine ⟨sub_nonneg.mpr (surprise_map_upper μ (position n) z y),?_⟩
    have l := surprise_map_lower μ (position n) z y
    rw [m] at l
    exact l.trans (divergence_bound μ (Law.empirical z).nonneg)
  have lo := (μ.iid n).p.expect_mono (fun z => (d z).1)
  have hi := (μ.iid n).p.expect_mono (fun z => (d z).2)
  rw [expect_const,expect_sub,empirical_unbiased,average_surprise] at lo
  rw [expect_sub,empirical_unbiased,average_surprise] at hi
  exact ⟨mul_nonneg (Nat.cast_nonneg _) lo,
    (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (empirical_chi μ n)⟩

end Rati.Condensation.TwoReader.Histogram
