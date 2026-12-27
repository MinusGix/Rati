/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TableMarginals
import Rati.Condensation.RelativeSample

/-!
# Sampling subprobabilities against an upper law

Fill in the missing mean before applying the relative bound.
The resulting error is measured against the original law.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {I : Type} [Fintype I] {X : Type*} {R ε : ℝ}

def empirical {k : ℕ} [NeZero k] (f : Fin k → X) : Draw X := ⟨_,position k,f⟩

theorem empirical_sample (d : Draw X) (μ : Law I) (f : X → I → ℝ)
    (a : 0 ≤ R) (e : ε ∈ Ioc (0 : ℝ) 1)
    (b : ∀ j i, f (d.get j) i ∈ Icc 0 (R * μ.p i))
    (g : ∀ i, combine d f i ≤ μ.p i) :
    ∃ (k : ℕ) (_ : NeZero k) (u : Fin k → d.Ω),
      log k ≤ log (R + 1) + Cover.sampleCost (Fintype.card I) ε ∧
      ∀ i, |(combine d f i - combine (empirical (d.get ∘ u)) f i) / μ.p i| ≤ ε := by
  have := μ.nonempty
  let z := fun i j => f (d.get j) i / μ.p i + (1 - combine d f i / μ.p i)
  have m (i) : d.law.p.expect (z i) = 1 := by
    simp only [z,ProbDist.expect_add,ProbDist.expect_const,div_eq_mul_inv,
      ProbDist.expect_mul_const]
    unfold combine Draw.eval
    dsimp only [Function.comp_def]
    ring
  have y (i j) : z i j ∈ Icc 0 (R + 1) := by
    have l : 0 ≤ combine d f i := Finset.sum_nonneg fun k _ =>
      mul_nonneg (d.law.p.nonneg _) (b k i).1
    exact ⟨add_nonneg (div_nonneg (b j i).1 (μ.p.nonneg _))
        (sub_nonneg.mpr ((div_le_one (μ.pos i)).mpr (g i))),
      add_le_add ((div_le_iff₀ (μ.pos i)).mpr (b j i).2)
        (sub_le_self _ (div_nonneg l (μ.p.nonneg _)))⟩
  obtain ⟨k,j,u,h,q⟩ := Cover.sample_list d.law z y m (le_add_of_nonneg_left a) e
  refine ⟨k,j,u,h,fun i => ?_⟩
  have r := q i
  simp only [z,Function.comp_def,div_eq_mul_inv,ProbDist.expect_add,ProbDist.expect_mul_const,
    ProbDist.expect_const] at r
  rw [abs_le,div_eq_mul_inv]
  change -ε ≤ (combine d f i - (position k).p.expect (fun x => f (d.get (u x)) i)) * _ ∧ _
  unfold combine empirical at *
  dsimp only [Draw.eval,Function.comp_def] at *
  constructor <;> linarith only [r.1,r.2]

end Rati.Condensation.Law.Marginal
