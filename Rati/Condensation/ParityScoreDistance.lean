/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityScore
import Rati.Learning.Minimax

/-!
# The covariance score is 4-Lipschitz in total variation

Use the left mean from the first table and the right mean from the
second. This expresses the difference of scores as a difference
of expectations of the same bounded test.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {X : Type} [Fintype X]

private theorem unit {Y : Type} [Fintype Y] (P : ProbDist Y ℝ) (f : Y → Bool) :
    P.expect (NoisyParity.sign ∘ f) ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · rw [← P.expect_const (-1)]
    exact P.expect_mono fun z => by cases h : f z <;> norm_num [NoisyParity.sign,h]
  rw [← P.expect_const 1]
  exact P.expect_mono fun z => by cases h : f z <;> norm_num [NoisyParity.sign,h]

private def centered (a c : ℝ) (z : Bool × Bool) :=
  NoisyParity.sign z.1 * NoisyParity.sign z.2 -
    a * NoisyParity.sign z.2 - NoisyParity.sign z.1 * c

private theorem width {a c : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hc : c ∈ Icc (-1 : ℝ) 1)
    (u v : Bool × Bool) : centered a c u ≤ centered a c v + 4 := by
  rcases u with ⟨_|_,_|_⟩ <;> rcases v with ⟨_|_,_|_⟩ <;>
    simp only [centered,NoisyParity.sign,Bool.false_eq_true,ite_true,ite_false] <;>
    linarith only [ha.1,ha.2,hc.1,hc.2]

theorem score_distance (P Q : ProbDist (X × X) ℝ) (a : Rule X) :
    |score P a - score Q a| ≤ 4 * tvDist P Q := by
  let f := fun z : X × X => a false z.1
  let g := fun z : X × X => a true z.2
  let l := P.expect (NoisyParity.sign ∘ f)
  let r := Q.expect (NoisyParity.sign ∘ g)
  let t := fun z => centered l r (f z,g z)
  have eq : score P a - score Q a = P.expect t - Q.expect t := by
    simp only [t,centered,l,r,f,g,score,Function.comp_def,ProbDist.expect_sub,
      ProbDist.expect_const_mul,ProbDist.expect_mul_const]
    ring
  obtain ⟨v,_,h⟩ := Finset.univ.exists_min_image (centered l r) Finset.univ_nonempty
  have k := abs_expect_sub_le_tvDist_of_bounds P Q t
    (a := centered l r v) (b := centered l r v + 4)
    (fun _ => h _ (Finset.mem_univ _)) (fun z => width (unit P f) (unit Q g) (f z,g z) v)
  rw [eq]
  simpa using k

end Rati.Condensation.NoisyParity.Refined.Fit
