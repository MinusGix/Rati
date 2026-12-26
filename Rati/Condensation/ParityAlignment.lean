/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMargin

/-!
# Align a candidate binary partition with the true pair up to a single flip

Average over independent row and column draws, not two reports in the
same world. This is the measure with respect to which the likelihood
matrix is a density.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

namespace Fit
variable {E : Type} [Fintype E] (μ : Law E) (b a : E → Bool × Bool)

/-- Average absolute discrepancy between two tables, weighted by
the product of the two true marginals. -/
def distance (f g : Ratios E) :=
  μ.p.expect (fun w => μ.p.expect (fun v => |f w v - g w v|))

theorem triangle (f g h : Ratios E) :
    distance μ f g ≤ distance μ f h + distance μ h g := by
  unfold distance
  rw [← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro w
  rw [← ProbDist.expect_add]
  exact ProbDist.expect_mono _ fun v => abs_sub_le _ _ _

theorem symmetric (f g : Ratios E) : distance μ f g = distance μ g f := by
  unfold distance
  simp only [abs_sub_comm]

def miss (x y : Bool) : ℝ := if x = y then 0 else 1

/-- Mistakes on a single side. -/
def err (i : Bool) :=
  μ.p.expect (fun w => miss (Words.read i (b w)) (Words.read i (a w)))

/-- Fraction of independently drawn cells on which agreement is
predicted incorrectly. -/
def mismatch :=
  μ.p.expect (fun w => μ.p.expect (fun v =>
    miss (decide ((b w).1 = (b v).2)) (decide ((a w).1 = (a v).2))))

private theorem mismatch_bit (x y u v : Bool) :
    miss (decide (x = y)) (decide (u = v)) =
      miss x u + miss y v - 2 * miss x u * miss y v := by
  cases x <;> cases y <;> cases u <;> cases v <;> norm_num [miss]

theorem mismatch_eq : mismatch μ b a =
    err μ b a false + err μ b a true - 2 * err μ b a false * err μ b a true := by
  unfold mismatch err
  simp only [mismatch_bit,ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,
    ProbDist.expect_const,Words.read,ite_false,ite_true,Bool.false_eq_true]
  rw [ProbDist.expect_mul_const,ProbDist.expect_const_mul]

theorem mismatch_flip (k : Bool) :
    mismatch μ b (orientBy k ∘ a) = mismatch μ b a := by
  apply ProbDist.expect_congr
  intro w
  apply ProbDist.expect_congr
  intro v
  simp only [Function.comp_apply]
  apply congrArg (miss _)
  apply decide_eq_decide.mpr
  cases k <;> simp [orientBy]

def errors := err μ b a false + err μ b a true

private theorem complement (i) :
    err μ b (orientBy false ∘ a) i + err μ b (orientBy true ∘ a) i = 1 := by
  rw [err,err,← ProbDist.expect_add]
  refine Eq.trans ?_ (μ.p.expect_const 1)
  apply ProbDist.expect_congr
  intro w
  have unit (x y : Bool) : miss x (decide (y = false)) + miss x (decide (y = true)) = 1 := by
    cases x <;> cases y <;> norm_num [miss]
  cases i
  · exact unit (b w).1 (a w).1
  exact unit (b w).2 (a w).2

theorem align :
    ∃ k, errors μ b (orientBy k ∘ a) ≤ 1 ∧
      errors μ b (orientBy k ∘ a) ≤ 2 * mismatch μ b a := by
  have pick : ∃ k, errors μ b (orientBy k ∘ a) ≤ 1 := by
    by_contra! bad
    have d := bad false
    have e := bad true
    unfold errors at d e
    linarith only [d,e,complement μ b a false,complement μ b a true]
  obtain ⟨k,h⟩ := pick
  refine ⟨k,h,?_⟩
  rw [← mismatch_flip μ b a k,mismatch_eq]
  let u := err μ b (orientBy k ∘ a) false
  let v := err μ b (orientBy k ∘ a) true
  change u + v ≤ 2 * (u + v - 2 * u * v)
  have lo : 0 ≤ u + v := by
    have pos (i) : 0 ≤ err μ b (orientBy k ∘ a) i := by
      rw [err,← μ.p.expect_const 0]
      exact μ.p.expect_mono fun _ => by unfold miss; split <;> norm_num
    exact add_nonneg (pos false) (pos true)
  linarith only [sq_nonneg (u-v),mul_nonneg lo (sub_nonneg.mpr (show u + v ≤ 1 from h))]

end Fit

end Rati.Condensation.NoisyParity.Refined
