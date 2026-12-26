/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityScoreDistance

/-!
# A recovered parity model from an arbitrary report table

Maximize signed covariance on the observed table. Performance is
measured on the original distribution, including unseen reports.
The finite optimization is an existence statement with no claim
of efficient maximization.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
variable [Fintype X]

/-- The returned noise can be read directly from the score of the rule. -/
def level (P : ProbDist (X × X) ℝ) (a : Rule X) := (1 - score P a) / 2

def Best (P : ProbDist (X × X) ℝ) (a : Rule X) := ∀ c, score P c ≤ score P a

theorem best_exists (P : ProbDist (X × X) ℝ) : ∃ a, Best P a := by
  classical
  obtain ⟨a,_,best⟩ := Finset.univ.exists_max_image (score P) Finset.univ_nonempty
  exact ⟨a,fun c => best c (Finset.mem_univ _)⟩

/-- Any rule competitive with the latent labels suffices. It is enough
to control estimation errors on these two rules. -/
theorem estimate (e : Experiment n μ x b) {P : ProbDist (X × X) ℝ} {a : Rule X}
    {ε η : ℝ} (best : score P (labels x b) ≤ score P a + η)
    (low : score (observed μ x) (labels x b) - score P (labels x b) ≤ ε)
    (high : score P a - score (observed μ x) a ≤ ε) (hη : 0 ≤ η) :
    |level P a - n.p| ≤ (ε + η) / 2 ∧
    ∃ k, (1 - 2 * n.p) * errors μ b (orientBy k ∘ applyRule a x) ≤ 2 * ε + η := by
  rw [hit e] at low
  obtain ⟨k,t⟩ := gap e a
  constructor
  · rw [level,abs_le]
    constructor <;> linarith only [best,low,high,upper e a,hη]
  exact ⟨k,by linarith only [best,low,high,t]⟩

/-- Robust without knowing any lower bound on cell masses. The new
table can have zeros even where the true table has full support. -/
theorem Best.robust (e : Experiment n μ x b) {P : ProbDist (X × X) ℝ} {a : Rule X}
    (h : Best P a) :
    let δ := tvDist P (observed μ x)
    |level P a - n.p| ≤ 2 * δ ∧
    ∃ k, (1 - 2 * n.p) * errors μ b (orientBy k ∘ applyRule a x) ≤ 8 * δ := by
  have l := (abs_le.mp (score_distance P (observed μ x) (labels x b))).1
  obtain ⟨g,k,r⟩ := estimate e (P := P) (a := a)
    (show score P (labels x b) ≤ score P a + 0 by simpa using h _)
    (show _ ≤ 4 * tvDist P (observed μ x) by linarith only [l])
    (abs_le.mp (score_distance P (observed μ x) a)).2 le_rfl
  exact ⟨by linarith only [g],k,by linarith only [r]⟩

omit [Fintype X] in
private theorem mistake (e : Experiment n μ x b) (a : Rule X) (k i : Bool) (w : E)
    (bad : Words.read i (b w) ≠ Words.read i (orientBy k (applyRule a x w))) :
    μ.mass (x i) (x i w) ≤ errors μ b (orientBy k ∘ applyRule a x) := by
  let c := orientBy k ∘ applyRule a x
  have pos (j) : 0 ≤ err μ b c j := by
    rw [err,← μ.p.expect_const 0]
    exact μ.p.expect_mono fun _ => by unfold miss; split <;> norm_num
  have side : μ.mass (x i) (x i w) ≤ err μ b c i := by
    rw [mass,err,ProbDist.expect]
    apply Finset.sum_le_sum
    intro v _
    split
    · rename_i eq
      have same : Words.read i (c v) = Words.read i (c w) := by
        cases i
        · exact congrArg (fun t => decide (a false t = k)) eq
        exact congrArg (fun t => decide (a true t = k)) eq
      change Words.read i (b w) ≠ Words.read i (c w) at bad
      rw [show Words.read i (b v) = Words.read i (b w) from e.reads i eq,same,miss,
        ite_eq_right bad,mul_one]
    exact mul_nonneg (μ.pos v).le (by unfold miss; split <;> norm_num)
  cases i
  · exact side.trans (le_add_of_nonneg_right (pos true))
  exact side.trans (le_add_of_nonneg_left (pos false))

/-- All local decisions are correct wherever the corresponding report
has enough mass. Their orientation is chosen once for both sides. -/
theorem Best.recover (e : Experiment n μ x b) {P : ProbDist (X × X) ℝ} {a : Rule X}
    (h : Best P a) :
    ∃ k, ∀ i w, 8 * tvDist P (observed μ x) < (1 - 2 * n.p) * μ.mass (x i) (x i w) →
      Words.read i (b w) = Words.read i (orientBy k (applyRule a x w)) := by
  obtain ⟨k,r⟩ := (h.robust e).2
  refine ⟨k,fun i w high => ?_⟩
  by_contra bad
  exact high.not_ge ((mul_le_mul_of_nonneg_left (mistake e a k i w bad)
    (by linarith only [n.small] : 0 ≤ 1 - 2 * n.p)).trans r)

theorem Best.exact (e : Experiment n μ x b) {a : Rule X} (h : Best (observed μ x) a) :
    level (observed μ x) a = n.p ∧ ∃ k, ∀ w, b w = orientBy k (applyRule a x w) := by
  obtain ⟨k,g⟩ := h.recover e
  refine ⟨by rw [level,le_antisymm (upper e a) ((hit e).symm.trans_le (h _))]; ring,
    k,fun w => ?_⟩
  have t (i) := g i w (by
    rw [tvDist_self,mul_zero]
    exact mul_pos (by linarith [n.small]) (μ.mass_pos _ _))
  exact Prod.ext (t false) (t true)

end Rati.Condensation.NoisyParity.Refined.Fit
