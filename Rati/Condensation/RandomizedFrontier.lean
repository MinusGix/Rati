/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DecisionFrontier
import Rati.Learning.RandomRules

/-!
# Randomizing a common guess fills the convex hull
-/

noncomputable section
namespace Rati.Condensation.Law
open Set Rati.Learning

variable {E S I : Type} [Fintype E] (μ : Law E)

/-- The expected error of a randomized binary guess. -/
def mixedError (x : E → Bool) (s : E → S) (G : Channel S Bool ℝ) :=
  μ.p.expect fun w => (G (s w)).expect fun a => if x w = a then 0 else 1

theorem mixed_pure (x : E → Bool) (s : E → S) (d : S → Bool) :
    μ.mixedError x s (Channel.ofDet d) = μ.error x s d := by
  simp only [mixedError,Channel.ofDet,ProbDist.expect_dirac,error]
  refine μ.p.expect_congr fun w => ?_
  split_ifs <;> rfl

theorem mixed_expect [Fintype S] [DecidableEq S] (x : E → Bool) (s : E → S)
    (G : Channel S Bool ℝ) :
    μ.mixedError x s G = G.rules.expect (μ.error x s) := by
  have e (d : S → Bool) : μ.error x s d = μ.p.expect
      (fun w => if x w = d (s w) then 0 else 1) := by
    rw [← mixed_pure]
    simp [mixedError,Channel.ofDet]
  conv => rhs; change G.rules.expect (fun d => μ.error x s d)
  simp only [mixedError,e,ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := S → Bool))]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [mul_left_comm (G.rules _),← Finset.mul_sum]
  exact congrArg (μ.p w * ·) (G.rules_expect (s w) fun a => if x w = a then 0 else 1).symm

variable {μ} {x : I → E → Bool} {s : E → S} {R : Set (I → ℝ)}

theorem convex_mixed (μ : Law E) (x : I → E → Bool) (s : E → S) :
    Convex ℝ (range fun G => fun i => μ.mixedError (x i) s G) := by
  rintro _ ⟨G,rfl⟩ _ ⟨H,rfl⟩ a b ha hb h
  have e : 1 - b = a := by linarith only [h]
  refine ⟨Channel.mk (fun y => ProbDist.mix b hb (by linarith only [h,ha]) (G y) (H y)),?_⟩
  funext i
  simp only [mixedError,ProbDist.expect_mix,e,ProbDist.expect_add,ProbDist.expect_const_mul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]

/-- A simultaneous list of error caps is achievable by a randomized
guess exactly when a convex combination of deterministic Pareto
points meets every cap. The number of targets is unrestricted. -/
theorem DecisionFrontier.randomized_iff [Finite S] (h : μ.DecisionFrontier x s R)
    (b : I → ℝ) :
    (∃ G, ∀ i, μ.mixedError (x i) s G ≤ b i) ↔ ∃ e ∈ convexHull ℝ R, e ≤ b := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  constructor
  · rintro ⟨G,a⟩
    choose e m r using h.lower
    refine ⟨_,(convex_convexHull ℝ R).sum_mem (fun d _ => G.rules.nonneg d) G.rules.sum_eq_one
      (fun d _ => subset_convexHull ℝ _ (m d)),fun i => ?_⟩
    refine le_trans ?_ (a i)
    rw [mixed_expect]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact G.rules.expect_mono (fun d => r d i)
  rintro ⟨e,k,u⟩
  have sub : R ⊆ range (fun G => fun i => μ.mixedError (x i) s G) := by
    intro z m
    obtain ⟨d,t⟩ := h.attain z m
    exact ⟨Channel.ofDet d,funext fun i => (mixed_pure _ _ _ _).trans (t i)⟩
  obtain ⟨G,rfl⟩ := convexHull_min sub (convex_mixed _ _ _) k
  exact ⟨G,u⟩

end Rati.Condensation.Law
