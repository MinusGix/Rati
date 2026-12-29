/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ExperimentMixture
import Rati.Condensation.ExactFrontier

/-!
# One optimal experiment and one hardest decision

Fix the input law for charging entropy. The prior used for
decisions may reweight the rows of the conditional experiment.
The hardest decision works even against a designer who learns
the prior and utility before choosing any finite output alphabet.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Rati.Learning Law

open Channel Rati.Math
variable {E X D A : Type} [Fintype E] [Fintype D] [Fintype A]
    {μ : Law E} {x : Bool → E → X} {v : ℝ}

theorem Allocated.action {v : Option Bool → ℝ} {L : Channel E A ℝ}
    (l : Allocated μ x L v) [Nonempty D]
    (π : ProbDist E ℝ) (u : E → D → ℝ) :
    ∃ M : Channel E D ℝ, Allocated μ x M v ∧ L.bayesValue π u = M.bayesValue π u := by
  classical
  let f := weighted π u
  obtain ⟨a,b⟩ := finMax_exists (L.payoff f)
  let M := (Channel.ofDet a).comp L
  have h : L.BlackwellDominates M := ⟨_,rfl⟩
  refine ⟨M,l.post _,le_antisymm ?_ (h.optimum_le f)⟩
  have k : M.score f = L.payoff f a := Simulation.score_ofDet _ _ _
  exact b.trans_le (k.symm.trans_le (le_finMax (M.payoff f) _root_.id))

theorem Dominated.action {L : Channel E A ℝ} (l : Dominated μ x L v) [Nonempty D]
    (π : ProbDist E ℝ) (u : E → D → ℝ) :
    ∃ M : Channel E D ℝ, Dominated μ x M v ∧ L.bayesValue π u = M.bayesValue π u := by
  obtain ⟨M,b,g⟩ := (allocated_iff.mpr l).action π u
  exact ⟨M,allocated_iff.mp b,g⟩

/-- The output alphabet is allowed to change with the designer. -/
def Obstruction (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (v t : ℝ)
    (π : ProbDist E ℝ) (u : E → D → ℝ) [Nonempty D] : Prop :=
  UnitPayoff u ∧ ∀ {B : Type} [Fintype B] (L : Channel E B ℝ), Dominated μ x L v →
    t ≤ K.bayesValue π u - L.bayesValue π u

variable [Nonempty D]

/-- One problem gives the full minimax loss against every design. -/
theorem hardest (K : Channel E D ℝ) (b : singleRate μ x ≤ v) :
    ∃ π u, Obstruction μ x K v (minimumError μ x K v) π u := by
  have : Nonempty E := μ.nonempty
  let C (L : Channel E D ℝ) (p : ℝ) := Dominated μ x L v ∧ p = 0
  have conv : ConvexDesign C := by
    rintro L M _ _ ⟨l,rfl⟩ ⟨m,rfl⟩ a c ha hc s
    obtain ⟨N,k,d⟩ := dominated_convex μ x l m ha hc s
    simp only [smul_eq_mul,← add_mul,s,one_mul] at k
    exact ⟨N,⟨k,by ring⟩,d⟩
  have lower (L : Channel E D ℝ) (p : ℝ) (l : C L p) :
      minimumError μ x K v ≤ L.deficiency K + p := by
    rw [l.2,add_zero]
    obtain ⟨F,B,i,j,ν,z,q,h,c,d⟩ := l.1
    refine (least_error K b).2 ⟨F,B,i,j,ν,z,q,h,c,?_⟩
    simpa only [zero_add] using (simulates_zero.mpr d).trans (best_simulation L K).1
  obtain ⟨π,u,r,g⟩ := conv.decision (fun _ _ l G => ⟨l.1.post G,l.2⟩) K lower
  refine ⟨π,u,r,?_⟩
  intro B _ L l
  obtain ⟨M,c,e⟩ := l.action π u
  rw [e]
  simpa using g M 0 ⟨c,rfl⟩

/-- The archive moves first on the upper bound. The tester moves
first on the lower bound. Both are attained at the same number. -/
theorem saddle (K : Channel E D ℝ) (b : singleRate μ x ≤ v) :
    ∃ (L : Channel E D ℝ) (π : ProbDist E ℝ) (u : E → D → ℝ),
      ExactAt μ x L v ∧ L.Simulates K (minimumError μ x K v) ∧
      Obstruction μ x K v (minimumError μ x K v) π u ∧
      K.bayesValue π u - L.bayesValue π u = minimumError μ x K v := by
  have : Nonempty E := μ.nonempty
  obtain ⟨L,e,_,a⟩ := closest K b
  obtain ⟨π,u,h⟩ := hardest K b
  have f := simulates_iff_deficiency.mpr a.le
  exact ⟨L,π,u,e,f,h,le_antisymm (sub_le_iff_le_add'.mpr
    (f.bayes ((least_error K b).1.nonneg.2) π h.1)) (h.2 L (exact_iff_dominated.mp e))⟩

end Rati.Condensation.TwoReader.Experiment
