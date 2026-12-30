/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingScore

/-!
# Tangents along every face of the simplex

The signed adjustment of the private charges only needs to
operate on letters in the support. Missing letters contribute
nothing when testing a direction inside the same face.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

theorem mass_embedding {A : Type} [Fintype A] (ν : Law A) (e : A ↪ E)
    (h : ν.mass e = P.prob) (i : A) : P (e i) = ν.p i := by
  rw [← h,← ν.push_id i]
  exact mass_congr (fun j => e.injective.eq_iff)

theorem support_upper {X : Type} (x : Bool → E → X) (P : ProbDist E ℝ) :
    ∃ l, P.expect l = rate x P ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ Q : ProbDist E ℝ, AbsCont Q P → rate x Q ≤ Q.expect l + C * chi Q.prob P.prob := by
  classical
  obtain ⟨A,_,ν,e,h⟩ := realize P
  have : Nonempty A := ν.nonempty
  let y := fun i => x i ∘ e
  obtain ⟨l,C,u,m,b⟩ := rate_tangent ν y
  let L := l ∘ invFun e
  have eq : L ∘ e = l := funext fun i => by simp [L,leftInverse_invFun e.injective i]
  refine ⟨L,?_,C,u,fun Q c => ?_⟩
  · rw [← expect_mass ν e h,eq,rate_mass x ν e h]
    exact m
  obtain ⟨B,_,ρ,v,k⟩ := realize Q
  let z := invFun e ∘ v
  have g : e ∘ z = (v : B → E) := by
    funext i
    have w : 0 < P (v i) := by
      have s := (mass_embedding ρ v k i).symm ▸ ρ.pos i
      exact c.pos_of_pos s
    exact invFun_eq ((ν.mass_pos_iff e _).mp (by rwa [h]))
  let q := ρ.p.map z
  have a : ρ.mass z = q.prob := by
    funext i
    simp [q,Law.mass,ProbDist.map_apply]
  have r (i : A) : q i = Q (e i) := by
    rw [← k,← a,← g]
    exact mass_congr (fun j => e.injective.eq_iff.symm)
  have le : chi q.prob ν.p.prob ≤ chi Q.prob P.prob := by
    refine le_of_eq (Fintype.sum_of_injective e e.injective _ _ ?_ ?_)
    · intro i out
      have t : P i = 0 := le_antisymm (le_of_not_gt fun o =>
        out ((ν.mass_pos_iff e _).mp (by rwa [h]))) (P.nonneg i)
      simp only [t,div_zero]
    intro i
    rw [mass_embedding ν e h,r]
  have price : rate y q = rate x Q := by
    rw [rate_mass y ρ z a,rate_mass x ρ v k]
    simp only [y,comp_assoc,g]
  have avg : q.expect l = Q.expect L := by
    rw [← expect_mass ρ z a,← expect_mass ρ v k]
    rfl
  rw [← price,← avg]
  exact (b q).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left le u))

theorem support_tangent {X : Type} (x : Bool → E → X) (P : ProbDist E ℝ) :
    ∃ l, Tangent (rate x) P l := by
  obtain ⟨l,h,C,a,b⟩ := support_upper x P
  refine ⟨l,h,C,a,fun Q u => b Q fun i v e => v ?_⟩
  exact (Q.nonneg i).antisymm' (by linarith only [u i,e])

end Rati.Condensation.TwoReader.Histogram.Fitting
