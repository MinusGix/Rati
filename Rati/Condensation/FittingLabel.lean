/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DisclosureFile
import Rati.Condensation.DesignCriterion

/-!
# Fitting a deterministic label when one report is public

Each active private bill supplies a contact score. If these
scores disagree, fitting the price has a square-root bias even
though a fixed word of labels already attains the optimum.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Function

variable {E X D : Type} [Fintype E] [Fintype D] [DecidableEq D]
    {μ : Law E} {x : Bool → E → X} {s : E → D} {n : ℕ} [NeZero n]

open Experiment Fitting Relative
variable [Nonempty D]

theorem label_lower (μ : Law E) (x : Bool → E → X) (s : E → D) (i : Bool) :
    μ.given s (x i) ≤ minimumPrice μ x (Channel.ofDet s) 0 := by
  have o : μ.push_id.observe s = Channel.ofDet s := observe_label μ.push_id s
  rw [← o]
  have b := disclosure_le μ.push_id s
    (budgets_uniform.mpr (least_price μ x (μ.push_id.observe s) le_rfl).1) (some i)
  rw [disclosure,(μ.given_zero_iff s id).mpr (fun _ _ e => congrArg s e),sub_zero] at b
  exact b

theorem label_contact (μ : Law E) (x : Bool → E → X) (s : E → D) {i : Bool}
    (a : μ.given s (x i) = minimumPrice μ x (Channel.ofDet s) 0) :
    Contact (designPrice x (Channel.ofDet s) 0) μ.p (μ.charge s (x i)) := by
  refine ⟨by rw [μ.expect_charge,design_positive,a],1,zero_le_one,fun Q _ => ?_⟩
  let y := fun z => (s z,x i z)
  have k : μ.charge s (x i) = fun z => surprise μ y z - surprise μ (x i) z := by
    funext z
    rw [surprise,surprise,neg_sub_neg]
    rfl
  have u := (entropy_chi_error μ Q y).2
  have l := (entropy_chi_error μ Q (x i)).1
  obtain ⟨A,_,ρ,p,e⟩ := realize Q
  rw [Weighted.entropy_eq (congrFun e)] at u l
  rw [design_mass _ _ _ ρ p e,k,expect_sub,one_mul]
  let z := fun i => x i ∘ p
  change _ ≤ minimumPrice ρ z (Channel.ofDet (s ∘ p)) 0 + _
  have b := label_lower ρ z (s ∘ p) i
  unfold given at b
  linarith! only [l,u,b]

theorem label_gap (μ : Law E) (a : ∃ i, FactorsThrough (x i) s)
    (m : μ.given s (x false) = μ.given s (x true))
    (z : E) (l : μ.charge s (x false) z ≠ μ.charge s (x true) z) :
    RootGap (designPrice x (Channel.ofDet s) 0) μ.p := by
  refine conflict (design_nonneg _ _ le_rfl) (label_contact μ x s (i := false) ?_)
    (label_contact μ x s (i := true) ?_) z (μ.pos z) l <;> rw [label_minimum μ a,m,max_self]

theorem label_upper (μ : Law E) (a : ∃ i, FactorsThrough (x i) s) (Q : ProbDist E ℝ) :
    designPrice x (Channel.ofDet s) 0 Q ≤
      max (Q.expect (μ.charge s (x false))) (Q.expect (μ.charge s (x true))) := by
  obtain ⟨A,_,ρ,p,e⟩ := realize Q
  rw [design_mass _ _ _ ρ p e,← expect_mass _ _ e,← expect_mass _ _ e]
  let z := fun i => x i ∘ p
  have b : ∃ i, FactorsThrough (z i) (s ∘ p) := by
    obtain ⟨i,h⟩ := a
    exact ⟨i,fun _ _ l => h l⟩
  change minimumPrice ρ z (Channel.ofDet (s ∘ p)) 0 ≤ _
  rw [label_minimum ρ b]
  exact max_le_max (μ.given_le_charge ρ p _ _) (μ.given_le_charge ρ p _ _)

end Rati.Condensation.TwoReader.Histogram
