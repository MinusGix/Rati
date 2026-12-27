/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CommonBounds

/-!
# A zero-price forecast is the common part up to decision equivalence

The graph component is sufficient. The label may carry extra pure
randomness. Its entropy can therefore exceed its information.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G} {p : G → E} {t : G → D}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

theorem label_entropy (g : ρ.Push μ p) (t : G → D) :
    entropy ((g.observe t).marginal μ.p) = ρ.H t := by
  simpa only [entropy,g.marginal,negMulLog,H,mul_neg,neg_mul] using
    ρ.group_on t Finset.univ (fun _ => Finset.mem_univ _) (fun a => -log (ρ.mass t a))

theorem fact_decisions {A : Type} [Fintype A] (j : E → A) (g : ρ.Push μ p) :
    (μ.push_id.observe j).decisions = (g.observe t).decisions ↔
      ρ.given (j ∘ p) t = 0 ∧ μ.given id j ≤ ρ.given p t := by
  constructor
  · intro e
    exact ⟨(Push.entropy_eq e.symm j).trans
      ((μ.given_zero_iff _ _).mpr fun _ _ h => h),(Push.state_entropy_eq e).le⟩
  rintro ⟨k,l⟩
  have read := (ρ.given_zero_iff _ _).mp k
  have h : (g.observe t).BlackwellDominates (μ.push_id.observe j) := by
    have := μ.nonempty.map j
    obtain ⟨u,f⟩ := (factorsThrough_iff (j ∘ p)).mp read
    refine ⟨_,(g.observe_map t u).trans ?_⟩
    rw [← f]
    exact SameLaw.observe (fun b => g.mass (fun w => (w,j w)) b) _ _
  have a : ρ.given p t ≤ μ.given id j := Push.entropy_le h id
  exact Channel.decisions_eq.mpr ⟨(Push.recover_iff h).mpr (a.antisymm l),h⟩

theorem direct_common (a : HasPerfect x μ) :
    directPrice μ x (μ.push_id.observe (part x Finset.univ)) = 0 := by
  rw [direct_observe,price]
  simp only [comp_id,perfect_common a]
  exact sub_eq_zero.mpr ((μ.given_zero_iff _ _).mpr
    (fun _ _ e => congrArg (part x Finset.univ) e)).symm

theorem direct_zero_iff :
    directPrice μ x K = 0 ↔ HasPerfect x μ ∧
      (μ.push_id.observe (part x Finset.univ)).decisions = K.decisions := by
  refine ⟨fun a => ?_,fun ⟨p,e⟩ => (direct_congr μ x e.symm).trans (direct_common p)⟩
  have u := (direct_floor μ x K).trans_eq a
  have e := u.antisymm (singleRate_nonneg _ _)
  have w := (singleRate_zero_iff μ x).mp e
  refine ⟨w,?_⟩
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  rw [direct_observe] at a
  let j := part x Finset.univ
  have o := a.trans e.symm
  have r : FactorsThrough (j ∘ p) t :=
    optimal_reads g o (fun i _ _ l => visible x _ (Finset.mem_univ i) l)
  refine (fact_decisions j g).mpr ⟨(ρ.given_zero_iff _ _).mpr r,?_⟩
  rw [μ.given_of_factor (show FactorsThrough j id from fun _ _ l => congrArg j l)]
  have h : ρ.H p = μ.H id := g.H id
  have d : info μ x = μ.H j := perfect_information w
  linarith only [d,e,h,information_pin g o,ρ.given_swap p t]

/-- An informative deterministic representative supplies the labels
of an equivalent experiment at exponentially small total cost. -/
theorem fact_rate {A : Type} [Fintype A] {j : E → A} (x : Bool → E → X)
    (i : 0 < μ.H j) (e : (μ.push_id.observe j).decisions = K.decisions) :
    ∃ δ c C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      ∀ {n r : ℕ}, 2 ≤ r → (r:ℝ) ≤ δ * n →
        ExactCode μ x K n r (objective μ x j + C * exp (-(c * r)) / n) := by
  have a : μ.H j ≤ mutualInfo μ.p (μ.push_id.observe j) := by
    rw [Push.mutualInfo_observe,(μ.given_zero_iff j id).mpr
      (fun _ _ l => congrArg j l),sub_zero]
  obtain ⟨δ,c,C,l,u,g,b,p⟩ := equivalent_rate μ D i
  refine ⟨δ,c,C,l,u,g,b,fun {n r} v w => exact_on_id.mp (p v w e a (exact_on_id.mpr ?_))⟩
  simpa only [comp_id] using exact_product x μ.push_id j n r

end Rati.Condensation.TwoReader.Experiment
