/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DecisionTransfer
import Rati.Learning.PosteriorTest

/-!
# Exactly which single decision problems certify a finite experiment?

A task certifies the reference if any randomized summary retaining
its value can reproduce the reference. Distinct realized posteriors
must never share an optimal action. The converse already holds for
deterministic summaries, and gives a sharp minimum menu size.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math

variable {Θ Y Z A : Type} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
    {B : Channel Θ Y ℝ} {K : Channel Θ Z ℝ} {π : ProbDist Θ ℝ} {u : Θ → A → ℝ}

def Certifies (B : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) : Prop :=
  ∀ {Z : Type} [Fintype Z] (K : Channel Θ Z ℝ), B.BlackwellDominates K →
    B.bayesValue π u ≤ K.bayesValue π u → K.BlackwellDominates B

theorem optimal_iff (f : Y → A) :
    B.bayesValue π u ≤ B.payoff (weighted π u) f ↔
      ∀ y, 0 < B.marginal π y → regret (B.reversal π y) u (f y) = 0 := by
  rw [← sub_nonpos,deterministic_loss,ProbDist.expect]
  constructor
  · intro h y p
    have w (z) (_ : z ∈ Finset.univ) := mul_nonneg ((B.marginal π).nonneg z)
      (regret_nonneg (B.reversal π z) u (f z))
    have b := (Finset.single_le_sum w (Finset.mem_univ y)).trans h
    exact le_antisymm (le_of_mul_le_mul_left (b.trans_eq (mul_zero _).symm) p)
      (regret_nonneg _ _ _)
  intro h
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro y _
  rcases (B.marginal π).nonneg y |>.eq_or_lt with e|e
  · rw [← e,zero_mul]
  rw [h y e,mul_zero]

theorem optimal_rule (B : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) :
    ∃ f : Y → A, B.bayesValue π u = B.payoff (weighted π u) f := by
  classical
  exact finMax_exists (B.payoff (weighted π u))

omit [Fintype A] [Nonempty A] in
theorem det_payoff [DecidableEq Z] (f : Y → Z) (r : Z → A) :
    ((ofDet f).comp B).payoff (weighted π u) r = B.payoff (weighted π u) (r ∘ f) := by
  simp only [payoff,score,ProbDist.expect,comp_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [ite_mul,mul_ite]

theorem posterior_of_recovery [DecidableEq Z] (f : Y → Z)
    (h : ((ofDet f).comp B).BlackwellDominates B)
    {y z : Y} (p : 0 < B.marginal π y) (q : 0 < B.marginal π z) (a : f y = f z) :
    B.reversal π y = B.reversal π z := by
  classical
  let v := forecast B π
  have w : B.bayesValue π v ≤ ((ofDet f).comp B).bayesValue π v :=
    h.optimum_le (weighted π v)
  obtain ⟨r,e⟩ := optimal_rule ((ofDet f).comp B) π v
  have l := w.trans_eq e
  rw [det_payoff] at l
  have b := (optimal_iff _).mp l
  have t := (forecast_best B π p (r (f y))).mp (b y p)
  have s := (forecast_best B π q (r (f z))).mp (b z q)
  rw [t,s,a]

theorem Certifies.separates (h : Certifies B π u) : Separates B π u := by
  classical
  intro y z p q a l r
  choose f e using fun i => best (B.reversal π i) u
  let g := fun i => if i = y ∨ i = z then a else f i
  have t : B.bayesValue π u ≤ B.payoff (weighted π u) g := by
    apply (optimal_iff g).mpr
    intro i _
    unfold g
    split
    next w => rcases w with rfl|rfl <;> assumption
    exact e i
  have k : B.bayesValue π u ≤ ((ofDet g).comp B).bayesValue π u := by
    apply le_trans _ (payoff_le_optimum _ _ _root_.id)
    rw [det_payoff,Function.id_comp]
    exact t
  exact posterior_of_recovery g (h _ ⟨_,rfl⟩ k) p q (by simp [g])

theorem Certifies.card (h : Certifies B π u) :
    Fintype.card (Answers B π) ≤ Fintype.card A := h.separates.card

variable [Nonempty Θ] [Nonempty Y]

theorem Separates.certifies (h : Separates B π u) (p : ∀ θ, 0 < π θ) :
    Certifies B π u := by
  obtain ⟨d,hd,m⟩ := margin_exists B π u
  intro Z _ K k b
  have l := h.recovery hd m (min_prior_pos p) (finMin_le π.prob) k
  have q : d * finMin π.prob * K.deficiency B ≤ 0 := l.trans (sub_nonpos.mpr b)
  apply deficiency_zero.mp
  exact le_antisymm (le_of_mul_le_mul_left (q.trans_eq (mul_zero _).symm)
    (mul_pos hd (min_prior_pos p))) deficiency_nonneg

theorem certifies_iff (p : ∀ θ, 0 < π θ) : Certifies B π u ↔ Separates B π u :=
  ⟨Certifies.separates,fun h => h.certifies p⟩

theorem forecast_certifies (B : Channel Θ Y ℝ) (p : ∀ θ, 0 < π θ) :
    Certifies B π (forecast B π) := (forecast_separates B π).certifies p

/-- There is a single bounded test of this minimum size. The
minimum counts distinct posteriors, ignoring impossible signals. -/
theorem minimum_actions (B : Channel Θ Y ℝ) (p : ∀ θ, 0 < π θ) :
    IsLeast {n : ℕ | ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (v : Θ → A → ℝ),
      Fintype.card A = n ∧ UnitPayoff v ∧ Certifies B π v} (Fintype.card (Answers B π)) := by
  refine ⟨⟨Answers B π,_,_,forecast B π,rfl,forecast_unit B π,forecast_certifies B p⟩,?_⟩
  rintro _ ⟨A,i,j,v,rfl,_,h⟩
  exact h.card

end Rati.Learning.Channel.DecisionTest
