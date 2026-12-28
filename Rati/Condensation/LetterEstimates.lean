/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LetterSampler
import Rati.Condensation.LetterTests

/-!
# From simultaneous estimates to a deterministic table with a uniform index
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open BitMoments (Small)
open Consensus (Radix Weights target)
variable {E D J Z : Type} [Fintype E] [Fintype D] [Fintype J] [Fintype Z] {n k m r s b t N : ℕ}
    {σ : Law E} {κ : Law D} {ρ : J → Law D} {α : Law Z} {w : (Fin m → E) → J → ℝ}

structure Estimates (σ : Law E) (κ : Law D) (ρ : J → Law D) (N t r s b : ℕ)
    (w : (Fin m → E) → J → ℝ) : Prop where
  law : ∀ x, Weights (w x)
  product : ∀ j ≤ s, ∀ d : Fin j → D, ∃ v : (Fin m → E) → ℝ,
    (∀ x, Radix N b (v x)) ∧
    (∀ x, |v x - ∑ i, w x i * target (ρ i) d| ≤ tolerance N t) ∧
    OrthogonalBelow σ (r+1) (fun x => v x - target κ d)

namespace Estimates
variable [DecidableEq D] (u : Estimates σ κ ρ N t r s b w)
include u

theorem single (F : Frame D n k) (a : Small k s) :
    ∃ v : (Fin m → E) → ℝ, (∀ x, Radix N b (v x)) ∧
      (a = empty k s → ∀ x, v x = 1) ∧
      (¬F.Legal a.val → ∀ x, v x = 0) ∧
      (∀ x, |v x - moment F ρ (w x) a| ≤ tolerance N t) ∧
      OrthogonalBelow σ (r+1) (fun x => v x - (κ.iid n).p.expect (F.test a.val)) := by
  have z : 0 ≤ tolerance N t := by unfold tolerance; positivity
  by_cases l : a = empty k s
  · subst a
    have e : F.Legal (empty k s).val := ⟨fun _ => F.base,by simp [empty]⟩
    refine ⟨fun _ => 1,fun _ => .one,by simp,fun m => (m e).elim,fun x => ?_,?_⟩
    · simpa only [moment,empty,funext F.empty,ProbDist.expect_const,mul_one,(u.law x).total,
        sub_self,abs_zero] using z
    simp only [empty,funext F.empty,ProbDist.expect_const,sub_self]
    exact OrthogonalBelow.zero
  by_cases g : F.Legal a.val
  · obtain ⟨d,p⟩ := g.product
    obtain ⟨v,h,y,i⟩ := u.product _ ((F.card_sites _).trans (BitMoments.size a)) d
    refine ⟨v,h,fun b => (l b).elim,fun m => (m g).elim,fun x => ?_,?_⟩
    · simp only [moment,p]
      exact y _
    rw [p]
    exact i
  refine ⟨fun _ => 0,fun _ => .zero,fun b => (l b).elim,by simp,fun x => ?_,?_⟩
  · simpa only [moment,funext (F.impossible g),ProbDist.expect_const,mul_zero,sum_const_zero,
      sub_zero,abs_zero] using z
  simp only [funext (F.impossible g),ProbDist.expect_const,sub_zero]
  exact OrthogonalBelow.zero

omit [DecidableEq D] in
theorem plan (F : Frame D n k) (a : Budget ρ n k s N t)
    (q : 6 * t ≤ b) (p : α.IsUniform) (c : Fintype.card Z = N ^ b)
    {j : ℕ} (l : s = j * Fintype.card D) :
    ∃ f : (Fin m → E) → Z → Fin n → D, Plan σ κ α r j f := by
  classical
  subst s
  choose v g y i d e using u.single F
  have near (x) : Nearby F ρ (w x) N t b (fun a => v a x) :=
    ⟨fun a => g a x,y _ rfl x,fun a m => i a m x,fun a => d a x⟩
  choose f z using fun x => a.sample (u.law x) q p c (near x)
  refine ⟨f,F.complete fun a => ?_⟩
  simp_rw [z]
  exact e _

end Estimates

end Rati.Condensation.Law.Marginal.Table
