/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductEstimates
import Rati.Condensation.ProfileExpansion
import Rati.Condensation.PatternSplit

/-!
# One common mixture of physical distributions per input word

Contract to the profiles before voting. The same vote determines
all product estimates.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus Filter
variable {I E D K : Type} [Fintype D] [Fintype E] [Fintype K] [DecidableEq K] [Fintype I]
    {κ : Law D} {σ : Law E} {P : Spectrum κ K}
    {N t m : ℕ} {A : ℝ} {S : Set ℝ}

abbrev Sizes (P : Spectrum κ K) := VoteScale (fun k => P.gain k = 1)

omit [DecidableEq K] in
theorem Spectrum.sizes (P : Spectrum κ K) :
    ∃ A, Sizes P A ∧ ∀ k d, ‖P.q k d‖ ≤ A := by
  have h : ∀ᶠ A : ℝ in atTop, ∀ k d, ‖P.q k d‖ ≤ A :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  suffices ∀ᶠ A : ℝ in atTop, Sizes P A ∧ ∀ k d, ‖P.q k d‖ ≤ A from this.exists
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Fintype.card K : ℝ),
    eventually_ge_atTop (Fintype.card P.Physical : ℝ),h] with A a b c d
  exact ⟨⟨a,b,c⟩,d⟩

omit [DecidableEq K] [Fintype K] in
theorem Spectrum.principal (P : Spectrum κ K) (d : Fin m → D) :
    P.payoff d (P.node ident) = ↑(target κ d) := by
  simp only [payoff,value,act_apply,ident_apply,target,Complex.ofReal_prod]

omit [DecidableEq K] in
theorem Spectrum.mixed (P : Spectrum κ K) (d : Fin m → D) (w : P.Physical → ℂ) :
    (∑ j, w j * P.payoff d j.val).re = ∑ j, (w j).re * target (P.law j) d := by
  have e (i : P.Physical) : P.payoff d i.val = ↑(target (P.law i) d) := by
    simp only [payoff,P.inside,target,Complex.ofReal_prod]
  simp only [e,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero]

theorem Spectrum.vote_table (s : Sizes P A) (h : ∀ k d, ‖P.q k d‖ ≤ A) (p : 0 < t)
    (l : m ≤ t) (d : Fin m → D) :
    ∃ F : (Slot t → K) → ℂ,
      (∀ y k, Tolerates (3 * t) y k → F y = P.payoff d k) ∧
      ∀ u : Slot t → K → ℂ, (∀ v, VoteRow (fun k => P.gain k = 1) (Consensus.accuracy A) (u v)) →
        ‖response u F - ∑ j, mixture P.center (noise A) u j * P.payoff d j.val‖ ≤
          (1 / 4 : ℝ)^t := by
  classical
  let F (y : Slot t → K) := if g : ∃ k, Tolerates (3*t) y k then P.payoff d g.choose
    else smooth P.center (noise A) (P.payoff d) y
  refine ⟨F,fun y k a => ?_,fun u b => s.patched b P.center p (H := P.payoff d)
    (fun k => pow_bound s.one l (fun j => P.q k (d j)) (fun _ => h _ _)) ?_⟩
  · have g : ∃ k, Tolerates (3*t) y k := ⟨k,a⟩
    rw [show F y = P.payoff d g.choose from dite_eq_left g]
    exact congrArg _ ((wide_wins p g.choose_spec).unique (wide_wins p a))
  intro x
  by_cases g : ∃ k, Tolerates (3*t) x k
  · exact Or.inr ⟨_,g.choose_spec,dite_eq_left g⟩
  exact Or.inl (dite_eq_right g)

namespace LocalBlock
variable (B : LocalBlock σ P S N (Consensus.accuracy A) I)

def votes (x : Fin B.size → E) := grouped P B.mark (B.u x)

theorem row (x : Fin B.size → E) :
    VoteRow (fun k => P.gain k = 1) (Consensus.accuracy A) (B.votes x) :=
  ⟨push_total (B.total x) (fun _ => hit_total _),fun i h => B.real x ⟨i,h⟩,B.near x⟩

theorem vote_error (s : Sizes P A) (h : ∀ k d, ‖P.q k d‖ ≤ A)
    (p : 0 < t) (l : m ≤ t) (d : Fin m → D) :
    ∃ F : (Slot t → K) → ℂ, (∀ y k, Tolerates (3 * t) y k → F y = P.payoff d k) ∧
      ∀ w : Slot t → Fin B.size → E,
        |(response (B.u ∘ w) (fun x => F (P.node ∘ B.mark ∘ x))).re -
          ∑ j, (mixture P.center (noise A) (B.votes ∘ w) j).re * target (P.law j) d| ≤
            (1 / 4 : ℝ)^t := by
  obtain ⟨F,v,u⟩ := P.vote_table s h p l d
  refine ⟨F,v,fun w => ?_⟩
  have y := (Complex.abs_re_le_norm _).trans (u (B.votes ∘ w) fun i => B.row _)
  rw [Complex.sub_re,P.mixed d] at y
  rw [response_group]
  exact y

end LocalBlock

end Rati.Condensation.Law.Marginal.Arithmetic
