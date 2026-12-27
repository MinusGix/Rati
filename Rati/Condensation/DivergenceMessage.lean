/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DivergenceCap
import Rati.Condensation.MomentPosterior
import Rati.Condensation.ConditionalCharge

/-!
# Conditioning and the entropy price of concentrated posteriors

A reference law may vary with the message. A small likelihood window
forces hidden entropy, relative entropy to the reference, or both.
-/

noncomputable section
namespace Rati.Condensation.Law.Relative
open Real Set Rati.Learning

variable {E F S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F} {z : F → E}
    {k : ℝ}

theorem expected_on (ν : Law F) (z : F → E) (s : F → S) (P : S → E → ℝ)
    (m : ∀ v, ∑ x, P (s v) x = 1) :
    ν.p.expect (fun v => divergence (ν.posterior z s (s v)) (P (s v))) =
      ν.p.expect (fun v => -log (P (s v) (z v))) - ν.given z s := by
  obtain ⟨K,i,w,B,j,ξ,e,h,l,d⟩ := ν.decompose s
  have r (f : F → ℝ) : ν.p.expect f = (w.compound ξ).p.expect (f ∘ e) := (h.expect f).symm
  rw [r,r (fun v => -log (P (s v) (z v))),compound_expect,
    compound_expect,d,← ProbDist.expect_sub]
  refine w.p.expect_congr fun a => ?_
  let f := fun b => z (e ⟨a,b⟩)
  have t (b : B a) := w.posterior_compound ξ ν z s h l ⟨a,b⟩
  have u : ∀ b : B a, divergence (ν.posterior z s (s (e ⟨a,b⟩)))
      (P (s (e ⟨a,b⟩))) =
      (ξ a).p.expect (fun b => -log (P (s (e ⟨a,b⟩)) (f b))) - (ξ a).H f := by
    intro b
    rw [t,divergence_mass _ _ _ (m (e ⟨a,b⟩))]
    exact congrArg (· - _) ((ξ a).p.expect_congr fun b' => by rw [(l ⟨a,b⟩ ⟨a,b'⟩).mpr rfl])
  simp only [Function.comp_apply,u,ProbDist.expect_const]
  rfl

theorem expected (ν : Law F) (z : F → E) (s : F → S) (P : S → Law E) :
    ν.p.expect (fun v => divergence (ν.posterior z s (s v)) (P (s v)).p.prob) =
      ν.p.expect (fun v => -log ((P (s v)).p (z v))) - ν.given z s :=
  expected_on ν z s (fun a => (P a).p.prob) (fun _ => (P _).p.sum_eq_one)

theorem concentration_cost (h : ν.Push μ z) (s : F → S) (P : S → Law E)
    (u : 0 < k) (y : ∀ v, k * windowMass (P (s v)) μ (ν.mass s (s v)) ≤ 1) :
    log k ≤ ν.given s z + 2 * ν.p.expect (fun v =>
      divergence (ν.posterior z s (s v)) (P (s v)).p.prob) + 2 := by
  have g := ν.p.expect_mono fun v => capped (Local.posterior_cap h s v)
    (Local.atMessage ν z s v).nonneg (Local.atMessage ν z s v).sum_eq_one (ν.mass_pos s v) u (y v)
  change ν.p.expect (fun v => log k + log (ν.mass s (s v)) +
    divergence (ν.posterior z s (s v)) μ.p.prob) ≤ _ at g
  rw [ProbDist.expect_add,ProbDist.expect_add,ProbDist.expect_const,
    expected ν z s (fun _ => μ),ProbDist.expect_add,ProbDist.expect_const,
    ProbDist.expect_const_mul] at g
  have a : ν.H z = ν.p.expect (fun v => -log (μ.p (z v))) :=
    ν.p.expect_congr fun v => by rw [h (z v)]
  have b : ν.H s = -ν.p.expect (fun v => log (ν.mass s (s v))) := by
    simp only [H,ProbDist.expect,mul_neg,Finset.sum_neg_distrib]
  linarith only [a,b,g,ν.given_swap s z]

end Rati.Condensation.Law.Relative
