/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SimulatedSignal
import Rati.Condensation.PosteriorSimplex
import Rati.Condensation.ConditionalSlice

/-!
# Resampling a draw conditional on a visible value

One independent finite seed works for a whole family of observations.
A redraw visits every point of the fibre and preserves the original law.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E T Q X U V : Type} [Fintype E] [Fintype U] [Fintype V]
    {μ : Law E} {κ : Law U} {τ : Law V} {t : E → T} {q : E → Q}
    {f : E → U → E} {g : E → V → E}

def Resample (μ : Law E) (t : E → T) (κ : Law U) (f : E → U → E) :=
  ∀ y : E, ∀ {A : Type} (a : E → A), κ.mass (a ∘ f y) = μ.posterior a t (t y)

theorem resample {J : Type} [Finite J] (μ : Law E) (t : J → E → T) :
    ∃ (U : Type) (_ : Fintype U) (κ : Law U) (f : J → E → U → E),
      ∀ j, Resample μ (t j) κ (f j) := by
  classical
  have one (z : J × E) : ∃ p : ProbDist E ℝ, ∀ e, p e = μ.posterior id (t z.1) (t z.1 z.2) e := by
    obtain ⟨A,i,ν,h,_,r⟩ := μ.slice_at (t z.1) z.2
    refine ⟨ν.p.map h,fun e => ?_⟩
    rw [r,ProbDist.map_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases u : h a = e <;> simp [u]
  choose p l using one
  obtain ⟨U,i,κ,d,b⟩ := Push.rule_law (⟨p⟩ : Channel (J × E) E ℝ)
  refine ⟨U,i,κ,fun j y u => d ((j,y),u),fun j y => ?_⟩
  obtain ⟨A,k,ν,h,_,r⟩ := μ.slice_at (t j) y
  have eq : κ.SameLaw (fun u => d ((j,y),u)) ν h := by
    intro e
    exact (b (j,y) e).trans ((l (j,y) e).trans (congrFun (r id) e))
  intro B a
  rw [r]
  exact funext (eq.map a)

namespace Resample

theorem same (h : Resample μ t κ f) (y : E) (u : U) : t (f y u) = t y := by
  have a := κ.mass_pos (id ∘ f y) u
  rw [h y id] at a
  obtain ⟨v,b,c⟩ := μ.posterior_hit id t y _ a
  exact (congrArg t c.symm).trans b

theorem hit (h : Resample μ t κ f) {y e : E} (l : t e = t y) : ∃ u, f y u = e := by
  apply (κ.mass_pos_iff (id ∘ f y) e).mp
  rw [h y,posterior]
  exact div_pos ((μ.mass_pos_iff _ _).mpr ⟨e,Prod.ext rfl l⟩) (μ.mass_pos _ _)

theorem stationary (h : Resample μ t κ f) (a : E → ℝ) :
    μ.p.expect (fun y => κ.p.expect (a ∘ f y)) = μ.p.expect a := by
  refine Eq.trans ?_ (μ.posterior_score id t a)
  refine μ.p.expect_congr fun y => ?_
  rw [← h y id]
  exact (κ.group_on _ _ (fun _ => Finset.mem_univ _) a).symm

theorem at_point (h : Resample μ t κ f) (y : E) (u : U) :
    κ.mass (f y) (f y u) = μ.p (f y u) / μ.mass t (t (f y u)) := by
  have a : κ.mass (f y) = μ.posterior id t (t y) := h y id
  rw [a,posterior,← h.same y u]
  exact congrArg (· / μ.mass t (t (f y u))) ((pair_mass_of_factors
    (show Function.FactorsThrough t id from fun _ _ e => congrArg t e) (f y u) μ).trans
      (μ.push_id (f y u)))

theorem charge (h : Resample μ t κ f) (b : Function.FactorsThrough t q) (a : E → X)
    (y : E) (u : U) :
    κ.charge (a ∘ f y) (q ∘ f y) u = μ.charge a q (f y u) := by
  let p := fun e => (a e,q e)
  have l : Function.FactorsThrough t p := fun _ _ e => b (congrArg Prod.snd e)
  have r {B : Type} (x : E → B) (c : Function.FactorsThrough t x) :
      κ.mass (x ∘ f y) (x (f y u)) = μ.mass x (x (f y u)) / μ.mass t (t (f y u)) := by
    rw [h y,posterior,← h.same y u,pair_mass_of_factors c]
  change log (κ.mass (q ∘ f y) (q (f y u))) - log (κ.mass (p ∘ f y) (p (f y u))) = _
  rw [r q b,r p l,log_div (μ.mass_pos _ _).ne' (μ.mass_pos _ _).ne',
    log_div (μ.mass_pos _ _).ne' (μ.mass_pos _ _).ne',sub_sub_sub_cancel_right]
  rfl

end Resample

end Rati.Condensation.Law
