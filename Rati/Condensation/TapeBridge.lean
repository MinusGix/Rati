/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeBudget
import Rati.Condensation.ResampleCharge

/-!
# From a connected experiment to two independent tapes

Draw a point y to choose the public label. On a private tape
redraw the point within that label and keep its fine forecast.
Redraw once more within its state. This gives the public label
the correct posterior, even if some state probabilities vanish.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E T Q X Z U V J : Type} [Fintype E] [Fintype U] [Fintype V]
    {μ : Law E} {κ : Law U} {τ : Law V} {t : E → T} {q : E → Q} {x : E → Z}
    {f : E → U → E} {g : E → V → E}

def Joined (x : E → Z) (t : E → T) :=
  ∀ a : E → ℝ, Function.FactorsThrough a x → Function.FactorsThrough a t → ∀ y y', a y = a y'

def redraw (f : E → U → E) (g : E → V → E) (y : E) (w : U × V) := g (f y w.1) w.2

structure Bridge (μ : Law E) (x : E → Z) (t : E → T) (q : E → Q)
    (κ : Law U) (z : E → U → E) (b : E → U → Q) : Prop where
  source : ∀ a : E → ℝ, μ.p.expect (fun y => κ.p.expect (a ∘ z y)) = μ.p.expect a
  connected : Connected z
  posterior : ∀ y, κ.mass (x ∘ z y) = μ.posterior x t (t y)
  publicRate : μ.p.expect (fun y => κ.p.expect (score κ μ (z y) (b y))) = μ.H x - μ.given x q
  privateRate : ∀ {X : Type} (a : Z → X),
    μ.p.expect (fun y => κ.given (a ∘ x ∘ z y) (b y)) = μ.given (a ∘ x) q

theorem joined_redraw (k : Joined x t) (h : μ.Resample t κ f) (l : μ.Resample x τ g) :
    Connected (redraw f g) := by
  intro a b
  have r {y e} (m : t e = t y) {p} (d : x p = x e) : ∃ w, redraw f g y w = p := by
    obtain ⟨u,o⟩ := h.hit m
    obtain ⟨v,s⟩ := l.hit d
    exact ⟨(u,v),by simp only [redraw,o,s]⟩
  apply k a
  · intro y e c
    obtain ⟨w,o⟩ := r (y := y) rfl rfl
    obtain ⟨v,p⟩ := r (y := y) rfl c.symm
    exact (congrArg a o.symm).trans ((b y w v).trans (congrArg a p))
  intro y e c
  obtain ⟨w,o⟩ := r (y := y) rfl rfl
  obtain ⟨v,p⟩ := r (y := y) c.symm rfl
  exact (congrArg a o.symm).trans ((b y w v).trans (congrArg a p))

theorem bridge (k : Joined x t) (d : Function.FactorsThrough t q)
    (h : μ.Resample t κ f) (l : μ.Resample x τ g) :
    Bridge μ x t q (κ.prod τ) (redraw f g) (fun y => q ∘ f y ∘ Prod.fst) := by
  have e (y) : x ∘ redraw f g y = (x ∘ f y) ∘ Prod.fst := funext fun _ => l.same _ _
  refine ⟨fun a => ?_,joined_redraw k h l,fun y => ?_,?_,?_⟩
  · simp only [prod_expect,Function.comp_apply,redraw]
    exact (h.stationary (fun z => τ.p.expect (a ∘ g z))).trans (l.stationary a)
  · rw [e]
    exact (funext ((κ.prod_fst τ).mass (x ∘ f y))).trans (h y x)
  · let A := fun z => -log (μ.mass x (x z)) - μ.charge x q z
    have w (y) : score (κ.prod τ) μ (redraw f g y) (q ∘ f y ∘ Prod.fst) =
        (A ∘ f y) ∘ Prod.fst := by
      funext i
      exact (l.information (f y) (q ∘ f y) κ i).trans
        (congrArg (_ - ·) (h.charge d x y i.1))
    refine (μ.p.expect_congr fun y => (congrArg _ (w y)).trans
      ((κ.prod_fst τ).expect (A ∘ f y))).trans ((h.stationary A).trans ?_)
    unfold A
    rw [ProbDist.expect_sub,μ.expect_charge]
    rfl
  intro X a
  rw [← μ.expect_charge,← h.stationary (μ.charge (a ∘ x) q)]
  refine μ.p.expect_congr fun y => ?_
  rw [e]
  refine ((κ.prod_fst τ).given (a ∘ x ∘ f y) (q ∘ f y)).trans ?_
  rw [← κ.expect_charge]
  exact κ.p.expect_congr fun u => h.charge d (a ∘ x) y u

theorem bridges [Finite J] (μ : Law E) (x : J → E → Z) (t : J → E → T) (q : J → E → Q)
    (k : ∀ j, Joined (x j) (t j)) (d : ∀ j, Function.FactorsThrough (t j) (q j)) :
    ∃ (U : Type) (_ : Fintype U) (κ : Law U) (z : J → E → U → E) (b : J → E → U → Q),
      ∀ j, Bridge μ (x j) (t j) (q j) κ (z j) (b j) := by
  obtain ⟨U,i,κ,f,h⟩ := μ.resample t
  obtain ⟨V,a,τ,g,l⟩ := μ.resample x
  exact ⟨_,_,κ.prod τ,fun j => redraw (f j) (g j),fun j y => q j ∘ f j y ∘ Prod.fst,
    fun j => bridge (k j) (d j) (h j) (l j)⟩

end Rati.Condensation.Law.Marginal.Tape
