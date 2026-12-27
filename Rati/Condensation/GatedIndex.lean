/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RefreshLaw

/-!
# An isolated index available on a specified branch

The branch may depend on the entire pattern of active sites.
Only the active symbols are redrawn, leaving that pattern fixed.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

variable {E U Z D : Type} [Fintype E] [Fintype U] [Fintype Z] [Fintype D]
    {μ : Law E} {ν : Law U} {α : Law Z} {κ : Law D} {n m r : ℕ}

def Gated (μ : Law E) (α : Law Z) (r : ℕ) (p : (Fin n → E) → Bool) (f : (Fin n → E) → Z) :=
  ∀ g : Z → ℝ, OrthogonalBelow μ (r+1) (fun x => if p x then g (f x) - α.p.expect g else 0)

theorem Gated.draw {p : (Fin n → E) → Bool} {f : (Fin n → E) → Z} (h : Gated μ α r p f)
    {d : (Fin m → D) → E} (a : (κ.iid m).Push μ d) :
    Gated κ α r (n := n*m) (fun w => p fun i => d (view (fun j => finProdFinEquiv (i,j)) w))
      (fun w => f fun i => d (view (fun j => finProdFinEquiv (i,j)) w)) :=
  fun g => (h g).from_draw a

def Enough (m : ℕ) (p : Fin n → Bool) :=
  ∃ j : Fin m ↪ Fin n, ∀ i, p (j i) = true

theorem Refresh.gated (R : Refresh μ ν) {f : (Fin m → U) → Z} (h : IsolatedDraw ν α r f)
    (p : (Fin n → Bool) → Bool) (a : ∀ t, p t = true → Enough m t) :
    ∃ z : (Fin n → E) → Z, Gated μ α r (fun x => p (R.active ∘ x)) z := by
  let z (x : Fin n → E) := if e : p (R.active ∘ x) = true then
    f (fun i => R.read (x ((a _ e).choose i))) else Classical.choice α.nonempty
  refine ⟨z,fun g A l v u => ?_⟩
  rw [R.redraw_mean,← (μ.iid n).p.expect_const 0]
  refine ProbDist.expect_congr _ fun x => ?_
  by_cases b : p (R.active ∘ x) = true
  · let j := (a _ b).choose
    have e (y : Fin n → U) : z (R.redraw x y) = f (view j y) := by
      unfold z
      rw [R.redraw_active,dite_eq_left b]
      exact congrArg f (funext fun i => R.recover _ _ ((a _ b).choose_spec i))
    simp only [R.redraw_active,b,↓reduceIte,e]
    exact on_subword (h.score g) j l _ (R.redraw_uses x u)
  simp only [R.redraw_active,b,Bool.false_eq_true,↓reduceIte,zero_mul,ProbDist.expect_const]

end Rati.Condensation.Law.Marginal.Table
