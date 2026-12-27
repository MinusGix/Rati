/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderPrice
import Rati.Condensation.ExactIndependence
import Rati.Condensation.ParityExactRadius

/-!
# The asymptotic obstruction to exact product views

At vanishing price slack exact conditional independence can last
through only a sublinear number of positions.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Filter Topology Experiment

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    {Y D : Type} [Fintype D] {K : Channel State D ℝ} {v : ℝ}

/-- This relaxation allows arbitrary public behavior at each position.
Only the conditional independence of small sets of pairs is prescribed. -/
def Feasible (n r : ℕ) (v : ℝ) : Prop :=
  ∃ (F S Y : Type) (_ : Fintype F) (ν : Law F) (z : F → Fin n → State)
      (s : F → S) (y : Bool → F → Y),
    ν.Push ((square p).iid n) z ∧
    (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) ∧
    info ν y ≤ info ((square p).iid n) (words n read) ∧
    Local.Independent ν z s r ∧ objective ν y s ≤ n * v

theorem feasible_of_exact (a : ExactCode (square p) read K n r v) (b : 1 ≤ r) :
    Feasible p n r v := by
  obtain ⟨F,S,j,_,ν,z,s,d,h,c,w⟩ := a
  exact ⟨F,S,_,j,ν,z,s,fun i => words n read i ∘ z,h,fun _ _ _ u => u,
    (info_pull h _).le,w.independent b,c⟩

theorem feasible_of_refine {h : ν.Push ((square p).iid n) z} {y : Bool → F → Y}
    (a : ExactCodeOn h y K r v) (b : 1 ≤ r)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) : Feasible p n r v := by
  obtain ⟨G,S,j,_,ρ,u,s,d,w,c,l⟩ := a
  exact ⟨G,S,Y,j,ρ,z ∘ u,s,fun i => y i ∘ u,w.comp h,fun i _ _ e => f i e,
    (info_pull w _).trans_le g,l.independent b,c⟩

theorem vanishing (k : ℕ → ℕ) (q : ∀ᶠ n in atTop, k n ≤ n)
    (a : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Feasible p n (k n) (binaryRate p.p + ε)) :
    Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun l h => Eventually.of_forall (fun n => h.trans_le
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))),?_⟩
  intro τ t
  obtain ⟨η,e,d⟩ := rigidity p t
  filter_upwards [q,a _ (half_pos e),eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/τ))] with n b w u j
  have g : (0:ℝ) < n := Nat.cast_pos.mpr u
  apply (div_lt_iff₀ g).mpr
  by_contra! l
  have m : 2 ≤ k n := by exact_mod_cast le_trans ((div_le_iff₀' t).mp j) l
  obtain ⟨F,S,Y,_,ν,z,s,y,h,f,o,i,c⟩ := w
  have z' := (d m b l h f o i).trans c
  linarith only [(le_of_mul_le_mul_left z' g),e]

end Rati.Condensation.NoisyParity.Words.Order
