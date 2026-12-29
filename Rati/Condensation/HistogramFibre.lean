/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.MeanCover
import Rati.Condensation.HistogramRate
import Rati.Condensation.WordOrbit
import Rati.Condensation.ExperimentFloor

/-!
# Representing a histogram by a positive experiment

Pass to the letters actually present. The resulting alphabet and
the auxiliary extension for its optimal experiment have size
bounds independent of the length of the word.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E D X : Type} [Fintype E] [Fintype D] {n : ℕ}

theorem small_floor (μ : Law E) (x : Bool → E → X) :
    ∃ (F : Type) (_ : Fintype F) (ν : Law F) (p : F → E) (q : F → Labels E)
      (h : ν.Push μ p), Fintype.card F ≤ Fintype.card E * (Fintype.card E + 2) ∧
        price x h q = singleRate μ x := by
  classical
  obtain ⟨G,_,ξ,u,v,k,r⟩ := floor_attained μ x
  let a w := (u w,v w)
  obtain ⟨ν,g⟩ := ξ.to_range a
  let p (w : range a) := w.val.1
  let q (w : range a) := w.val.2
  have h : ν.Push μ p := by
    intro b
    rw [← g.mass]
    exact k _
  refine ⟨_,_,ν,p,q,h,?_,?_⟩
  · exact (Fintype.card_subtype_le _).trans_eq (by simp [Labels])
  rw [← r,price,price,← objective_pull g,← g.given]
  rfl

theorem fibre [NeZero n] (ρ : Law D) (z : D → Sample E n)
    (same : ∀ a b, counts n (z a) = counts n (z b)) :
    ∃ (F : Type) (_ : Fintype F) (μ : Law F) (p : F ↪ E) (u : D → Sample F n),
      ρ.MeanLetters u μ ∧ word n p ∘ u = z ∧
      ∀ a, μ.mass p = (Law.empirical (z a)).prob := by
  classical
  obtain ⟨d⟩ := ρ.nonempty
  let w := z d
  choose σ h using fun a => perm_of_counts (same a d)
  obtain ⟨μ,k⟩ := (position n).to_range w
  let g := rangeFactorization w
  let p : range w ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let u (a : D) := g ∘ σ a
  have avg (a : D) (l : range w → ℝ) : ∑ i, l (u a i) = n * μ.p.expect l := by
    have t : μ.p.expect l = (position n).p.expect (l ∘ g) := (k.expect l).symm
    rw [t,show (∑ i, l (u a i)) = ∑ i, l (g i) from Equiv.sum_comp (σ a) (l ∘ g)]
    simp only [position,ProbDist.expect,uniform_apply,Fintype.card_fin,← Finset.mul_sum,
      comp_apply]
    exact (mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne n) _).symm
  refine ⟨_,_,μ,p,u,fun l => ?_,funext (fun a => (h a).symm),fun a => ?_⟩
  · exact (ρ.p.expect_congr (fun a => avg a l)).trans (ρ.p.expect_const _)
  funext b
  rw [← k.mass]
  change (position n).mass w b = _
  have lift : (Law.empirical (z a)).prob b = (position n).mass (z a) b := by
    simp [Law.empirical,Law.mass,position,ProbDist.map_apply]
  rw [lift,h a]
  simp only [Law.mass,position,uniform_apply,comp_apply]
  exact (Equiv.sum_comp (σ a) (fun i => if w i = b then (Fintype.card (Fin n):ℝ)⁻¹ else 0)).symm

end Rati.Condensation.TwoReader.Histogram
