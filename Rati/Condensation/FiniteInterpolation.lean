/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SourceGrid

/-!
# One divisor for all simultaneous product estimates

A single draw of the desired law, together with an integral
comparison, suffices for signed estimates on some grid. The
reciprocal of its divisor belongs to the source ring.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
variable {E D K : Type} [Fintype E] [Fintype D] [Fintype K]
    {κ : Law D} {σ : Law E}

theorem Draws.product_grid (a : Draws σ κ) (h : Compares σ κ.p.prob) (P : Spectrum κ K) :
    ∃ g : ℕ, 0 < g ∧ (g : ℝ)⁻¹ ∈ sourceRing σ ∧
      ∀ N : ℕ, 1 < N → g ∣ N → ProductGrid σ κ P.law N := by
  classical
  obtain ⟨S,s,v,f⟩ := h.gate P
  obtain ⟨L,b,w⟩ := P.sizes
  obtain ⟨m,u,z⟩ := P.indicators
  let A := S ∪ Set.range κ.p ∪ Set.range (κ.iid m).p
  have t : A.Finite := (s.union (Set.finite_range _)).union (Set.finite_range _)
  have r : A ⊆ sourceRing σ := by
    rintro _ ((y|⟨d,rfl⟩)|⟨x,rfl⟩)
    · exact v y
    · exact a.mem d
    rw [iid_apply]
    exact (sourceRing σ).prod_mem fun j _ => a.mem _
  obtain ⟨g,p,c,d⟩ := a.interpolate P (products_finite t (2048 + 1)) (products_ring r _)
    b.accuracy_pos
  refine ⟨g,p,c,fun N n l => ?_⟩
  obtain ⟨I,_,⟨B⟩⟩ := d N n l
  obtain ⟨W,e⟩ := f (A := A) (fun _ u => Or.inl (Or.inl u)) B.mark
  exact B.product_grid b w e (fun j => Or.inl (Or.inr (Set.mem_range_self j)))
    (p := (κ.iid m).p) (fun x => Or.inr (Set.mem_range_self x)) z n

end Rati.Condensation.Law.Marginal.Arithmetic
