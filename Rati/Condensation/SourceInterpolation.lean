/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.EmbeddingWeights
import Rati.Condensation.SourceExperiments

/-!
# Local interpolation for an arbitrary finite source

Choose a finite list of moments in the source ring. One fixed
block has exact means on the source, integral grid values on every
requested moment, and profile weights as close as desired to a
genuine point mass on every word. The number of embeddings used
need not equal the number of profiles.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
variable {D K E : Type} [Fintype D] [Fintype E] {κ : Law D} {σ : Law E}
    [Fintype K] [DecidableEq K]

structure LocalBlock (σ : Law E) (P : Spectrum κ K) (S : Set ℝ) (N : ℕ) (ε : ℝ)
    (I : Type) [Fintype I] where
  mark : I → Aut
  origin : I
  principal : mark origin = ident
  size : ℕ
  precision : ℕ
  u : (Fin size → E) → I → ℂ
  total : ∀ x, ∑ z, u x z = 1
  off : ∀ z, z ≠ origin → av (σ.iid size) ident (fun x => u x z) = 0
  grid : ∀ x y, y ∈ S → Mesh (N^precision) (moment mark (u x) y)
  near : ∀ x, CloseTo P ε (grouped P mark (u x))
  real : ∀ x (k : P.Physical), ((grouped P mark (u x) k.val).re : ℂ) =
    grouped P mark (u x) k.val

omit [Fintype K] in
theorem Draws.interpolate [Finite K] (a : Draws σ κ) (P : Spectrum κ K) {S : Set ℝ}
    (s : S.Finite) (r : S ⊆ sourceRing σ) {ε : ℝ} (l : 0 < ε) :
    ∃ g : ℕ, 0 < g ∧ (g : ℝ)⁻¹ ∈ sourceRing σ ∧
      ∀ N : ℕ, 1 < N → g ∣ N → ∃ (I : Type) (_ : Fintype I), Nonempty (LocalBlock σ P S N ε I) := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨m,v,w⟩ := P.indicators
  let T := insert (1 : ℝ) (S ∪ Set.range (κ.iid m).p)
  have u : T ⊆ sourceRing σ := by
    rintro _ (rfl|h|⟨x,rfl⟩)
    · exact (sourceRing σ).one_mem
    · exact r h
    rw [iid_apply]
    exact (sourceRing σ).prod_mem fun _ _ => a.mem _
  obtain ⟨n,b,h,y,e⟩ := mass_basis (show T.Finite from
    (s.union (Set.finite_range _)).insert _)
  have f := fun j => in_ring u (y j)
  obtain ⟨c,t⟩ := e 1 (Set.mem_insert _ _)
  obtain ⟨β,z⟩ := decoder (fun x => e _ (Set.mem_insert_of_mem _
    (Or.inr (Set.mem_range_self x)))) w
  obtain ⟨g,p,b',o,q,d⟩ := anchor f t
  obtain ⟨I,_,i,j,D',j',g'⟩ := finite_dual h
  obtain ⟨L,⟨F,F'⟩,V,V',V₁,V₂⟩ := ((scores f).and (a.signal P (half_pos l))).exists
  refine ⟨g,p,b',fun N N' k => ?_⟩
  obtain ⟨B,M,M',t',G,W⟩ := z.grid h N' k l t q d F F' V V' V₁ V₂
  have y' (x) := liftAt_moments j' g' (M x)
  refine ⟨I,inferInstance,⟨i,j,j',L,B,fun x => liftAt j D' b (M x),
    fun x => (y' x).total (t' x) t,fun y u => ?_,fun x y b => ?_,fun x => ?_,fun x m => ?_⟩⟩
  · rw [liftAt_mean M',hit,ite_eq_right (Ne.symm u)]
  · exact (y' x).grid (G x) (e y (Set.mem_insert_of_mem _ (Or.inl b)))
  · rw [(y' x).grouped z]
    exact W x
  rw [(y' x).grouped z]
  exact z.real h (fun j => (G x j).real (pow_pos (by omega) _)) m

end Rati.Condensation.Law.Marginal.Arithmetic
