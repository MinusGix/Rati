/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SourceSeeds
import Rati.Condensation.RowSampling

/-!
# An arbitrary finite family of rows from one random rule

Work on the positive support of each row. Draw the rows on disjoint
blocks, and multiply their comparisons. This keeps the criterion
on the original entries even when different rows have different
supports.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E J D X Y : Type} [Fintype J] [Fintype X] [Fintype Y]
    {σ : Law J} {κ : Law X} {τ : Law Y}

theorem Draws.prod (h : Draws σ κ) (a : Draws σ τ) : Draws σ (κ.prod τ) := by
  obtain ⟨m,f,u⟩ := h
  obtain ⟨n,g,v⟩ := a
  refine ⟨m+n,Prod.map f g ∘ (Law.append J m n).symm,?_⟩
  intro b
  rw [← (σ.iid_append m n).mass,comp_assoc,Equiv.symm_comp_self,comp_id,prod_mass,u,v]
  rfl

theorem Compares.prod (h : Compares σ κ.p.prob) (a : Compares σ τ.p.prob) :
    Compares σ (κ.prod τ).p.prob := by
  obtain ⟨W,b,w⟩ := h
  obtain ⟨V,c,v⟩ := a
  refine ⟨W*V,fun i => ?_,fun i j d k => ?_⟩
  · change W.val (i,i) * V.val (i,i) = 1
    rw [b,c,one_mul]
  change W.val (i,j) * V.val (i,j) ≠ 0 at d
  rw [prod_apply,map_mul,map_mul,w _ _ (left_ne_zero_of_mul d),v _ _ (right_ne_zero_of_mul d)]

variable {q : E → D → ℝ}

theorem Compares.row {e : E} (h : Compares σ (uncurry q))
    {m : ℕ} {f : (Fin m → J) → D} (l : (σ.iid m).mass f = q e) :
    ∃ (T : Type) (_ : Fintype T) (ν : Law T), Draws σ ν ∧ Compares σ ν.p.prob ∧
      ∃ g : T → D, ν.mass g = q e := by
  classical
  obtain ⟨ν,t⟩ := (σ.iid m).to_range f
  have z (y : Set.range f) : ν.p y = q e y.val := by
    rw [← t y,← l]
    unfold mass
    refine sum_congr rfl fun x _ => ?_
    simp only [Subtype.ext_iff,Set.rangeFactorization_coe]
  refine ⟨_,_,ν,⟨_,_,t⟩,?_,Subtype.val,?_⟩
  · obtain ⟨w,a,u⟩ := h
    exact ⟨w,a,fun i j k y => by rw [z]; exact u i j k (e,y.val)⟩
  exact (funext (t.mass Subtype.val)).symm.trans l

theorem Compares.rules (h : Compares σ (uncurry q)) {m : ℕ}
    (l : ∀ e, ∃ f : (Fin m → J) → D, (σ.iid m).mass f = q e) (S : Finset E) :
    ∃ (T : Type) (_ : Fintype T) (ν : Law T), Draws σ ν ∧ Compares σ ν.p.prob ∧
      ∀ e ∈ S, ∃ g : T → D, ν.mass g = q e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_,_,σ.iid 0,⟨0,id,push_id _⟩,⟨1,fun _ => rfl,fun i j _ d => ?_⟩,by simp⟩
    simp only [iid_apply,Finset.univ_eq_empty,prod_empty,map_one]
  | @insert e s _ ih =>
    obtain ⟨T,_,ν,a,b,c⟩ := ih
    obtain ⟨f,z⟩ := l e
    obtain ⟨U,_,ρ,w,v,d,y⟩ := h.row z
    refine ⟨_,_,ν.prod ρ,a.prod w,b.prod v,fun x u => ?_⟩
    rcases mem_insert.mp u with rfl|l
    · exact ⟨_,(funext ((ν.prod_snd ρ).mass d)).trans y⟩
    obtain ⟨g,t⟩ := c x l
    exact ⟨_,(funext ((ν.prod_fst ρ).mass g)).trans t⟩

end Rati.Condensation.Law.Marginal.Arithmetic
