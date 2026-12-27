/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SharedTags
import Rati.Condensation.TagSize

/-!
# Exact free tags on a uniform alphabet

Use residues modulo the alphabet size. The covering argument
works unchanged for composite cardinalities.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J D : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J} {κ : Law D}
    {n r m : ℕ}

theorem Supplies.transport (h : Supplies μ ν n r) {e : J ≃ E} (u : σ.Push μ e)
    {f : F → D} (v : ν.Push κ f) :
    Supplies σ κ n r := by
  obtain ⟨a,b⟩ := h
  let d := Prod.map e.symm f
  have w : μ.Push σ e.symm := fun j =>
    (u.mass e.symm j).symm.trans (by simpa only [Equiv.symm_comp_self] using σ.push_id j)
  have p : (μ.prod ν).Push (σ.prod κ) d := by
    intro t
    unfold d
    rw [prod_mass,w,v]
    rfl
  refine ⟨fun z i => f (a (word n e z) i),fun {k} {j} l y t => ?_⟩
  have q := ((b l y).map (word k d) t).trans ((p.iid k).mass (word k id) t)
  refine Eq.trans ?_ (((u.iid n).mass _ _).trans q)
  apply mass_congr
  intro z
  simp [view,word,d,funext_iff]

theorem supplies_uniform (h : μ.IsUniform)
    (l : r ≤ n) (c : n.choose r * (Fintype.card E ^ m) ^ r < 2 ^ (n - r)) :
    Supplies μ (μ.iid m) n r := by
  classical
  have := μ.nonempty
  let _ : NeZero (Fintype.card E) := ⟨Fintype.card_pos.ne'⟩
  let R := ZMod (Fintype.card E)
  let e : E ≃ R := Fintype.equivOfCardEq (ZMod.card _).symm
  let δ := uniformOn R
  have u : δ.IsUniform := uniformOn_uniform
  obtain ⟨a,b⟩ := SubsetSums.exists_cover (Fin m → R) l (by
    simpa [R,Fintype.card_fun,ZMod.card] using c)
  have v : Supplies δ (δ.iid m) n r := ⟨SubsetSums.linear a,b.tuples u (u.iid _)⟩
  exact v.transport (h.rename u e) ((u.rename h e.symm).iid m)

theorem fair_copy (μ : Law Bool) (u : μ.IsUniform) (p : 1 ≤ r) (l : 6 * r ≤ n) :
    ExactCode μ (fun _ => id) (withTag μ id μ) n r 0 := by
  apply tag_iff.mpr
  have h := supplies_uniform (m := 1) u (show r ≤ n by omega) (by
    simpa using SubsetSums.size_bit p l)
  exact h.transport (e := Equiv.refl _) μ.push_id (μ.iid_at 1 0)

end Rati.Condensation.TwoReader.Experiment
