/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TagUniform

/-!
# Supplying tags through a deterministic factor

Take independent local randomness from a coarser source and
use it with the original, more detailed letters. A conditional
redraw proves the joint law. The deterministic code itself
only reads the coarse word.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F G J U D : Type} [Fintype E] [Fintype F] [Fintype G]
    [Fintype J] [Fintype U] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J} {κ : Law D} {τ : Law U}
    {n k l d r m : ℕ}

private theorem swap_trailing (σ : Law J) (κ : Law D) (τ : Law U) :
    ((σ.prod κ).prod τ).Push ((σ.prod τ).prod κ) (fun z => ((z.1.1,z.2),z.1.2)) := by
  let e : (J × D) × U ≃ (J × U) × D :=
    ⟨fun z => ((z.1.1,z.2),z.1.2),fun z => ((z.1.1,z.2),z.1.2),fun _ => rfl,fun _ => rfl⟩
  exact push_equiv _ e (fun z => by simp only [Law.prod_apply,e,Equiv.coe_fn_mk];ring)

theorem lift_supply {x : E → J} (a : μ.Push σ x) {f : (Fin n → J) → Fin n → D}
    (h : Tuples (σ.iid n) (fun w i => (w i, f w i)) (σ.prod κ) id r) :
    Tuples (μ.iid n) (fun w i => (w i, f (word n x w) i)) (μ.prod κ) id r := by
  obtain ⟨U,_,τ,q,g,s⟩ := a.independent_seed
  let y := fun z : (J × D) × U => (q (z.1.1,z.2),z.1.2)
  have e := (Tape.paired σ τ n).comp (g.iid n)
  have b : ((σ.prod κ).prod τ).Push (μ.prod κ) (y ∘ Prod.map id id) :=
    (swap_trailing σ κ τ).comp (g.prod_right κ)
  intro k j i v t
  have r' := (h i v).with_seed i τ y b
  rw [← e.mass]
  refine Eq.trans ?_ ((r' t).trans (((μ.prod κ).iid k).push_id t).symm)
  apply mass_congr
  intro w
  have l : word n x (word n q (Tape.join w)) = w.1 := funext fun i => s (w.1 i,w.2 i)
  change (fun i => (q (w.1 (j i),w.2 (j i)),f (word n x (word n q (Tape.join w))) (j i))) =
      t ↔ _
  rw [l]

theorem Supplies.of_factor {x : E → J} (h : Supplies σ κ n r) (a : μ.Push σ x) :
    Supplies μ κ n r := by
  obtain ⟨f,h⟩ := h
  exact ⟨_,lift_supply a h⟩

theorem Supplies.map {f : F → D} (h : Supplies σ ν n r) (a : ν.Push κ f) :
    Supplies σ κ n r :=
  h.transport (e := Equiv.refl _) σ.push_id a

end Rati.Condensation.TwoReader.Experiment
