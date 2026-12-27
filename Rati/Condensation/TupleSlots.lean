/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TupleMoments
import Rati.Condensation.WordLayout

/-!
# Inspecting positions grouped in blocks

For a tuple of k distinct slots one needs at most k distinct
blocks. Shorter final blocks cause no loss.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

variable {E F J : Type} [Fintype E] [Fintype F] [Fintype J]
    {μ : Law E} {ν : Law F} {σ : Law J} {m d l n k r : ℕ}

def slots {J : Type} (e : Fin n → Fin m × Fin l) (w : Fin m → Fin l → J) (i : Fin n) :=
  w (e i).1 (e i).2

theorem iid_slots (σ : Law J) {e : Fin n → Fin m × Fin l} (p : Injective e) :
    ((σ.iid l).iid m).Push (σ.iid n) (slots e) := by
  have g : (σ.iid (m*l)).Push (σ.iid n) (view (finProdFinEquiv ∘ e)) :=
    tensor_view (fun _ => σ) (finProdFinEquiv.injective.comp p)
  have a : slots (J := J) e = view (finProdFinEquiv ∘ e) ∘ flatten J m l := by
    funext w i
    exact (flatten_apply w (e i).1 (e i).2).symm
  rw [a]
  exact (σ.iid_groups m l).comp g

theorem Tuples.slots {y : E → Fin m → Fin l → J} {t : F → Fin l → J}
    (a : Tuples μ y ν t r) (w : ν.Push (σ.iid l) t) {e : Fin n → Fin m × Fin l}
    (p : Injective e) : Tuples μ (slots e ∘ y) σ id r := by
  intro k j i h
  apply SameLaw.of_expect
  intro f
  let g := fun z => f (Marginal.slots (e ∘ j) z)
  have b : Degree r g := by
    refine .term ((view_card (Prod.fst ∘ e ∘ j)).trans h) ?_
    intro x y s
    refine congrArg f (funext fun t => ?_)
    exact congrFun (s _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))) _
  exact (a.degree b).trans (((w.iid m).comp (iid_slots σ (p.comp i))).expect f)

theorem layout (a : d * m ≤ n) (b : n ≤ l * m) (p : d ≤ l) :
    ∃ (e : Fin n → Fin m × Fin l) (j : Fin m → Fin d → Fin n), Injective e ∧
      ∀ i t, e (j i t) = (i, Fin.castLE p t) := by
  let e := Prod.swap ∘ finProdFinEquiv.symm ∘ Fin.castLE b
  let j := fun (i : Fin m) (t : Fin d) => Fin.castLE a (finProdFinEquiv (t,i))
  refine ⟨e,j,Prod.swap_injective.comp
    (finProdFinEquiv.symm.injective.comp (Fin.castLE_injective _)),fun i t => ?_⟩
  have c : Fin.castLE b (j i t) = finProdFinEquiv (Fin.castLE p t,i) := Fin.ext rfl
  simp only [e,comp_apply,c,Equiv.symm_apply_apply,Prod.swap_prod_mk]

end Rati.Condensation.Law.Marginal
