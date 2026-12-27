/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SupplyFactor
import Rati.Condensation.TupleSlots

/-!
# Block sources supply individual letters

Each block need use only the first d entries to obtain its
randomness. Give the blocks some spare positions and discard
the padding after the requested word length.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F G J U D : Type} [Fintype E] [Fintype F] [Fintype G]
    [Fintype J] [Fintype U] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J} {κ : Law D} {τ : Law U}
    {n k l d r m : ℕ}

theorem supply_blocks {x : (Fin d → E) → J} (a : (μ.iid d).Push σ x)
    (h : Supplies σ (κ.iid l) m r) (u : d * m ≤ n) (v : n ≤ l * m) (p : d ≤ l) :
    Supplies μ κ n r := by
  obtain ⟨e,j,w,b⟩ := layout u v p
  let z := view (Fin.castLE p) (E := E)
  have y : (μ.iid l).Push (μ.iid d) z :=
    tensor_view (fun _ => μ) (Fin.castLE_injective p)
  obtain ⟨f,g⟩ := h
  have h' := lift_supply (y.comp a) g
  let t := fun w : Fin m → Fin l → E => f (word m (x ∘ z) w)
  let H := ((μ.iid l).prod (κ.iid l))
  have J' : Tuples ((μ.iid l).iid m) (fun w i => Tape.join (w i,t w i)) H Tape.join r :=
    fun _ _ i l => (h' i l).map (word _ Tape.join)
  have o := J'.slots (Tape.paired μ κ l) w
  let read := fun (w : Fin n → E) i => x (w ∘ j i)
  let q := fun w => slots e (f (read w))
  refine ⟨q,fun {k} {i} a c s => ?_⟩
  rw [← (iid_slots μ w).mass]
  refine Eq.trans ?_ (o a c s)
  apply mass_congr
  intro w
  have d' : read (slots e w) = word m (x ∘ z) w := by
    funext i
    refine congrArg x (funext fun l => ?_)
    simp only [comp_apply,slots,b,z,view]
  unfold q
  simp only [comp_apply,d']
  rfl

theorem supply_blocks_rate {x : (Fin d → E) → J} (a : (μ.iid d).Push σ x) (q : 0 < d)
    {L : ℕ} (l : 0 < L)
    (h : ∀ {m r : ℕ}, 1 ≤ r → L * r ≤ m → Supplies σ (κ.iid (2 * d)) m r)
    (p : 1 ≤ r) (v : d * L * r ≤ n) :
    Supplies μ κ n r := by
  let u := n/d
  have b : L * r ≤ u := (Nat.le_div_iff_mul_le q).mpr (by rwa [mul_comm,← mul_assoc])
  have w : 1 ≤ u := (Nat.mul_pos l p).trans_le b
  have e : n ≤ (2 * d)*u := by
    have c := Nat.mod_lt n q
    have m := Nat.mod_add_div n d
    have t := Nat.le_mul_of_pos_right d w
    rw [mul_assoc,two_mul]
    unfold u at t ⊢
    omega
  exact supply_blocks a (h p b) (Nat.mul_div_le n d) e (by omega)

end Rati.Condensation.TwoReader.Experiment
