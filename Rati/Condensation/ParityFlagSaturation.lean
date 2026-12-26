/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagEquality

/-!
# Saturation of the pin

At equality the positive terms in the comparison all vanish. The
unique minimizing pair of marks then forces all three budgets to bind.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace Labeling

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] (T : Labeling n I J S)

open Priority

/-- Equality forces a rectangular silent event, a single priority
order on the intersection, and tight budgets for the two readers. -/
structure Saturated : Prop where
  exact_union : T.E.error = 0
  paid : T.swap.charged = T.E.size * T.E.swap.size
  first : T.law.given T.s Prod.fst = Priority.left n.p (2*T.E.size) (2*T.E.swap.size)
  second : T.law.given T.s Prod.snd = side n.p (2*T.E.size)
  first_pin : T.law.given T.s Prod.fst = pinScore n
  second_pin : T.law.given T.s Prod.snd = pinScore n
  joint_pin : information n + T.law.given T.s Prod.fst + T.law.given T.s Prod.snd -
    T.law.H T.s = pinScore n

theorem saturated [Finite S] (h : High n) (hx : Near n T.E.size) (hy : Near n T.E.swap.size)
    (m : T.E.mass ≤ 1 / 12) (order : T.charged ≤ T.swap.charged)
    (cheap : Axis.cost n T.x T.y T.s ≤ pinScore n) : T.Saturated := by
  have k := (T.pin_regret h hx hy m order).trans cheap
  have v := mul_nonneg h.pinMass_pos.le
    (add_nonneg (add_nonneg T.variation_nonneg T.swap.variation_nonneg) T.twice_nonneg)
  have err : T.E.error = 0 := by linarith only [k,v,T.missed_nonneg,T.E.error_nonneg]
  have miss : T.missed = 0 := by linarith only [k,v,T.missed_nonneg,err]
  have var : T.variation + T.swap.variation + T.twice ≤ 0 := by
    apply le_of_mul_le_mul_left _ h.pinMass_pos
    linarith only [k,err,miss]
  have no : T.charged = 0 := by
    linarith only [var,T.balance order,T.charged_nonneg,T.variation_nonneg,T.swap.variation_nonneg,
      T.twice_nonneg,miss]
  have all : T.swap.charged = T.E.size * T.E.swap.size := by
    linarith only [var,T.total,T.variation_nonneg,T.swap.variation_nonneg,T.twice_nonneg,no,miss]
  have erase : T.E.erasure = 0 := by
    linarith only [T.E.error_split,err,T.E.stray_nonneg,T.E.erasure_nonneg]
  have l₁ : T.E.hiddenMass = 0 := by
    linarith only [erase,T.E.hidden_total,T.E.hiddenMass_nonneg,T.E.swap.hiddenMass_nonneg]
  have l₂ : T.swap.E.hiddenMass = 0 := by
    change T.E.swap.hiddenMass = 0
    linarith only [erase,T.E.hidden_total,l₁,T.E.swap.hiddenMass_nonneg]
  have a : Priority.left n.p (2*T.E.size) (2*T.E.swap.size) ≤ T.law.given T.s Prod.fst := by
    have l := T.split_singleton h hy hx
    rw [l₁,no,sub_zero,mul_assoc,unitCost,mul_div_cancel₀ _ T.posY.ne'] at l
    unfold side at l
    unfold Priority.left
    linarith only [l,T.variation_nonneg]
  have b : side n.p (2*T.E.size) ≤ T.law.given T.s Prod.snd := by
    have l := T.swap.split_singleton h hx hy
    rw [T.swap_given,l₂,all,
      show T.swap.E.size = T.E.swap.size from rfl,show T.swap.E.swap.size = T.E.size from rfl] at l
    linarith only [l,T.swap.variation_nonneg]
  have c : joint n.p (2*T.E.size) (2*T.E.swap.size) ≤
      information n + T.law.given T.s Prod.fst + T.law.given T.s Prod.snd - T.law.H T.s := by
    linarith only [T.joint_near h hx hy m,T.E.stray_nonneg,erase,miss]
  change max (max (T.law.given T.s Prod.fst) (T.law.given T.s Prod.snd))
    (information n + T.law.given T.s Prod.fst + T.law.given T.s Prod.snd - T.law.H T.s) ≤ _ at cheap
  rw [max_le_iff,max_le_iff] at cheap
  have opt : Priority.cost n.p (2*T.E.size) (2*T.E.swap.size) ≤ pinScore n :=
    max_le (max_le (a.trans cheap.1.1) (b.trans cheap.1.2)) (c.trans cheap.2)
  obtain ⟨q,r⟩ := (h.pin.optimal (Ioo_subset_Icc_self (hx.mark h))
    (Ioo_subset_Icc_self (hy.mark h))).mp opt
  have costs := h.pin.costs
  rw [← q,← r] at costs
  exact ⟨err,all,(cheap.1.1.trans_eq costs.1.symm).antisymm a,
    (cheap.1.2.trans_eq costs.2.1.symm).antisymm b,cheap.1.1.antisymm (costs.1.symm.trans_le a),
    cheap.1.2.antisymm (costs.2.1.symm.trans_le b),cheap.2.antisymm (costs.2.2.symm.trans_le c)⟩

end Labeling
end Rati.Condensation.NoisyParity.Masks.Weak
