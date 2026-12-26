/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCollisionRow
import Rati.Condensation.ParityCollisionJoint
import Rati.Condensation.ParityFlagComparison

/-!
# Exact pinning near independence

No assumption about the shape, number or names of the shared labels is
needed. Choose the priority order from the two collision charges, then
dominate the priced exchange by the variation and joint penalties.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace Labeling

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] (T : Labeling n I J S)

variable (h : High n) (hx : Close n T.E.size) (hy : Close n T.E.swap.size)
    (m : T.E.mass ≤ 2 * information n)

open Priority
include h hx hy m

/-- The quantitative comparison in the selected order. -/
theorem regret [Finite S] {t : ℝ} (root : Pinned n t) (order : T.charged ≤ T.swap.charged) :
    t + T.E.error/128 + T.missed/4 +
        price n * (T.variation+T.swap.variation+T.twice)/32 ≤ Axis.cost n T.x T.y T.s := by
  have r := T.swap.singleton_lower h hx
  rw [T.swap_given,show T.swap.E.error = T.E.error from T.E.error_swap] at r
  exact comparison h root hx hy T.charged_nonneg T.twice_nonneg T.missed_nonneg
    T.variation_nonneg T.swap.variation_nonneg T.E.error_nonneg T.total (T.balance order)
    (T.singleton_lower h hy) r (T.joint_lower h hx hy m)

private theorem lower_ordered [Finite S] {t : ℝ} (root : Pinned n t)
    (order : T.charged ≤ T.swap.charged) :
    t ≤ Axis.cost n T.x T.y T.s := by
  have v := mul_nonneg (price_pos n).le
    (add_nonneg (add_nonneg T.variation_nonneg T.swap.variation_nonneg) T.twice_nonneg)
  linarith only [T.regret h hx hy m root order,T.E.error_nonneg,T.missed_nonneg,v]

theorem lower [Finite S] {t : ℝ} (root : Pinned n t) : t ≤ Axis.cost n T.x T.y T.s := by
  rcases le_total T.charged T.swap.charged with le|le
  · exact T.lower_ordered h hx hy m root le
  · rw [← T.swap_cost]
    exact T.swap.lower_ordered h hy hx (T.E.mass_swap.trans_le m) root le

end Labeling
open Priority TwoReader
variable {n : Noise}

theorem High.pin (h : High n) : Pinned n (pinScore n) := by
  have v := h.weak
  unfold corr at v
  exact pinScore_pinned n (star.hp.2.trans (by linarith))

/-- Every finite deterministic labeling costs at least the pin. -/
theorem High.table_lower (h : High n) {I J S : Type} [Fintype I] [Fintype J] [Finite S]
    (x : Axis I) (y : Axis J) (s : I × J → S) : pinScore n ≤ Axis.cost n x y s := by
  rcases le_total (pinScore n) (Axis.cost n x y s) with le|le
  · exact le
  obtain ⟨z,m,hx,hy⟩ := RareEvent.locate_table n x y s h le
  let T : Labeling n I J S := ⟨x,y,s,z,hx.pos,hy.pos⟩
  exact T.lower h hx hy m h.pin

/-- Unrestricted converse, including all finite extensions of the mask
law and any decodable system of private and shared slots. -/
theorem High.unrestricted (h : High n) {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a) :
    pinScore n ≤ worst ρ (fun i => obs i ∘ proj) a := by
  obtain ⟨_,_,_,_,x,y,s,_,_,low⟩ := Axis.reduce_model push dec
  exact (h.table_lower x y s).trans low

theorem High.exact (h : High n) : optimum n = pinScore n := by
  obtain ⟨_,_,_,_,μ,ν,_,_,_,dec,eq⟩ := optimum_attained n
  exact le_antisymm (optimum_le_pinScore n)
    ((h.unrestricted (law n μ ν).push_id dec).trans_eq eq)

/-- A sufficient explicit interval for the exact formula. No table
certificate or assumption on the shared partition is used. -/
theorem optimum_eq_pinScore (n : Noise) (hp : 31 / 64 ≤ n.p) :
    optimum n = pinScore n :=
  High.exact (by unfold High corr; linarith)

end Rati.Condensation.NoisyParity.Masks.Weak
