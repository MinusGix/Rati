/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelFullAway
import Rati.Condensation.ParityParallelCode

/-!
# The exact minimum when two mask atoms force silence
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}
  {i : U} {j : V} {f : Bool × U → A} {g : Bool × V → B} {a : A} {b : B}

/-- Price of revealing the bit away from one designated atom. -/
def awayPrice (n : Noise) (μ : Law U) (i : U) :=
  binEntropy (μ.p i) + (1-μ.p i) * binEntropy n.p

theorem reveal_away (n : Noise) (μ : Law U) (i : U) :
    revealPrice n.p (1-μ.p i) (1-μ.p i) = awayPrice n μ i := by
  have mix_eq (p x : ℝ) : mix p x x = x := by unfold mix; ring
  rw [revealPrice,sub_sub_cancel,pure_entry,entry,mix_eq,awayPrice,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub (μ.p i)]
  ring

theorem erase_costs (n : Noise) (μ : Law U) (ν : Law V) (i : U) (j : V) :
    (awayPrice n ν j,awayPrice n μ i,hiddenCost n μ ν i j) ∈ available n μ ν := by
  obtain ⟨u,a⟩ := (atom_hasEvent μ i).compl
  obtain ⟨v,b⟩ := (atom_hasEvent ν j).compl
  have e := sent n μ ν (reveal u u) (reveal v v)
  rwa [realize_reveals,a,b,revealCosts,reveal_away,reveal_away,sub_sub_cancel,
    sub_sub_cancel,rect_equal] at e

/-- The joint residual costs more than both erasure signals,
and separating the two bit values on either atom would cost more
than the residual. The lower inequalities may be equalities. -/
def ErasureRange (n : Noise) (μ : Law U) (ν : Law V) (i : U) (j : V) :=
  let t := hiddenCost n μ ν i j
  max (awayPrice n μ i) (awayPrice n ν j) ≤ t ∧
    t < min (separation n μ i) (separation n ν j)

theorem heavy_floor [Finite A] [Finite B] (h : ErasureRange n μ ν i j) :
    hiddenCost n μ ν i j ≤
      maxExcess (tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)) := by
  by_contra! lt
  have k := maxExcess_le.mp lt.le
  rw [Prod.mk_le_mk,Prod.mk_le_mk,first_cost,second_cost] at k
  obtain ⟨a,ha⟩ := must_hide (k.2.1.trans_lt (lt_min_iff.mp h.2).1)
  obtain ⟨b,hb⟩ := must_hide (k.1.trans_lt (lt_min_iff.mp h.2).2)
  exact lt.not_ge ((hidden_le n μ ν ha hb).trans (le_max_right _ _))

theorem erasure_minimum (h : ErasureRange n μ ν i j) :
    IsLeast (maxExcess '' available n μ ν) (hiddenCost n μ ν i j) := by
  refine ⟨⟨_,erase_costs n μ ν i j,max_eq_right ?_⟩,?_⟩
  · rw [max_comm]
    exact h.1
  rintro _ ⟨z,ok,rfl⟩
  obtain ⟨c,le⟩ := code_le ok
  exact (heavy_floor (f := c.1) (g := c.2) h).trans (maxExcess_mono le)

/-- The two heavy labels are forced. Outside them the only remaining
freedom is affordable refinement of the two pure announcements. -/
theorem erasure_table_iff [Finite A] [Finite B] (h : ErasureRange n μ ν i j) :
    let x := Axis.ofMask μ
    let y := Axis.ofMask ν
    let t := hiddenCost n μ ν i j
    maxExcess (tableCosts n x y (send f g)) ≤ t ↔
      FullAway f i ∧ FullAway g j ∧ charge n x y f ≤ t ∧ charge n y x g ≤ t := by
  intro x y t
  rw [maxExcess_le,Prod.mk_le_mk,Prod.mk_le_mk,first_cost,second_cost]
  constructor
  · rintro ⟨d,c,low⟩
    obtain ⟨_,u⟩ := must_hide (c.trans_lt (lt_min_iff.mp h.2).1)
    obtain ⟨_,v⟩ := must_hide (d.trans_lt (lt_min_iff.mp h.2).2)
    obtain ⟨a,b⟩ := (hidden_iff u v).mp low
    exact ⟨a,b,c,d⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨d,c,(a.joint n μ ν b).le⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
