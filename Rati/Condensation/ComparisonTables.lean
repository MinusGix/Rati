/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AuxiliaryComparison

/-!
# Compact tables for the rate and loss of information
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Comparison
open Real Set Rati.Learning Law

variable {E F X B A : Type} [Fintype E] [Fintype F] [Fintype B] [Nonempty B]
    [Fintype A] [Nonempty A] {μ : Law E} {ν : Law F} {p : F → E}
    (x : Bool → E → X) (K : Channel E A ℝ) (dir : Direction)

/-- Joint distribution of the hidden state and a bounded label.
Whole columns are allowed to vanish. -/
abbrev JointTable (μ : Law E) (L : Type) [Fintype L] :=
  ↥(Weighted.allowed μ (Prod.fst : E × L → E))

abbrev Table (μ : Law E) := JointTable μ (ValueLabels E)

theorem compact (μ : Law E) : CompactSpace (Table μ) :=
  isCompact_iff_compactSpace.mp (Weighted.compact _ _)

def signal {L : Type} [Fintype L] (t : JointTable μ L) : Channel E L ℝ where
  kernel e := {
    prob j := t.val (e,j) / μ.p e
    nonneg j := div_nonneg (t.property.1.1 _) (μ.pos _).le
    sum_eq_one := by
      classical
      have h : Weighted.mass t.val Prod.fst e = μ.p e := mem_iInter.mp t.property.2 e
      rw [← Finset.sum_div,div_eq_iff (μ.pos _).ne',one_mul]
      rw [Weighted.mass,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem e
        (Finset.mem_univ e)] at h
      · simpa using h
      intro j _ n
      simp [n] }

def cost (t : Table μ) := tableTension μ x t.val

theorem continuous_cost : Continuous (cost x (μ := μ)) :=
  (continuous_table μ x).comp continuous_subtype_val

theorem continuous_signal : Continuous (fun t : Table μ => gap K dir (signal t)) := by
  have : Nonempty E := μ.nonempty
  apply continuous_gap
  intro e b
  change Continuous (fun t : Table μ => t.val (e,b) / μ.p e)
  exact ((continuous_apply (e,b)).comp continuous_subtype_val).div_const _

/-- Every table is a genuine extension. Bound its support by
the number of entries, including at a boundary optimum. -/
theorem realize (t : Table μ) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → ValueLabels E) (a : ρ.Push μ r),
      Fintype.card G ≤ Fintype.card E * (Fintype.card E + 3) ∧
      tension ρ (fun i => x i ∘ r) s = cost x t ∧ a.observe s = signal t := by
  obtain ⟨G,g,ρ,e,d,h,k⟩ := Weighted.restrict t.property
  refine ⟨G,g,ρ,Prod.fst ∘ e,Prod.snd ∘ e,h,by simpa [ValueLabels] using d,
    (table_eq x h k).symm,?_⟩
  ext i j
  rw [h.observe_apply]
  exact congrArg (· / μ.p i) (k (i,j))

theorem table_of (h : ν.Push μ p) (q : F → B) :
    ∃ t : Table μ, cost x t ≤ tension ν (fun i => x i ∘ p) q ∧
      gap K dir (h.observe q) ≤ gap K dir (signal t) := by
  obtain ⟨G,g,ρ,r,s,a,b,f⟩ := reduce_gap x K dir h q
  let e := fun z => (r z,s z)
  let t : Table μ := ⟨ρ.mass e,Weighted.pad (e := e) («π» := Prod.fst) a⟩
  have m : a.observe s = signal t := by
    ext i j
    exact a.observe_apply s i j
  exact ⟨t,(table_eq x (e := e) a (fun _ => rfl)).trans_le b,m ▸ f⟩

end Rati.Condensation.TwoReader.Comparison
