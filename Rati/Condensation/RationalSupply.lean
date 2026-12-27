/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SupplyBlocks
import Rati.Condensation.DrawCriterion
import Rati.Condensation.DenominatorGap
import Rati.Condensation.UniformLabels
import Rati.Condensation.HistogramBias

/-!
# From one uniform draw to many local samples

Once a block gives a uniform draw, its powers can sample every
compatible rational target. Generate the labels of entire blocks
at once. The order of inspection loses only a constant factor.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F G J U D : Type} [Fintype E] [Fintype F] [Fintype G]
    [Fintype J] [Fintype U] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J} {κ : Law D} {τ : Law U}
    {n k l d r m : ℕ}
    {N : ℕ}

/-- Supply any rational law whose denominator divides a power
of the uniform alphabet size. -/
theorem uniform_supply_rate (u : σ.IsUniform)
    (p : HasDenominator (Fintype.card J ^ m) κ.p) :
    ∃ L : ℕ, 0 < L ∧ ∀ {n r : ℕ}, 1 ≤ r → L * r ≤ n → Supplies σ κ n r := by
  have d : HasDenominator (Fintype.card (Fin m → J)) κ.p := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact p
  obtain ⟨f,e⟩ := (u.iid m).sample κ.p.sum_eq_one d
  have a : (σ.iid m).Push κ f := congrFun e
  obtain ⟨L,l,b⟩ := SubsetSums.length (Fintype.card J ^ m)
  exact ⟨L,l,fun {_ r} k w => (supplies_uniform u
    ((Nat.le_mul_of_pos_left r l).trans w) (SubsetSums.size l b k w)).map a⟩

theorem draw_supply_rate (u : σ.DrawsUniform N) (l : 0 < N)
    (p : HasDenominator (N ^ m) κ.p) :
    ∃ L : ℕ, 0 < L ∧ ∀ {n r : ℕ}, 1 ≤ r → L * r ≤ n → Supplies σ κ n r := by
  obtain ⟨d,q,x,o⟩ := u
  let _ : NeZero N := ⟨l.ne'⟩
  let μ := uniformOn (Fin N)
  have b : μ.IsUniform := uniformOn_uniform
  have a : (σ.iid d).Push μ x := fun i => by rw [b.value,Fintype.card_fin,o]
  have c : HasDenominator (Fintype.card (Fin N) ^ (m * (2*d))) (κ.iid (2*d)).p := by
    rw [Fintype.card_fin,pow_mul]
    exact p.iid _
  obtain ⟨L,g,f⟩ := uniform_supply_rate b c
  exact ⟨d*L,Nat.mul_pos q g,fun {_ _} v w => supply_blocks_rate a q g f v w⟩

omit [Fintype D] in
/-- After fixing the first letter, the other m letters of the
one-position construction are an independent row sampler. -/
theorem LabelMap.sampler {j : F → J} {t : F → D} (a : LabelMap σ ν j t (m + 1) 1) :
    ∃ q : J × (Fin m → J) → D,
      (σ.prod (σ.iid m)).SameLaw (fun w => (w.1, q w)) ν (fun w => (j w, t w)) := by
  obtain ⟨f,g⟩ := a
  let u := prepend J m ∘ (Prod.swap : J × (Fin m → J) → _)
  have e : (σ.prod (σ.iid m)).Push (σ.iid (m+1)) u :=
    ((σ.iid m).prod_swap σ).comp (σ.iid_prepend m)
  refine ⟨fun a => f (u a) 0,fun d => ?_⟩
  have p := (e.mass (fun w => (w 0,f w 0)) d).trans (g.letter le_rfl 0 d)
  exact p

omit [Fintype D] in
theorem LabelMap.replay {j : F → J} {t : F → D}
    (a : LabelMap σ ν j t (m + 1) 1) (h : Supplies σ (σ.iid m) n r) :
    LabelMap σ ν j t n r := by
  obtain ⟨q,b⟩ := a.sampler
  exact h.labels b

end Rati.Condensation.TwoReader.Experiment
