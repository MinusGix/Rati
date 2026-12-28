/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryAffinity

/-! # Ever crossing a boundary on a binary tree

One initial mass bounds the probability of crossing at any finite
time. This permits arbitrary stopping and no terminal horizon.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {D : (j : ℕ) → ProbDist (Row j) ℝ}
  {q : Weight} {E : Events} {k : ℕ} {c : ℝ}

theorem Coherent.superWeight (h : Coherent q) : SuperWeight q :=
  ⟨h.nonneg, fun _ _ => (h.split _ _).le⟩

theorem crossing_ever (hX : ∀ m, MeasurePreserving (history X m) P (D m).toPMF.toMeasure)
    (hp : Coherent (fun j a => D j a))
    (hq : SuperWeight q) (he : ∀ n, k ≤ n → ∀ a, E n a → D n a ≤ q n a) :
    P.real {ω | ∃ n, k ≤ n ∧ E n (history X n ω)} ≤ ∑ a, q k a := by
  let G := fun m => {ω | ∃ n ∈ Icc k m, E n (history X n ω)}
  have hm : Monotone G := by
    rintro m n h ω ⟨i, hi, hi'⟩
    exact ⟨i, ⟨hi.1, hi.2.trans h⟩, hi'⟩
  have hg : {ω | ∃ n, k ≤ n ∧ E n (history X n ω)} = ⋃ m, G m := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun ⟨n, hn, ha⟩ => ⟨n, n, ⟨hn, le_rfl⟩, ha⟩, fun ⟨_, n, hn, ha⟩ => ⟨n, hn.1, ha⟩⟩
  rw [hg]
  apply ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun a _ => hq.nonneg k a)
  refine le_of_tendsto (tendsto_measure_iUnion_atTop hm) ?_
  filter_upwards [eventually_ge_atTop k] with m hn
  change P (G m) ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (G m))]
  exact ENNReal.ofReal_le_ofReal (crossing_measure (E := E) (D := D) (hX m) hp hq hn
    (fun n h _ => he n h))

theorem crossing_ratio (hX : ∀ m, MeasurePreserving (history X m) P (D m).toPMF.toMeasure)
    (hp : Coherent (fun j a => D j a))
    (hq : SuperWeight q) (hc : 0 < c)
    (he : ∀ n a, E n a → D n a * c ≤ q n a) :
    P.real {ω | ∃ n, E n (history X n ω)} ≤ (∑ a, q 0 a) / c := by
  have hh := crossing_ever hX hp (hq.div hc) (k := 0) (E := E)
    (fun n _ a ha => (le_div_iff₀ hc).mpr (he n a ha))
  simpa only [Nat.zero_le, true_and, Finset.sum_div] using hh

end Rati.SLT.BinaryEvidence
