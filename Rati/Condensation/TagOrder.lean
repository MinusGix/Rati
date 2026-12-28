/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitClasses
import Rati.Condensation.BiasLearning

/-!
# A single value for the inspection order of a tag

Zero means even a single inspection is unavailable. A strictly
positive integer is the exact cutoff on all sufficiently long
words. Infinity means a positive fraction is possible.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Rati.Learning.Classification Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {x : ℝ} {r : ℕ}

open Classical in
def tagOrder (σ : Law E) (x : ℝ) : WithTop ℕ :=
  if h : ∃ r, x ∉ finiteBits σ r then ↑(Nat.find h) else ⊤

theorem tagOrder_zero :
    tagOrder σ x = 0 ↔ x ∉ finiteBits σ 0 := by
  classical
  unfold tagOrder
  split
  · rename_i h
    rw [Nat.cast_eq_zero,Nat.find_eq_iff]
    simp
  rename_i h
  exact iff_of_false (by simp) fun hx => h ⟨0,hx⟩

theorem tagOrder_succ :
    tagOrder σ x = ↑(r+1 : ℕ) ↔ x ∈ cutoffBits σ (r+1) := by
  classical
  rw [tagOrder,cutoffBits_iff]
  split
  · rename_i h
    rw [Nat.cast_inj,Nat.find_eq_iff]
    exact ⟨fun ⟨a,b⟩ => ⟨not_not.mp (b r (Nat.lt_succ_self _)),a⟩,
      fun ⟨a,b⟩ => ⟨b,fun _ hl => not_not.mpr (finiteBits_mono (Nat.le_of_lt_succ hl) a)⟩⟩
  rename_i h
  exact iff_of_false (WithTop.coe_lt_top _).ne' fun hx => h ⟨_,hx.2⟩

theorem tagOrder_top :
    tagOrder σ x = ⊤ ↔ x ∈ splitValues σ := by
  classical
  simp only [tagOrder,splitValues_iff_finite]
  split
  · rename_i h
    exact iff_of_false (WithTop.coe_lt_top _).ne fun ha => h.elim fun i hi => hi (ha i)
  rename_i h
  exact iff_of_true rfl fun i => not_not.mp fun hi => h ⟨i,hi⟩

theorem tagOrder_lt_iff (σ : Law E) (x : ℝ) (r : ℕ) :
    (r : WithTop ℕ) < tagOrder σ x ↔ x ∈ finiteBits σ r := by
  classical
  unfold tagOrder
  split
  · rename_i h
    rw [Nat.cast_lt]
    exact ⟨fun a => not_not.mp (Nat.find_min h a),fun a => lt_of_not_ge
      fun l => Nat.find_spec h (finiteBits_mono l a)⟩
  rename_i h
  exact iff_of_true (WithTop.coe_lt_top _) (not_not.mp fun hr => h ⟨r,hr⟩)

theorem tagOrder_fraction (hx : x ∈ Ioo (0 : ℝ) 1) :
    tagOrder σ x = ⊤ ↔ FreeFraction
      (ExactCode σ (fun _ => id) (withTag σ id (toss x hx))) := by
  rw [tagOrder_top,splitValues,mem_ofPred_eq,and_iff_right hx,recurring_tag_iff hx]

theorem tagOrder_dense (m : Mixed σ) {k : WithTop ℕ}
    (hk : tagOrder σ x = k) :
    DenseBiases {y | y ∈ Ioo (0 : ℝ) 1 ∧ tagOrder σ y = k} := by
  intro V ho hn
  induction k using WithTop.recTopCoe with
  | top =>
    obtain ⟨z,hz,h⟩ := splitValues_dense ⟨x,tagOrder_top.mp hk⟩ V ho hn
    exact ⟨z,hz,h.1,tagOrder_top.mpr h⟩
  | coe k =>
    cases k with
    | zero =>
      obtain ⟨z,⟨hz,ht⟩,h⟩ := (dense_off_countable (finiteBits_countable σ 0)).inter_open_nonempty
        _ (ho.inter isOpen_Ioo) hn
      exact ⟨z,hz,ht,tagOrder_zero.mpr h⟩
    | succ r =>
      obtain ⟨z,hz,h⟩ := cutoff_dense m ⟨x,tagOrder_succ.mp hk⟩ ho hn
      exact ⟨z,hz,(cutoffBits_iff.mp h).1.1,tagOrder_succ.mpr h⟩

end Rati.Condensation.TwoReader.Experiment
