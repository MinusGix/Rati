/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelMissing
import Rati.Condensation.ParityParallelReproduce

/-!
# Comparing uniform laws by divisibility and one price
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  {μ : Law U} {ν : Law V} {σ : Law W} {τ : Law Z} {n : Noise} {q : ℝ} {d e k l : ℕ}

/-- The unit fraction detects divisibility by itself. -/
theorem grid_unit (hd : 0 < d) (h : EventGrid σ e) :
    Weak.HasEvent σ (1 / d) ↔ d ∣ e := by
  have he := h.1
  constructor
  · intro k
    obtain ⟨j,_,eq⟩ := (h.2 _).mp k
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm] at eq
    exact ⟨j,by exact_mod_cast eq⟩
  rintro ⟨j,rfl⟩
  have hj : 0 < j := Nat.pos_of_ne_zero fun p => by simp [p] at he
  refine (h.2 _).mpr ⟨j,by simpa using Nat.mul_le_mul_right j (show 1 ≤ d from hd),?_⟩
  push_cast
  field_simp

/-- All event sizes on one grid occur on another precisely when
the first denominator divides the second. -/
theorem grid_supplies (g : EventGrid μ d) (h : EventGrid σ e) :
    Supplies μ σ ↔ d ∣ e := by
  have hd := g.1
  have he := h.1
  constructor
  · intro a
    exact (grid_unit hd h).mp (a _ (by simpa using g.covers 1 hd))
  rintro ⟨j,rfl⟩ q event
  obtain ⟨i,hi,rfl⟩ := (g.2 _).mp event
  have hj : 0 < j := Nat.pos_of_ne_zero fun p => by simp [p] at he
  refine (h.2 _).mpr ⟨i*j,Nat.mul_le_mul_right j hi,?_⟩
  push_cast
  field_simp

/-- At fixed noise there is just one exception to divisibility.
When even the smallest mark is too expensive, no positive event
on the original grid is required. -/
theorem grid_visible (g : EventGrid μ d) (h : EventGrid σ e) :
    (∀ q, Visible n μ q → Weak.HasEvent σ q) ↔
      d ∣ e ∨ binEntropy n.p ≤ side n.p (1 / d) := by
  have hd := g.1
  constructor
  · intro a
    refine or_iff_not_imp_right.mpr fun no => ?_
    exact (grid_unit hd h).mp (a (1/d) ⟨by simpa using g.covers 1 hd,lt_of_not_ge no⟩)
  rintro (dv|high) q a
  · exact (grid_supplies g h).mpr dv _ a.1
  obtain ⟨i,_,rfl⟩ := (g.2 _).mp a.1
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · simpa using Weak.HasEvent.empty σ
  have upper := before_end n (by positivity : 0 ≤ (1 : ℝ) / d) a.unit.2
    (le_min (a.2.le.trans high) a.2.le)
  have lower : (1 : ℝ) / d ≤ i / (d : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ i from pos)) (by positivity)
  exact ((a.2.trans_le high).ne (congrArg _ (upper.antisymm lower))).elim

theorem grid_order (a : EventGrid μ d) (b : EventGrid ν e) (c : EventGrid σ k)
    (f : EventGrid τ l) :
    Reproduces n μ ν σ τ ↔
      (d ∣ k ∨ binEntropy n.p ≤ side n.p (1 / d)) ∧
      (e ∣ l ∨ binEntropy n.p ≤ side n.p (1 / e)) := by
  rw [visible_iff,grid_visible a c,grid_visible b f]

theorem grid_order_all (a : EventGrid μ d) (b : EventGrid ν e) (c : EventGrid σ k)
    (f : EventGrid τ l) :
    (∀ n, Reproduces n μ ν σ τ) ↔ d ∣ k ∧ e ∣ l := by
  rw [all_iff,grid_supplies a c,grid_supplies b f]

end Rati.Condensation.NoisyParity.Masks.Parallel
