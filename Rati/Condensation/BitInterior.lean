/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitWindow
import Mathlib.Tactic.NormNum

/-!
# Positive counts throughout the interior layers
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set Filter
variable {P : ℤ[X]}

/-- A nonzero label is represented in every mixed layer of every
sufficiently large cube. Either constant word can still have count zero. -/
def FullLayers (P : ℤ[X]) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k, 0 ≤ layer n k P ∧
    (P ≠ 0 → 0 < k → k < n → 0 < layer n k P)

theorem FullLayers.admissible (h : FullLayers P) : Admissible P :=
  eventually_atTop.mp (h.mono fun _ b k => (b k).1)

theorem FullLayers.zero : FullLayers 0 :=
  Eventually.of_forall fun n k => by simp [layer]

theorem full_of_positive (pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < aeval x P) : FullLayers P := by
  obtain ⟨N,b⟩ := positive_layers pos
  refine (eventually_ge_atTop N).mono fun n h k => ?_
  rcases le_or_gt k n with v|v
  · exact ⟨(b n h k v).le, fun _ _ _ => b n h k v⟩
  rw [layer_top v]
  exact ⟨le_rfl, fun _ _ l => (l.not_ge v.le).elim⟩

theorem full_cross (pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < aeval x P) :
    FullLayers (cross * P) := by
  have a := (of_positive pos).right.left
  obtain ⟨N,b⟩ := positive_layers pos
  filter_upwards [eventually_atTop.mpr a, eventually_ge_atTop (N + P.natDegree + 2)]
    with n h v k
  rw [cross,mul_assoc]
  refine ⟨h k, fun _ u l => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ i, n = i+2 := ⟨n-2, by omega⟩
  rw [layer_X_mul, layer_complement (by omega : P.natDegree ≤ n)]
  simp only [u.ne',ite_false]
  exact b n (by omega) _ (by omega)

/-- A small fallback mass with only simple endpoint zeros. -/
theorem small_cross (M : ℕ) :
    ∃ U : ℤ[X], (∀ t ∈ Icc (0 : ℝ) 1, 0 < aeval t U) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (M : ℝ) * aeval t (cross * U) < 1 := by
  obtain ⟨m,b⟩ := damp (A := C (M : ℤ) * cross) (B := 1 - cross) (fun t v e => by
    have u := (cross_le v).1.lt_of_ne (by
      intro h
      exact e (by rw [map_mul,← h, mul_zero]))
    rw [map_sub,map_one,abs_of_pos (sub_pos.mpr ((cross_le v).2.trans_lt (by norm_num)))]
    exact sub_lt_self _ u)
  refine ⟨(1 - cross)^m,fun t v => ?_, fun t v => ?_⟩
  · rw [map_pow,map_sub,map_one]
    exact pow_pos (sub_pos.mpr ((cross_le v).2.trans_lt (by norm_num))) _
  have g := (abs_lt.mp (b t v)).2
  rwa [mul_assoc,map_mul,aeval_C,map_natCast] at g

end Rati.Condensation.Law.BitPoly
