/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveMajority

/-!
# What the remaining rows of a public transcript have to pay
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S T : Type} [Fintype I] [Fintype J] [Finite S]
  {x : Axis I} {y : Axis J} {s : I × J → S} {u : I → Bool} {v : J → Bool}
  {g : J → T} {r : ℝ} (n : Noise)

/-- Charge each surviving row for any statistic it can read.
A uniform floor costs exactly the floor times the mass of survivors. -/
theorem Reads.floor (m : Reads s u g) (a : width x u ≤ 1)
    (low : ∀ i, r ≤ (conditional n y i).H g) :
    (1-width x u / 2)*r ≤ Axis.cost n x y s := by
  have h := account n x y (s := s) (u := u) le_rfl a (fun _ => r) (fun _ => 0)
    (fun i k => (low _).trans (Law.H_mono _ (m i k))) (fun _ _ => Law.H_nonneg _ _)
    le_rfl (β := r) (γ := 0) (fun _ => le_rfl) (fun _ => le_rfl)
  linarith only [h,cost_fst n x y s]

theorem Reads.popular [Finite T] (m : Reads s u g) (a : width x u ≤ 1)
    (cheap : Axis.cost n x y s < (1 - width x u / 2) * binEntropy n.p) :
    ∃ z, 1 / 2 < y.marginal.mass g z := by
  by_contra! low
  let _ := Fintype.ofFinite T
  apply cheap.not_ge (m.floor n a ?_)
  intro i
  rw [row_eq]
  exact row_floor n y g low i

theorem Reads.neutral (m : Reads s u v) (a : width x u ≤ 1)
    (h : ∀ i, rate y v i = r) :
    (1-width x u / 2) * binEntropy r ≤ Axis.cost n x y s := by
  apply m.floor n a
  intro i
  rw [Law.H_binary,mass_true,Local.chance,h,h,show mix n.p r r = r by unfold mix; ring]

/-- With no exits on the other side, a Boolean statistic is paid in full. -/
theorem Reads.first (m : Reads s u v) (a : width x u = 0) :
    Local.single n.p (rate y v false) (rate y v true) ≤ Axis.cost n x y s := by
  let k := fun i => (conditional n y i).H v
  have h := account n x y (s := s) (u := u) le_rfl (a.trans_le zero_le_one) k (fun _ => 0)
    (fun i b => Law.H_mono _ (m i b)) (fun _ _ => Law.H_nonneg _ _)
    le_rfl (β := 0) (γ := 0) (fun _ => Law.H_nonneg _ _)
    (fun _ => add_le_add (Law.H_nonneg _ _) le_rfl)
  simp only [a,sub_zero,zero_mul,one_mul,add_zero,k,Law.H_binary,mass_true] at h
  exact (div_le_iff₀' zero_lt_two).mpr (h.trans
    (mul_le_mul_of_nonneg_left (cost_fst n x y s) zero_le_two))

end Rati.Condensation.NoisyParity.Masks.Interactive
