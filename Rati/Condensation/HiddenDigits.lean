/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ChoosingTables
import Rati.Condensation.ShortTables
import Rati.Condensation.RationalSupply

/-!
# Hidden uniform digits at any radix

An index with b digits costs a constant times b plus the inspection
order. This applies to the source itself or to any uniform branch.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open TwoReader.Experiment
variable {E D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool} {κ : Law D}
    {N : ℕ} [NeZero N] {b m n r : ℕ}

abbrev digits (N : ℕ) [NeZero N] (b : ℕ) := (uniformOn (Fin N)).iid b

def Hidden (μ : Law E) (N : ℕ) [NeZero N] :=
  ∃ L : ℕ, 0 < L ∧ ∀ b r : ℕ, 1 ≤ r →
    ∃ f : (Fin (L * (r + b)) → E) → Fin b → Fin N, IsolatedDraw μ (digits N b) r f

theorem hidden_of_rate (h : ∃ L : ℕ, 0 < L ∧ ∀ {n r : ℕ}, 1 ≤ r → L * r ≤ n →
    Supplies μ (uniformOn (Fin N)) n r) : Hidden μ N := by
  obtain ⟨L,l,u⟩ := h
  refine ⟨L,l,fun b r c => ?_⟩
  obtain ⟨f,e⟩ := u (show 1 ≤ r+b by omega) le_rfl
  have k : b ≤ L * (r+b) := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ l)
  exact ⟨_,(separate_of_pairs e (r := r) (s := b) le_rfl).first k le_rfl⟩

theorem uniform_den (N : ℕ) [NeZero N] :
    HasDenominator (N ^ 1) (uniformOn (Fin N)).p := by
  intro i
  have n : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  exact ⟨1,by rw [uniformOn_uniform.value,Fintype.card_fin,pow_one,Nat.cast_one,
    mul_inv_cancel₀ n.ne']⟩

theorem hidden_draw (h : μ.DrawsUniform N) : Hidden μ N :=
  hidden_of_rate (draw_supply_rate h (NeZero.pos N) (uniform_den N))

theorem hidden_uniform (N : ℕ) [NeZero N] : Hidden (uniformOn (Fin N)) N := by
  apply hidden_of_rate
  apply uniform_supply_rate (m := 1) uniformOn_uniform
  rw [Fintype.card_fin]
  exact uniform_den N

theorem Tables.digits_plan (h : Tables σ κ n r m N b) :
    ∃ f : Consensus.Input m → (Fin b → Fin N) → Fin n → D, Plan σ κ (digits N b) r r f :=
  h (uniformOn_uniform.iid b) (by simp)

end Rati.Condensation.Law.Marginal.Table
