/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskThreshold
import Rati.LogicalInduction.EffectiveLoadBlocks

/-!
# Identical menus and different dependence

Every claim has exactly the same possible values, on every day,
in both models. Both allow the eventual true price in every cell.
With simultaneous failures a single market can satisfy each given
countable adaptive family. Isolating the failures gives one funded
static trader against every allowed market.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}


namespace Dependence

open Load (Cost)
open Load.Blocks (stream pay harmonic proofDate zero_iff)

def prices := Track.menus id (Track.threshold harmonic)

theorem model (many : Bool) : Model (stream many) pay where
  unit w _ := Load.Blocks.unit w
  live n := ⟨∅, Set.mem_iInter.mp (Load.Blocks.survives many).1 n⟩
  fades := fades_of_final (Load.Blocks.settles many)

theorem marginal (many : Bool) (n i : ℕ) (p : ℚ) :
    (∃ w ∈ (stream many).atDay n, pay w i = p) ↔
      p = 1 ∨ p = 0 ∧ n < proofDate i := by
  constructor
  · rintro ⟨w, live, rfl⟩
    by_cases fail : i ∈ w
    · have zero : pay w i = 0 := by simp [pay, fail]
      exact .inr ⟨zero, (zero_iff many n i).mp ⟨w, live, zero⟩⟩
    exact .inl (by simp [pay, fail])
  rintro (rfl | ⟨rfl, early⟩)
  · exact ⟨∅, Set.mem_iInter.mp (Load.Blocks.survives many).1 n,
      (Load.Blocks.survives many).2 i⟩
  exact (zero_iff many n i).mpr early

theorem same (n i : ℕ) (p : ℚ) :
    (∃ w ∈ (stream true).atDay n, pay w i = p) ↔
      ∃ w ∈ (stream false).atDay n, pay w i = p :=
  (marginal true n i p).trans (marginal false n i p).symm

theorem one : Fits (restrict prices) (fun _ _ => 1) :=
  fun _ _ => ⟨fun _ => .inl rfl, zero_le_one, le_rfl⟩

theorem harmonic_le (i : ℕ) : harmonic i ≤ 1 :=
  (div_le_one (by positivity)).mpr (by simp)

theorem valuation (many : Bool) :
    Admissible (stream many) pay prices ↔ Cost (stream many) pay harmonic :=
  Track.threshold_iff (q := id) (model many).ceiling (Load.Blocks.openDays many)
    Load.Blocks.harmonic_cost.1 harmonic_le

theorem together {C V : Type*} : Uniform.Selects C V (stream true) pay (restrict prices) :=
  Track.bounded_prices (q := id) (model true) (Load.Blocks.openDays true)
    Load.Blocks.harmonic_cost harmonic_le

theorem apart :
    ∃ q, Backed (stream false) pay q ∧ Forces (stream false) pay prices q :=
  obstruction (model false).ceiling.toLimits fun ok =>
    Load.Blocks.not_harmonic_cost_isolated ((valuation false).mp ok)

theorem joint_iff (many : Bool) : Joint (stream many) pay prices ↔ many = true := by
  rw [Risk.joint_iff (model many).ceiling, valuation]
  cases many
  · exact iff_of_false Load.Blocks.not_harmonic_cost_isolated (by decide)
  exact iff_of_true Load.Blocks.harmonic_cost rfl

end Dependence
end Risk

end Rati.LogicalInduction.Compact
