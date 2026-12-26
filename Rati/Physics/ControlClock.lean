/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlCellPeriod
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Synchronizing a finite family of local clocks

An elementary form of the generalized Chinese remainder theorem for
positive periods. It is used to combine local state interventions.
-/

@[expose] public section

namespace Rati.Physics.EditAction

theorem clock_distribute {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have u := Nat.lcm_pos ha hb
  have l := Nat.gcd_pos_of_pos_right a hc
  have r := Nat.gcd_pos_of_pos_right b hc
  apply Nat.eq_of_factorization_eq' (Nat.gcd_pos_of_pos_right _ hc).ne' (Nat.lcm_pos l r).ne'
  rw [Nat.factorization_gcd u.ne' hc.ne', Nat.factorization_lcm l.ne' r.ne',
    Nat.factorization_lcm ha.ne' hb.ne', Nat.factorization_gcd ha.ne' hc.ne',
    Nat.factorization_gcd hb.ne' hc.ne']
  ext i
  exact inf_sup_right (a.factorization i) (b.factorization i) (c.factorization i)

/-- Pairwise compatible phases have one common clock. No pairwise
coprimality of the periods is assumed. -/
theorem common_clock {I : Type} [Finite I] (p t : I → ℕ) (pos : ∀ i, 0 < p i)
    (coherent : ∀ i j, t i ≡ t j [MOD Nat.gcd (p i) (p j)]) :
    ∃ n, ∀ i, n ≡ t i [MOD p i] := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ U : Finset I, ∃ n m, 0 < m ∧ (∀ i ∈ U, p i ∣ m ∧ n ≡ t i [MOD p i]) ∧
      ∀ j, n ≡ t j [MOD Nat.gcd m (p j)] by
    obtain ⟨n, _, _, h, _⟩ := this Finset.univ
    exact ⟨n, fun i => (h i (Finset.mem_univ _)).2⟩
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp [Nat.ModEq, Nat.mod_one]⟩
  | @insert i U _ ih =>
    obtain ⟨n, m, hm, h, ok⟩ := ih
    obtain ⟨z, one, two⟩ := Nat.chineseRemainder' (ok i)
    refine ⟨z, Nat.lcm m (p i), Nat.lcm_pos hm (pos i), ?_, fun j => ?_⟩
    · intro j mem
      rcases Finset.mem_insert.mp mem with rfl | old
      · exact ⟨Nat.dvd_lcm_right .., two⟩
      obtain ⟨dvd, eq⟩ := h j old
      exact ⟨dvd.trans (Nat.dvd_lcm_left ..), (one.of_dvd dvd).trans eq⟩
    · rw [clock_distribute hm (pos i) (pos j)]
      exact Nat.mod_lcm ((one.of_dvd (Nat.gcd_dvd_left ..)).trans (ok j))
        ((two.of_dvd (Nat.gcd_dvd_left ..)).trans (coherent i j))

end Rati.Physics.EditAction
