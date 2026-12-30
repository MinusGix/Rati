/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameKnown

/-!
# The numerical test for a known payoff row

Continuous expression orders require arbitrary precision on each
finite set of coordinates. The same equivalence holds for families
of adaptive policies with unrestricted access to the past.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

variable {z u : Strategy Φ} {mode : View Φ} {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

open Filter

def numeric (A : Set (Φ → ℚ)) : Set (Φ → ℚ) :=
  {p | ∀ F : Finset Φ, ∀ ε : ℚ, 0 < ε → ∃ r ∈ A, ∀ j ∈ F, |p j - r j| ≤ ε}

theorem hull_subset_numeric : hull A ⊆ numeric A := by
  intro r hit F ε pos
  obtain ⟨p, fit, agree⟩ := hit F
  exact ⟨p, fit, fun i hi => by rw [agree i hi, sub_self, abs_zero]; exact pos.le⟩

namespace Known

theorem test_of_numeric (near : p ∈ numeric A) {ε : ℚ} (pos : 0 < ε) :
    Panel.Test Set.univ (pay p) p A ε := by
  classical
  intro F
  let size (q : Portfolio Φ ℚ) := ∑ j ∈ q.support, |q j|
  have nn (q) : 0 ≤ size q := sum_nonneg (fun _ _ => abs_nonneg _)
  let M := (∑ q ∈ F, size q) + 1
  have big : 0 < M := add_pos_of_nonneg_of_pos (sum_nonneg fun q _ => nn q) one_pos
  let δ := ε / M
  have dp := div_pos pos big
  obtain ⟨r, fit, approx⟩ := near (F.biUnion Finsupp.support) _ dp
  refine ⟨r, fit, fun q hq _ => ?_⟩
  have le : size q ≤ M := (single_le_sum (fun k _ => nn k) hq).trans
    (le_add_of_nonneg_right zero_le_one)
  rw [← Universal.value_sub_left, Universal.value, Finsupp.sum]
  calc
    _ ≤ ∑ j ∈ q.support, |q j| * δ := sum_le_sum fun j hj => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (approx _ (mem_biUnion.mpr ⟨q, hq, hj⟩)) (abs_nonneg _)
    _ = size q * δ := (sum_mul ..).symm
    _ ≤ M * δ := mul_le_mul_of_nonneg_right le dp.le
    _ = ε := mul_div_cancel₀ _ big.ne'

theorem numeric_of_test {c : ℚ} (h : Panel.Test Set.univ (pay p) p A c) :
    p ∈ numeric A := by
  intro F ε pos
  obtain ⟨u, fit, trials⟩ := h.filter
  let d := ε / (|c| + 1)
  have dp : 0 < d := by unfold d; positivity
  have le : c * d ≤ ε := by
    refine (mul_le_mul_of_nonneg_right
      ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) dp.le).trans ?_
    exact (mul_div_cancel₀ _ (by positivity : |c| + 1 ≠ 0)).le
  have all : ∀ᶠ (r : Φ → ℚ) in u, ∀ j ∈ F, |p j - r j| ≤ ε := by
    apply (eventually_all_finset F).mpr
    intro j _
    have narrow : Universal.Spread Set.univ (pay p) (Finsupp.single j 1) d :=
      fun _ _ _ _ => by simpa [pay] using dp.le
    refine (trials.price dp narrow).mono fun r hr => ?_
    simpa only [Universal.value_single, one_mul, abs_sub_comm] using hr.trans le
  exact (fit.and all).exists

theorem numeric_iff : Panel.Joint worlds (pay p) D ↔
    (∀ n, (D n).Nonempty) ∧ ∀ᶠ n in atTop, p ∈ numeric (D n) := by
  have box : ∃ t, Panel.Bounded (worlds.atDay t) (pay p) :=
    ⟨0, fun j => ⟨|p j|, fun _ _ => le_rfl⟩⟩
  have step : Universal.Contracts worlds (pay p) :=
    ⟨0, 0, fun _ _ _ _ _ _ _ _ => by norm_num [pay]⟩
  rw [Panel.joint_iff box (fun _ => ⟨(), trivial⟩) step (safe p)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨m, e, _, pass⟩
    exact eventually_atTop.mpr ⟨m, fun i le => numeric_of_test (pass i le)⟩
  intro h
  obtain ⟨m, tail⟩ := eventually_atTop.mp h
  exact ⟨m, _, Universal.half_cost, fun i le => test_of_numeric (tail i le) (by positivity)⟩

end Known

end Game

end Rati.LogicalInduction.Compact
