/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameStableProfiles
import Rati.LogicalInduction.CompactGameEndpoints
import Rati.LogicalInduction.CompactAnnouncementUnitProfiles

/-!
# Who moves first on the unit cube?

Announcement orders admit any subunit stake. When the market
must post the price first, the smallest attainable depth bounds
that stake. In languages with simultaneous peaks, even traders
with no extra reports force a finite set of live profiles.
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

open Announcement (box box_cap box_credit)

variable {s : Set World} {t : Finset (Φ → ℚ)}

theorem mean_box (unit : ∀ w ∈ s, eval w ∈ box Φ)
    (eq : eval '' s = ↑t) : uniform t ∈ box Φ := by
  have all r (hr : r ∈ t) : r ∈ box Φ := by
    obtain ⟨w, hw, rfl⟩ := eq.symm.subset hr
    exact unit w hw
  intro j
  rcases t.eq_empty_or_nonempty with rfl | live
  · simp [uniform]
  have pos : 0 < (t.card : ℚ) := by exact_mod_cast card_pos.mpr live
  refine ⟨div_nonneg (sum_nonneg fun p hp => (all p hp j).1) pos.le, ?_⟩
  rw [uniform, div_le_one pos]
  simpa using sum_le_sum (s := t) (fun p hp => (all p hp j).2)

theorem finite_center (unit : ∀ w ∈ s, eval w ∈ box Φ)
    (finite : (eval '' s).Finite) :
    ∃ p ∈ box Φ, ∃ K, Universal.Centered s eval p K := by
  classical
  have eq := finite.coe_toFinset.symm
  exact ⟨_, mean_box unit eq, _, uniform_centered eq⟩

theorem finite_tail (unit : ∀ w ∈ W.atDay 0, eval w ∈ box Φ)
    (finite : ∃ i, (eval '' W.atDay i).Finite) :
    ∃ p ∈ box Φ, IsLogicalInductorStream W eval Set.univ (fun _ => p) := by
  obtain ⟨t, N, st⟩ := (finite_iff_stable W eval).mp finite
  have good n w (hw : w ∈ W.atDay n) := unit w (W.anti (Nat.zero_le n) hw)
  exact ⟨uniform t, mean_box (good N) (st N le_rfl), Universal.constant_iff.mpr
    ⟨fun n => box_cap (good n), N, (t.card : ℚ) - 1, fun n le => uniform_centered (st n le)⟩⟩

theorem unit_iff (unit : ∀ w ∈ W.atDay 0, eval w ∈ box Φ)
    (pack : ∀ i, Packs (eval '' W.atDay i)) :
    Causal W eval (fun _ => box Φ) ↔ ∃ i, (eval '' W.atDay i).Finite := by
  rw [causal_exact]
  refine ⟨fun ok => ok.finite pack, fun finite => ?_⟩
  obtain ⟨_, fit, safe⟩ := finite_tail unit finite
  exact constant_viable fit safe

theorem reports_iff [Countable Φ] {I X : Type*} (R : Reports Φ I X)
    (unit : ∀ w ∈ W.atDay 0, eval w ∈ box Φ)
    (pack : ∀ i, Packs (eval '' W.atDay i)) :
    R.Joint W eval (fun _ => box Φ) ↔ ∃ i, (eval '' W.atDay i).Finite := by
  rw [Reports.joint_iff]
  refine ⟨fun ok => ok.finite pack, fun finite => ?_⟩
  obtain ⟨_, fit, safe⟩ := finite_tail unit finite
  exact constant_viable (R.include_rows fit) safe

theorem separates [Countable Φ] (unit : ∀ w ∈ W.atDay 0, eval w ∈ box Φ)
    (pack : ∀ i, Packs (eval '' W.atDay i))
    (many : ∀ i, (eval '' W.atDay i).Infinite) :
    Panel.Joint W eval (fun _ => box Φ) ∧
      ∃ z, Legal (Reports.plain Φ).view z ∧ Funded W eval z ∧
        Defeats W eval (fun _ => box Φ) z := by
  constructor
  · exact Announcement.Translation.joint_credit_iff.mpr ⟨0, 1/2,
      box_credit unit 0 (by norm_num) (by norm_num)⟩
  apply Reports.defeat_iff.mpr
  intro ok
  obtain ⟨i, few⟩ := ok.finite pack
  exact many i few

theorem unit_threshold (unit : ∀ w ∈ s, eval w ∈ box Φ)
    (live : s.Nonempty) (eq : eval '' s = ↑t) (pack : Packs (eval '' s)) (pos : 0 < c) :
    (¬ Wins (.const s) eval (fun _ => box Φ) n (c, 0)) ↔ c * t.card ≤ 1 := by
  rw [stationary_credit pos, ← le_inv_mul_iff₀ pos, mul_one]
  constructor
  · rintro ⟨p, _, centered⟩
    have le := (optimal_depth eq live pack).mp ⟨p, centered⟩
    linarith only [le]
  intro le
  refine ⟨uniform t, mean_box unit eq, fun q safe w hw => ?_⟩
  exact (uniform_centered eq q safe w hw).trans (by linarith only [le])

end Game

end Rati.LogicalInduction.Compact
