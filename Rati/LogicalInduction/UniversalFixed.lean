/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPacking
import Rati.LogicalInduction.UniversalMarks

/-!
# Constant replacement over complete fields

When every bounded cut has a price, the finite tests supply exact common
quotes. The number of claims is unrestricted. A safe path then always has
a safe constant replacement, even for unbounded payoffs on shrinking sets
with no world surviving forever. All statements are for a given full
stream of evidence.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

variable {m : ℕ} {D K : R} {p : Φ → R}

theorem Centered.finiteUpside {s : Set World} (h : Centered s eval p K) :
    FiniteUpside s eval Set.univ := by
  intro q _ b low
  exact ⟨(K+1) * (value p q - b) + b, fun w hw =>
    sub_le_iff_le_add.mp (centered_floor_iff.mp h q b low w hw)⟩

/-- A fixed price is safe exactly when it is a common center on a tail
and no earlier date admits unlimited upside with finite downside. -/
theorem constant_iff [Archimedean R] :
    IsLogicalInductorStream W eval Set.univ (fun _ => p) ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
        ∃ m K, ∀ n ≥ m, Centered (W.atDay n) eval p K := by
  rw [unrestricted_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨a, k, _, h⟩, _⟩
    exact ⟨a, k, h⟩
  rintro ⟨a, k, h⟩
  refine ⟨⟨a, max 1 k, le_max_left .., fun n hn q risk w hw =>
    (h n hn q risk w hw).trans (le_max_right ..)⟩, 0, 0, ?_⟩
  intro n _ _ H _
  simp [tick]

theorem common_iff_ticket (pos : 0 < D) :
    (∀ n ≥ m, Centered (W.atDay n) eval p (D - 1)) ↔
    ∀ t : Ticket W eval m, t.demand D ≤ value p t.shares := by
  constructor
  · intro h t
    apply (t.demand_le pos).mpr
    have r := centered_floor_iff.mp (h t.day t.late)
      t.shares t.floor t.valid t.winner t.possible
    rwa [sub_add_cancel] at r
  intro h n hn
  rw [centered_floor_iff, sub_add_cancel]
  intro q b low w hw
  let t : Ticket W eval m := ⟨n, hn, q, b, low, w, hw⟩
  exact (t.demand_le pos).mp (h t)

theorem balanced_of_common (pos : 0 < D)
    (h : ∀ n ≥ m, Centered (W.atDay n) eval p (D - 1)) : Balanced W eval m D :=
  balanced_of_finite_quotes fun _ => ⟨p, fun t _ => (common_iff_ticket pos).mp h t⟩

variable (lub : HasSuprema R)
include lub

/-- Every ticket is a two-sided direction in the common system of cuts.
Only these directions need exact prices. -/
theorem Balanced.fixed (h : Balanced W eval m D) (pos : 0 < D)
    (localCap : ∀ n ≥ m, FiniteUpside (W.atDay n) eval Set.univ) :
    ∃ p : Φ → R, ∀ n ≥ m, Centered (W.atDay n) eval p (D - 1) := by
  obtain ⟨C, ok, complete, cover⟩ := h.decide
  obtain ⟨p, quote⟩ := ok.price
  refine ⟨p, (common_iff_ticket pos).mpr fun t => ?_⟩
  obtain ⟨B, cap⟩ := localCap _ t.late _ trivial _ t.valid
  have hi : (-t.shares, -B) ∈ C :=
    cover.valid ok pos t.late ⟨_, t.possible⟩ _ _ fun w hw => by
      rw [value_neg]
      exact neg_le_neg (cap w hw)
  obtain ⟨a, mark⟩ := ok.has_mark complete lub (cover t) hi
  rw [quote _ _ mark]
  exact mark.le ok (cover t)

/-- Exact duality at a fixed start date and constant. -/
theorem common_iff_balanced (pos : 0 < D) :
    (∃ p, ∀ n ≥ m, Centered (W.atDay n) eval p (D - 1)) ↔
    (∀ n ≥ m, FiniteUpside (W.atDay n) eval Set.univ) ∧ Balanced W eval m D :=
  ⟨fun ⟨_, h⟩ => ⟨fun _ hn => (h _ hn).finiteUpside, balanced_of_common pos h⟩,
    fun h => h.2.fixed lub pos h.1⟩

/-- Exact fixed-price existence with arbitrary claim cardinality. -/
theorem fixed_exists_iff [Archimedean R] :
    (∃ p, IsLogicalInductorStream W eval Set.univ (fun _ => p)) ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
        ∃ m : ℕ, ∃ D : R, 1 ≤ D ∧ Balanced W eval m D := by
  refine ⟨fun ⟨_, safe⟩ => ⟨(unrestricted_iff.mp safe).1, packing_of_li safe⟩, ?_⟩
  rintro ⟨cap, m, D, one, test⟩
  obtain ⟨p, h⟩ := test.fixed lub (zero_lt_one.trans_le one) (fun i _ => cap i)
  exact ⟨p, constant_iff.mpr ⟨cap, m, D-1, h⟩⟩

/-- A safe market can be replaced by a constant one. Neither finite
evidence nor convergence to a surviving world is required. -/
theorem constant_replacement [Archimedean R] :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      ∃ p, IsLogicalInductorStream W eval Set.univ (fun _ => p) := by
  refine ⟨?_, fun ⟨p, safe⟩ => ⟨fun _ => p, safe⟩⟩
  rintro ⟨P, safe⟩
  exact (fixed_exists_iff lub).mpr ⟨(unrestricted_iff.mp safe).1, packing_of_li safe⟩

end Rati.LogicalInduction.Universal
