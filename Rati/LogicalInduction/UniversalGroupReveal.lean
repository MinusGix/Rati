/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupRevealWorlds

/-!
# Seeing finite prefixes of the labels does not suffice

An individual evidence stream admits a decoder whenever every label
occurs finitely often. Still no local rule succeeds on every such stream,
even when it may read the target directly and look arbitrarily far
ahead in the labels.

Assign a label to each coordinate using just its price and its index.
Small vanishing targets then have finite label classes and remain safe
throughout the revelations. Substituting these labels into a proposed
rule would give a local learner on unrestricted codes.
-/

namespace Rati.LogicalInduction.Universal.Groups.Reveal

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {p q : ℕ → R} {L : (ℕ → ℕ) → (ℕ → R) → Market ℕ R}

/-- Both prefix lengths may depend on the labeling, the price vector,
and the date. Neither length is required to be bounded by the date. -/
def Local (L : (ℕ → ℕ) → (ℕ → R) → Market ℕ R) : Prop :=
  ∀ b p i, ∃ m n, ∀ c q, (∀ j < m, b j = c j) → (∀ j < n, p j = q j) →
    L b p i = L c q i

/-- Safety and accuracy on every safe static target in every stream
in this family that has a decoder. -/
def Learns (L : (ℕ → ℕ) → (ℕ → R) → Market ℕ R) : Prop :=
  ∀ b, FiniteFibers b → ∀ p,
    IsLogicalInductorStream (worlds R b) eval Set.univ (fun _ => p) →
    IsLogicalInductorStream (worlds R b) eval Set.univ (L b p) ∧
      Approaches (worlds R b) eval (fun _ => p) (L b p)

/-- The largest affordable label up to the coordinate index. The
index cutoff also gives a label to a zero quote. -/
def bins (p : ℕ → R) (j : ℕ) : ℕ :=
  ((range (j + 1)).filter fun t => |p j| ≤ Blind.weight R t).sup id

omit [IsStrictOrderedRing R] in
theorem bins_congr {j : ℕ} (same : p j = q j) : bins p j = bins q j := by
  simp only [bins, same]

omit [IsStrictOrderedRing R] in
theorem local_bins (loc : Local L) : Groups.Local (fun p => L (bins p) p) := by
  intro p i
  obtain ⟨m, n, agree⟩ := loc (bins p) p i
  exact ⟨max m n, fun q same => agree _ _
    (fun j hj => bins_congr (same j (hj.trans_le (le_max_left ..))))
    (fun j hj => same j (hj.trans_le (le_max_right ..)))⟩

omit [IsStrictOrderedRing R] in
theorem bins_bound (small : ∀ j, |p j| ≤ 1 / 2) (j : ℕ) :
    |p j| ≤ Blind.weight R (bins p j) := by
  have nonempty : ((range (j + 1)).filter fun t => |p j| ≤ Blind.weight R t).Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), by simpa [Blind.weight] using small j⟩⟩
  obtain ⟨t, mem, eq⟩ := sup_mem_of_nonempty (f := id) nonempty
  rw [bins, ← eq]
  exact (mem_filter.mp mem).2

theorem bins_finite (vanish : ∀ ε : R, 0 < ε → ∃ m, ∀ j ≥ m, |p j| ≤ ε) :
    FiniteFibers (bins p) := by
  intro a
  obtain ⟨m, small⟩ := vanish _ (Blind.positive (a + 1))
  refine ⟨max m (a + 1), fun j eq => ?_⟩
  by_contra! late
  obtain ⟨mj, aj⟩ := max_le_iff.mp late
  have high : a + 1 ≤ bins p j :=
    le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le aj), small j mj⟩)
  omega

/-- The permanent worlds suffice to underwrite the target. The extra
worlds on each finite date preserve symmetry and boundedness. -/
theorem safe_bins (small : ∀ j, |p j| ≤ 1 / 2)
    (vanish : ∀ ε : R, 0 < ε → ∃ m, ∀ j ≥ m, |p j| ≤ ε) :
    IsLogicalInductorStream (worlds R (bins p)) eval Set.univ (fun _ => p) :=
  li_of_eventually_centered (N := 0) (K := 5) (fun j => ⟨1, fun _ hw => hw.1 j⟩)
    (fun i _ => Blind.center_on (kept _ i) ((boxes R _).symm i)
      (bins_finite vanish) (bins_bound small))

variable [Archimedean R]

/-- A small vanishing price vector defeats the rule on a stream
that has its own decoder. Each label is a function of the single
corresponding quote and the coordinate index. -/
theorem counterexample (loc : Local L) :
    ∃ p : ℕ → R, (∀ j, |p j| ≤ 1 / 2) ∧
      (∀ ε : R, 0 < ε → ∃ m, ∀ j ≥ m, |p j| ≤ ε) ∧
      FiniteFibers (bins p) ∧ HasDecoder (worlds R (bins p)) ∧
      IsLogicalInductorStream (worlds R (bins p)) eval Set.univ (fun _ => p) ∧
      ¬ (IsLogicalInductorStream (worlds R (bins p)) eval Set.univ (L (bins p) p) ∧
        Approaches (worlds R (bins p)) eval (fun _ => p) (L (bins p) p)) := by
  obtain ⟨x, bad⟩ := code_failure (local_bins loc)
  have small := Coding.price_small (R := R) x
  have vanish := Coding.price_vanishes (R := R) x
  have finite := bins_finite vanish
  refine ⟨Coding.price R x, small, vanish, finite, has_decoder finite,
    safe_bins small vanish, fun success => bad ?_⟩
  exact enlarge (live R _) (sub_univ _) (Coding.safe (fun _ => Set.mem_univ _) x)
    success.1 success.2

/-- No local learner works uniformly even over the streams where a
known labeling permits decoding from a single noisy reading per day. -/
theorem no_learner (loc : Local L) : ¬ Learns L := by
  obtain ⟨p, _, _, finite, _, safe, bad⟩ := counterexample loc
  exact fun learn => bad (learn _ finite p safe)

end Rati.LogicalInduction.Universal.Groups.Reveal
