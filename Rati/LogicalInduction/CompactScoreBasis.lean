/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreEntailment

/-!
# Exact complexity of an intersection of weighted scores

For a unit sequence of weights per score there are two possibilities.
A finite prefix controls every score, or the acceptable binary inputs
are universal for countable intersections of Fσ sets. In particular no
finite collection of locally observed profit ledgers can express the
second case, regardless of what worlds they use.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Profile

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {f g x : ℕ → R} {w : ℕ → ℕ → R} {i j k m n : ℕ}
variable {u v : Bits} {F : ℕ → Finset ℕ}

variable [Archimedean R]

def accepts (w : ℕ → ℕ → R) : Set Bits := {u | PassAll w (mask R u)}

theorem fsigma (unit : UnitRange f) : FSigma {u | Pass f (mask R u)} := by
  let cost (u : Bits) (n : ℕ) := ∑ i ∈ range n, f i * mask R u i
  refine ⟨fun k => {u | ∀ n, cost u n ≤ (k : R)}, fun k u miss => ?_, fun u => ?_⟩
  · obtain ⟨n, bad⟩ := not_forall.mp miss
    refine ⟨n, fun v eq good => bad ?_⟩
    have same : cost u n = cost v n := by
      apply sum_congr rfl
      intro i mem
      simp only [mask, eq i (mem_range.mp mem)]
    rw [same]
    exact good n
  constructor
  · rintro ⟨_, B, cap⟩
    obtain ⟨k, le⟩ := exists_nat_ge B
    exact ⟨k, fun n => (cap n).trans le⟩
  rintro ⟨k, yes⟩
  exact ⟨fun i => mul_nonneg (unit i).1 (mask_unit _ i).1, k, yes⟩

theorem piThree (h : Weights w) : PiThree (accepts w) :=
  ⟨fun i => {u | Pass (w i) (mask R u)}, fun i => fsigma (h i), fun _ => Iff.rfl⟩

theorem Basis.fsigma (h : Weights w) (yes : Basis w) : FSigma (accepts w) := by
  obtain ⟨k, cover⟩ := yes
  have eq : accepts w = {u | Pass (average w k) (mask R u)} :=
    Set.ext fun u => sufficient h cover (mask_unit u)
  rw [eq]
  exact Score.fsigma (h.average k)

theorem basis_of_compl (h : Weights w) (low : PiThree (accepts w)ᶜ) : Basis w := by
  by_contra fail
  obtain ⟨e, past, law⟩ := reduction h fail
  have eq : Rowsᶜ = {u | e u ∈ (accepts w)ᶜ} := Set.ext fun u => (law u).not.symm
  exact rows_strict (eq.symm ▸ low.pull past.read)

theorem basis_iff (h : Weights w) : Basis w ↔ FSigma (accepts w) :=
  ⟨Basis.fsigma h, fun low => basis_of_compl h low.compl⟩

theorem complete (h : Weights w) (no : ¬ Basis w) {S : Set Bits} (form : PiThree S) :
    ∃ f, Past f ∧ ∀ u, u ∈ S ↔ f u ∈ accepts w := by
  obtain ⟨e, ep, el⟩ := reduction h no
  obtain ⟨d, dp, dl⟩ := form.reduction
  refine ⟨fun u => e (d u), ?_, fun u => (dl u).trans (el (d u)).symm⟩
  exact fun _ _ _ same => ep fun _ lt => dp (same.mono lt.le)

theorem finite_basis {I W S : Type*} [Finite I] [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] [Archimedean S] {T : Table ℕ Bool I W S}
    (h : Weights w) (read : Pointwise T) (law : ∀ u, Safe T u ↔ u ∈ accepts w) :
    Basis w := by
  have eq : (accepts w)ᶜ = {u | ¬ Safe T u} := Set.ext fun u => (law u).not.symm
  exact basis_of_compl h (eq.symm ▸ Profile.finite read)

end Score

end Rati.LogicalInduction.Compact
