/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreSelection

/-!
# Finitary implication and the obstruction to a finite basis

Every *single* weighted score implied by countably many others is
already implied by a finite subset. When the family itself has no
finite basis, arrange the witnesses as a matrix. The resulting set
of acceptable inputs is universal for the third Borel level.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Profile

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {f g x : ℕ → R} {w : ℕ → ℕ → R} {i j k m n : ℕ}
variable {u v : Bits} {F : ℕ → Finset ℕ}

private theorem late_rows (ok : u ∈ Rows) (i : ℕ) :
    ∃ N, ∀ n ≥ N, u n = true → i < n.unpair.1 := by
  have off (r : ℕ) : Quiet (tick r u) := (tick_iff r u).mpr (ok r)
  unfold Quiet at off
  choose K gone using off
  refine ⟨(range (i+1)).sup K, fun n late yes => ?_⟩
  by_contra! le
  have mem : n.unpair.1 ∈ range (i+1) := mem_range.mpr (Nat.lt_succ_of_le le)
  have quiet := gone n.unpair.1 (n+1) (((le_sup mem).trans late).trans (Nat.le_succ _))
  unfold Profile.tick at quiet
  simp [yes] at quiet

private theorem pays (h : Weights w) (ok : u ∈ Rows)
    (cheap : ∀ n, ∑ t ∈ F n, pool w n.unpair.1 t ≤ price R n) :
    PassAll w (mask R (expand F u)) := by
  intro i
  apply affordable fun _ => (h i _).1
  apply (price_cost (R := R)).of_eventually_le
  · intro j
    unfold charge
    split
    · exact sum_nonneg fun _ _ => (h i _).1
    exact le_rfl
  obtain ⟨N, late⟩ := late_rows ok i
  refine ⟨N, fun n le => ?_⟩
  unfold charge
  split
  next yes => exact (sum_le_sum fun _ _ => h.entry (late n le yes) _).trans (cheap _)
  exact (price_positive n).le

variable [Archimedean R]

/-- Repeating the target in several rows never increases the amount
of information required from the input. -/
theorem encode (h : Weights w) {y : ℕ → ℕ → R} (valid : Weights y)
    (miss : ∀ k, ¬ Controls (pool w k) (y k)) :
    ∃ e, Past e ∧ (∀ u ∈ Rows, PassAll w (mask R (e u))) ∧
      ∀ u g, Pass g (mask R (e u)) →
        ∃ N, ∀ n ≥ N, y n.unpair.1 = g → u n = false := by
  choose F after hit cheap using fun n : ℕ =>
    witness (h.nonneg _) (valid _) (miss n.unpair.1) (price_positive n) (n+1)
  refine ⟨expand F, early F, fun _ ok => pays h ok cheap, fun u g pass => ?_⟩
  obtain ⟨N, bound⟩ := eventually_small after pass
  refine ⟨N, fun n le eq => Bool.eq_false_iff.mpr fun yes => ?_⟩
  have large := hit n
  rw [eq] at large
  exact (bound n le yes).not_ge large

/-- Binary losses alone determine implication of arbitrary unit losses. -/
theorem binary_iff (h : Weights w) (valid : UnitRange g) :
    (∀ u, PassAll w (mask R u) → Pass g (mask R u)) ↔
      ∃ k, Controls (pool w k) g := by
  constructor
  · intro force
    by_contra! miss
    obtain ⟨e, _, good, law⟩ := encode h (y := fun _ => g) (fun _ => valid) miss
    let u : Bits := fun n => decide (n.unpair.2 = 0)
    have rows : u ∈ Rows := by
      intro i
      exact ⟨1, fun j le => by simp [u, Nat.ne_of_gt le]⟩
    obtain ⟨N, quiet⟩ := law u g (force _ (good u rows))
    simpa [u] using quiet (Nat.pair N 0) (Nat.left_le_pair ..) rfl
  rintro ⟨k, cover⟩ u ok
  exact cover.transfer valid (mask_unit _) ((pool_iff h (mask_unit _)).mpr fun i _ => ok i)

theorem implication_iff (h : Weights w) (valid : UnitRange g) :
    (∀ x, UnitRange x → PassAll w x → Pass g x) ↔ ∃ k, Controls (pool w k) g := by
  refine ⟨fun yes => (binary_iff h valid).mp fun _ => yes _ (mask_unit _), ?_⟩
  rintro ⟨k, cover⟩ x unit ok
  exact cover.transfer valid unit ((pool_iff h unit).mpr fun i _ => ok i)

/-- Without a finite basis every matrix of bits can be read through
the scores using only earlier bits to assign each loss. -/
theorem reduction (h : Weights w) (fail : ¬ Basis w) :
    ∃ e, Past e ∧ ∀ u, PassAll w (mask R (e u)) ↔ u ∈ Rows := by
  unfold Basis at fail
  push Not at fail
  choose test miss using fail
  obtain ⟨e, past, good, law⟩ := encode h (y := fun k => w (test k)) (fun k => h _) miss
  refine ⟨e, past, fun u => ⟨fun ok i => ?_, good u⟩⟩
  obtain ⟨N, quiet⟩ := law u _ (ok (test i))
  exact ⟨N, fun j le => quiet _ (le.trans (Nat.right_le_pair i j)) (by simp)⟩

end Score

end Rati.LogicalInduction.Compact
