/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The submodular inequality behind approximate correspondence

Think of a lattice of *sets of variable names*. The meet is literal overlap.
A Shannon interpretation still needs monotonicity, submodularity and the
observation bounds at leaves. This proof works for any rank with those laws.
-/

@[expose] public section

namespace Rati.Condensation

variable {L B : Type} [Lattice L]

/-- An abstract entropy profile. No normalization is needed. -/
structure Rank (L : Type) [Lattice L] where
  H : L → ℝ
  mono : Monotone H
  submod : ∀ a b, H (a ⊔ b) + H (a ⊓ b) ≤ H a + H b

namespace Rank

variable (r : Rank L)

noncomputable def residual (s a : L) := r.H (s ⊔ a) - r.H a

/-- For joint Shannon entropy this is conditional mutual information given the overlap. -/
noncomputable def gap (a b : L) := r.H a + r.H b - r.H (a ⊔ b) - r.H (a ⊓ b)

theorem gap_nonneg (a b : L) : 0 ≤ r.gap a b := by
  unfold gap
  linarith [r.submod a b]

/-- Exact slack in the two-view bound, on a distributive lattice. -/
theorem slack {D : Type} [DistribLattice D] (h : Rank D) (s a b : D) :
    h.residual s a + h.residual s b + h.gap a b - h.residual s (a ⊓ b) =
      h.residual s (a ⊔ b) + h.gap (s ⊔ a) (s ⊔ b) := by
  unfold residual gap
  rw [← sup_inf_left, sup_sup_sup_comm, sup_idem]
  ring

/-- The inequality needs no distributivity. -/
theorem merge (s a b : L) :
    r.residual s (a ⊓ b) ≤ r.residual s a + r.residual s b + r.gap a b := by
  have h₁ : s ⊔ (a ⊓ b) ≤ (s ⊔ a) ⊓ (s ⊔ b) :=
    le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _)
  have h₂ : a ⊔ b ≤ (s ⊔ a) ⊔ (s ⊔ b) := sup_le_sup le_sup_right le_sup_right
  unfold residual gap
  linarith [r.mono h₁, r.mono h₂, r.submod (s ⊔ a) (s ⊔ b)]

/-- A modular cost q on the contributing slots gives a potential for
the gap. Only the particular pair of labels needs to satisfy modularity. -/
theorem gap_eq_defects (q : L → ℝ) (a b : L)
    (modular : q (a ⊔ b) + q (a ⊓ b) = q a + q b) :
    r.gap a b = (q (a ⊔ b) - r.H (a ⊔ b)) + (q (a ⊓ b) - r.H (a ⊓ b)) -
      (q a - r.H a) - (q b - r.H b) := by
  unfold gap
  linarith

end Rank

/-- Inductive trees have finitely many nodes and at least one leaf. -/
inductive Tree (B : Type) where
  | leaf (b : B)
  | fork (left right : Tree B)

namespace Tree

def root (label : B → L) : Tree B → L
  | .leaf b => label b
  | .fork l r => l.root label ⊓ r.root label

/-- Repeated leaves and repeated merges are charged with multiplicity. -/
noncomputable def cost (h : Rank L) (label : B → L) (err : B → ℝ) : Tree B → ℝ
  | .leaf b => err b
  | .fork l r => l.cost h label err + r.cost h label err + h.gap (l.root label) (r.root label)

/-- Abstract form of Eisenstat (6.14), allowing arbitrary targets and leaf budgets. -/
theorem bound (h : Rank L) (s : L) (label : B → L) (err : B → ℝ)
    (leaf_le : ∀ b, h.residual s (label b) ≤ err b) (t : Tree B) :
    h.residual s (t.root label) ≤ t.cost h label err := by
  induction t with
  | leaf b => exact leaf_le b
  | fork l r ihl ihr =>
    exact (h.merge s (l.root label) (r.root label)).trans
      (add_le_add_left (add_le_add ihl ihr) _)

/-- Sum over occurrences of leaves. -/
noncomputable def leafSum (f : B → ℝ) : Tree B → ℝ
  | .leaf b => f b
  | .fork l r => l.leafSum f + r.leafSum f

def merges : Tree B → ℕ
  | .leaf _ => 0
  | .fork l r => l.merges + r.merges + 1

/-- Subtract the score defect at each node. Internal corrections cancel,
so a common bound on union defects suffices regardless of tree shape. -/
theorem adjusted (h : Rank L) (s : L) (label : B → L) (err : B → ℝ)
    (score : L → ℝ) (D : ℝ)
    (leaf_le : ∀ b, h.residual s (label b) ≤ err b)
    (modular : ∀ a b, score (a ⊔ b) + score (a ⊓ b) = score a + score b)
    (cap : ∀ l r : Tree B, score (l.root label ⊔ r.root label) -
      h.H (l.root label ⊔ r.root label) ≤ D) (t : Tree B) :
    h.residual s (t.root label) - (score (t.root label) - h.H (t.root label)) ≤
      t.leafSum (fun b => err b - (score (label b) - h.H (label b))) + t.merges * D := by
  induction t with
  | leaf b =>
    simp only [root, leafSum, merges, Nat.cast_zero, zero_mul, add_zero]
    linarith [leaf_le b]
  | fork l r ihl ihr =>
    have step := h.merge s (l.root label) (r.root label)
    rw [h.gap_eq_defects score _ _ (modular _ _)] at step
    simp only [root, leafSum, merges, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [cap l r]

def leaves : Tree B → Set B
  | .leaf b => {b}
  | .fork l r => l.leaves ∪ r.leaves

/-- A latent survives at the root exactly when it touches every witness block. -/
theorem polar {I : Type} (t : Tree (Set I)) (C : Set I) :
    C ∈ t.root (fun B => {S : Set I | (B ∩ S).Nonempty}) ↔
      ∀ B ∈ t.leaves, (B ∩ C).Nonempty := by
  induction t with
  | leaf b => simp [root, leaves]
  | fork l r ihl ihr =>
    simp only [root, Set.mem_inter_iff, ihl, ihr, leaves, Set.mem_union]
    exact ⟨fun ⟨hl, hr⟩ B h => h.elim (hl B) (hr B),
      fun h => ⟨fun B hb => h B (.inl hb), fun B hb => h B (.inr hb)⟩⟩

end Tree

end Rati.Condensation
