/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSingleSearch

/-!
# Computing the finest partition without synchronized search

For each starting state compute the local block, the period of its
observation class, and the period after removing the block. One graph
pass then suffices. Compare with the alternative search on pairs.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors Embedded.Plant.Compute

variable {X O A : Type} [Fintype X] [DecidableEq X] [DecidableEq O] (E : EditAction X A)
  (alphabet : List A) (all : ∀ a, a ∈ alphabet) (sense : X → O) (D : Finset X)

structure Report (D : Finset X) where
  group : Finset D
  period : ℕ
  residual : ℕ

def inspect (sep : Finset (X × X)) (x : D) : Report D :=
  let S := classStarts D sep x
  let pool := E.projectWords alphabet S
  let G := E.singleBlock D sep x pool
  let U := S \ G.image Subtype.val
  ⟨G, E.measure alphabet S pool, E.measure alphabet U pool⟩

/-- Add the edges where the two single-block deletions lose a common
clock factor. Each report is computed before testing the edges. -/
def clockEdges :=
  let s := E.distinguish alphabet sense
  let info := tabulate (E.inspect alphabet D s)
  Finset.univ.filter fun p : D × D =>
    let i := info.read p.1
    let j := info.read p.2
    p.2 ∈ i.group ∨ (p.1.val, p.2.val) ∈ s ∧
      ¬ Nat.gcd i.period j.period ∣ Nat.lcm i.residual j.residual

def clockBlocks := Saturate.connectedPairs (E.clockEdges alphabet sense D)

variable [Nonempty A] (h : E.Restorable ↑D)
include all h

theorem inspect_spec (x : D) :
    let r := E.inspect alphabet D (E.distinguish alphabet sense) x
    (r.group : Set D) = E.localBlock sense ↑D x ∧
      r.period = E.pace sense ↑D x ∧ r.residual = E.residualPeriod sense ↑D x := by
  let s := E.distinguish alphabet sense
  let S := classStarts D s x
  let pool := E.projectWords alphabet S
  let G := E.singleBlock D s x pool
  let U := S \ G.image Subtype.val
  have group : (G : Set D) = E.localBlock sense ↑D x :=
    Set.ext (E.mem_singleBlock alphabet all sense D x)
  have eq : (S : Set X) = E.cell sense ↑D x.val := E.classStarts_eq alphabet all sense D x
  have remain : (U : Set X) = E.piece sense ↑D (E.localBlock sense ↑D x)ᶜ x := by
    ext z
    change z ∈ S \ G.image Subtype.val ↔ _
    rw [Finset.mem_sdiff, ← Finset.mem_coe, eq, ← group]
    constructor
    · rintro ⟨⟨zd, same⟩, ne⟩
      exact ⟨⟨z, zd⟩, ⟨same, fun g => ne (Finset.mem_image.mpr ⟨⟨z, zd⟩, g, rfl⟩)⟩, rfl⟩
    · rintro ⟨i, ⟨same, outside⟩, rfl⟩
      refine ⟨⟨i.property, same⟩, fun hit => ?_⟩
      obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hit
      exact outside ((Subtype.ext e : j = i) ▸ hj)
  have ready : E.Restorable ↑S := eq.symm ▸ h.cell sense x.val
  have sub : U ⊆ S := Finset.sdiff_subset
  refine ⟨group, ?_, ?_⟩
  · exact (E.project_period alphabet all S S (Finset.Subset.refl _) ready).trans
      (congrArg E.period eq)
  · exact (E.project_period alphabet all S U sub (ready.restrict (Finset.coe_subset.mpr sub))).trans
      (congrArg E.period remain)

theorem mem_clockEdges (x y : D) :
    (x, y) ∈ E.clockEdges alphabet sense D ↔
      y ∈ E.localBlock sense ↑D x ∨ E.timeLink sense ↑D x y := by
  obtain ⟨g, a, b⟩ := E.inspect_spec alphabet all sense D h x
  obtain ⟨_, c, d⟩ := E.inspect_spec alphabet all sense D h y
  have sep : (x.val, y.val) ∈ E.distinguish alphabet sense ↔ ¬ E.indist sense x.val y.val := by
    rw [← E.indist_iff alphabet all]
    simp
  simp only [clockEdges, tabulate_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    timeLink, a, b, c, d, sep, ← g, Finset.mem_coe]

theorem mem_clockBlocks (i j : D) :
    (i, j) ∈ E.clockBlocks alphabet sense D ↔ j ∈ block (E.results sense ↑D) i :=
  (Saturate.mem_connectedPairs _ _ (E.mem_clockEdges alphabet all sense D h) i j).trans
    (h.block_iff_links sense i j).symm

/-- The two certified algorithms compute the same partition. -/
theorem clockBlocks_eq :
    E.clockBlocks alphabet sense D = E.resultBlocks alphabet sense D := by
  ext ⟨i, j⟩
  rw [E.mem_clockBlocks alphabet all sense D h,
    E.mem_resultBlocks alphabet all sense D ((E.canRestore_iff alphabet all D).mpr h)]

end Rati.Physics.EditAction
