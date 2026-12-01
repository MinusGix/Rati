/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Data.Finset.Basic

/-!
# Shared-Cloth Wire Systems & Belnap–Dunn Paraconsistent Semantics

This module formalizes the minimal structural substrate for logical-counterfactual games:

1. **§1 Belnap–Dunn Four-Valued Logic (`Four`)**:
   * Truth values `n` (undecided / severed), `t` (coherent true), `f` (coherent false), and
     `b` (localized contradiction / rupture).
   * Truth order `leTruth`, information/commitment order `leInfo`, and Belnap negation `neg`.
2. **§2 Shared-Cloth Systems (`ClothSystem W`)**:
   * A finite set of shared bindings/wires `W` and minimal inconsistent cores (`clashes`).
   * Canonical structural operations: `wire` (activate/cut in), `sever` (un-contract/decouple),
     and localized rupture (`InClash` / `evalWire`).
   * Core theorems: `isCoherent_of_subset` (severing preserves coherence),
     `not_activeClash_sever` (severing any wire in a clash resolves it),
     `evalWire_paraconsistent` (clashes elsewhere do not explode unrelated wires), and
     `isCoherent_iff_no_rupture`.
-/

namespace Rati.Counterfactual

/-! ### §1 Belnap–Dunn Four-Valued Bilattice -/

/-- Belnap–Dunn four-valued truth states for a wire or proposition:
* `n`: neither / undecided / severed (decoupled from the cloth),
* `t`: coherent true (active on a clash-free path),
* `f`: coherent false,
* `b`: both / localized contradiction (participating in an unresolved clash). -/
inductive Four : Type
  | n
  | t
  | f
  | b
deriving DecidableEq, Repr

namespace Four

/-- Whether a four-valued state is free of local contradiction (`≠ .b`). -/
def isConsistent : Four → Bool
  | .b => false
  | _ => true

/-- Whether a four-valued state is a localized contradiction (`= .b`). -/
def isRuptured : Four → Bool
  | .b => true
  | _ => false

/-- Whether a four-valued state is coherently decided (`.t` or `.f`). -/
def isDecided : Four → Bool
  | .t => true
  | .f => true
  | _ => false

/-- Belnap negation: swaps `.t` and `.f`, leaves `.n` and `.b` fixed. -/
def neg : Four → Four
  | .n => .n
  | .t => .f
  | .f => .t
  | .b => .b

/-- Truth order (`f ≤ₜ n, b ≤ₜ t`). -/
def leTruth : Four → Four → Prop
  | .f, _ => True
  | _, .t => True
  | x, y => x = y

/-- Information / commitment order (`n ≤ₖ t, f ≤ₖ b`). -/
def leInfo : Four → Four → Prop
  | .n, _ => True
  | _, .b => True
  | x, y => x = y

theorem neg_neg (x : Four) : x.neg.neg = x := by
  cases x <;> rfl

theorem leTruth_refl (x : Four) : x.leTruth x := by
  cases x <;> trivial

theorem leInfo_refl (x : Four) : x.leInfo x := by
  cases x <;> trivial

theorem leInfo_trans {x y z : Four} (hxy : x.leInfo y) (hyz : y.leInfo z) : x.leInfo z := by
  cases x <;> cases y <;> cases z <;> simp [leInfo] at hxy hyz ⊢

end Four

/-! ### §2 Shared-Cloth Constraint / Wire Systems -/

/-- A finite **shared-cloth system** over wire/binding identifiers `W`:
`clashes` lists the minimal inconsistent wire subsets (critical pairs / contradictions)
detectable by the bounded reference interpreter. -/
structure ClothSystem (W : Type*) [DecidableEq W] where
  /-- Minimal inconsistent subsets of wires that cannot simultaneously stay intact. -/
  clashes : Finset (Finset W)
  /-- Every clash involves at least one wire. -/
  nonempty_clashes : ∀ C ∈ clashes, C.Nonempty

namespace ClothSystem

variable {W : Type*} [DecidableEq W]

/-- Canonical primitive 1 (`Wire`): activate / connect wire `w` into the active cloth `S`. -/
def wire (w : W) (S : Finset W) : Finset W :=
  insert w S

/-- Canonical primitive 2 (`Sever`): decouple / un-contract wire `w` from the active cloth `S`. -/
def sever (w : W) (S : Finset W) : Finset W :=
  S.erase w

/-- A clash `C` is active in configuration `S` when `C ∈ sys.clashes` and all wires of `C`
remain intact in `S`. -/
def ActiveClash (sys : ClothSystem W) (S C : Finset W) : Prop :=
  C ∈ sys.clashes ∧ C ⊆ S

/-- A wire configuration `S` is **coherent** (a "true path") iff no clash is active in `S`. -/
def IsCoherent (sys : ClothSystem W) (S : Finset W) : Prop :=
  ∀ C ∈ sys.clashes, ¬ C ⊆ S

/-- Wire `w` is **in clash** (locally ruptured) in `S` iff it belongs to some active clash. -/
def InClash (sys : ClothSystem W) (S : Finset W) (w : W) : Prop :=
  ∃ C ∈ sys.clashes, C ⊆ S ∧ w ∈ C

instance decidableIsCoherent (sys : ClothSystem W) (S : Finset W) :
    Decidable (sys.IsCoherent S) := by
  unfold IsCoherent
  infer_instance

instance decidableInClash (sys : ClothSystem W) (S : Finset W) (w : W) :
    Decidable (sys.InClash S w) := by
  unfold InClash
  infer_instance

/-- **Paraconsistent wire evaluation**:
* Active wire participating in an unresolved clash `↦ .b` (local rupture),
* Active wire outside all active clashes `↦ .t` (coherent true path),
* Severed/inactive wire `↦ .n` (decoupled). -/
def evalWire (sys : ClothSystem W) (S : Finset W) (w : W) : Four :=
  if w ∈ S then
    if sys.InClash S w then .b else .t
  else .n

/-- **Monotonicity of Coherence under Severing**: dropping wires cannot create a new clash. -/
theorem isCoherent_of_subset (sys : ClothSystem W) {S' S : Finset W}
    (hsub : S' ⊆ S) (hcoh : sys.IsCoherent S) : sys.IsCoherent S' :=
  fun C hC hCS' => hcoh C hC (Finset.Subset.trans hCS' hsub)

/-- Severing a single wire preserves coherence. -/
theorem isCoherent_sever (sys : ClothSystem W) {S : Finset W} (w : W)
    (hcoh : sys.IsCoherent S) : sys.IsCoherent (sever w S) :=
  sys.isCoherent_of_subset (Finset.erase_subset w S) hcoh

/-- The empty cloth (everything severed) is always coherent. -/
theorem isCoherent_empty (sys : ClothSystem W) : sys.IsCoherent ∅ := by
  intro C hC hsub
  rcases sys.nonempty_clashes C hC with ⟨w, hw⟩
  exact Finset.notMem_empty w (hsub hw)

/-- **Clash Resolution by Severing**: severing any wire `w ∈ C` deactivates clash `C`. -/
theorem not_activeClash_sever (sys : ClothSystem W) (S : Finset W) {C : Finset W} {w : W}
    (hw : w ∈ C) : ¬ sys.ActiveClash (sever w S) C := by
  intro ⟨_, hsub⟩
  exact (Finset.mem_erase.mp (hsub hw)).1 rfl

/-- On a coherent configuration `S`, every intact wire evaluates to `.t`. -/
theorem evalWire_eq_t_of_coherent (sys : ClothSystem W) {S : Finset W} {w : W}
    (hcoh : sys.IsCoherent S) (hw : w ∈ S) :
    sys.evalWire S w = .t := by
  have hnot : ¬ sys.InClash S w := by
    rintro ⟨C, hC, hCS, _⟩
    exact hcoh C hC hCS
  simp [evalWire, hw, hnot]

/-- Every severed/inactive wire evaluates to `.n`. -/
theorem evalWire_eq_n_of_notMem (sys : ClothSystem W) {S : Finset W} {w : W}
    (hw : w ∉ S) : sys.evalWire S w = .n := by
  simp [evalWire, hw]

/-- **Paraconsistent Blast-Radius Containment**:
An active wire `w ∈ S` evaluates to `.t` whenever no active clash contains `w` —
even if `S` contains unresolved clashes elsewhere! -/
theorem evalWire_paraconsistent (sys : ClothSystem W) {S : Finset W} {w : W}
    (hw : w ∈ S) (hdisj : ∀ C ∈ sys.clashes, C ⊆ S → w ∉ C) :
    sys.evalWire S w = .t := by
  have hnot : ¬ sys.InClash S w := by
    rintro ⟨C, hC, hCS, hwC⟩
    exact hdisj C hC hCS hwC
  simp [evalWire, hw, hnot]

/-- A wire evaluates to `.b` iff it belongs to an active clash in `S`. -/
theorem evalWire_eq_b_iff (sys : ClothSystem W) (S : Finset W) (w : W) :
    sys.evalWire S w = .b ↔ sys.InClash S w := by
  constructor
  · intro h
    by_cases hw : w ∈ S
    · by_cases hc : sys.InClash S w
      · exact hc
      · simp [evalWire, hw, hc] at h
    · simp [evalWire, hw] at h
  · intro hc
    rcases hc with ⟨C, hC, hCS, hwC⟩
    have hw : w ∈ S := hCS hwC
    simp [evalWire, hw, show sys.InClash S w from ⟨C, hC, hCS, hwC⟩]

/-- **Coherence ↔ Rupture-Freedom**: a configuration is coherent iff no wire evaluates to `.b`. -/
theorem isCoherent_iff_no_rupture (sys : ClothSystem W) (S : Finset W) :
    sys.IsCoherent S ↔ ∀ w : W, sys.evalWire S w ≠ .b := by
  constructor
  · intro hcoh w hwb
    rcases (sys.evalWire_eq_b_iff S w).mp hwb with ⟨C, hC, hCS, _⟩
    exact hcoh C hC hCS
  · intro hno C hC hCS
    rcases sys.nonempty_clashes C hC with ⟨w, hwC⟩
    exact hno w ((sys.evalWire_eq_b_iff S w).mpr ⟨C, hC, hCS, hwC⟩)

end ClothSystem

end Rati.Counterfactual
