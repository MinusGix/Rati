/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.ProvabilityAlgebra

/-!
# Resource-Bounded Provability & Critch-Style Bounded Cooperation

This module explores **graded / resource-bounded provability algebras**
(`BoundedProvabilityAlgebra`), where `□⟨n⟩ a` models provability of `a` within resource bound `n`,
motivated by Andrew Critch's *Parametric Bounded Löb's Theorem and Robust Cooperation of Bounded
Agents* (2016).

## Main definitions & results

* `BoundedProvabilityAlgebra`: A `HeytingAlgebra` with a family `boxN : ℕ → α → α` (`□⟨n⟩`)
  and a proof-verification overhead `verif : ℕ → ℕ` satisfying bounded `Σ₁`-completeness
  (`boxN_verif : □⟨n⟩ a ≤ □⟨verif n⟩ (□⟨n⟩ a)`).
* `boundedFairBot_le_opp`: Without using unbounded Löb's axiom, if `a = □⟨N⟩ (a ⇨ b)` and
  `b = □⟨M⟩ (b ⇨ a)` with `verif N ≤ M`, then `a ≤ b`.
* `boundedFairBot_mutual_coop`: Consequently, under `verif N ≤ M`, both bounded FairBots
  cooperate (`a = ⊤ ∧ b = ⊤`).
* `GradedNatKripke`: A concrete strictly-graded `BoundedProvabilityAlgebra` on `NatKripke`
  where `□⟨b⟩ s` caps Kripke height at `b` for non-top `s`.

## Mathematical Note (Link to Logical Induction)

In any quotiented algebraic semantics (like a Lindenbaum `HeytingAlgebra`), provably equivalent
propositions are *equal* (`a ≤ b` implies `a ⇨ b = ⊤`), so any operator `□⟨N⟩ : α → α` with
`□⟨N⟩ ⊤ = ⊤` collapses syntactic proof length of `a ⇨ b` to `0` once `a ≤ b` is established.
Capturing genuine *intensional* proof-length barriers (where `φ` and `⊤` remain distinct at
finite compute budgets) requires moving either to unquotiented syntax or to **Logical Induction**,
where logically equivalent sentences can carry distinct market prices at finite steps `t`.
-/

namespace Rati.Modal

/-- A Heyting algebra equipped with a resource-graded provability family `□⟨n⟩` and a
verification-overhead function `verif : ℕ → ℕ` (bounded `Σ₁`-completeness). -/
class BoundedProvabilityAlgebra (α : Type*) extends HeytingAlgebra α where
  /-- Resource-bounded provability `□⟨n⟩ a`. -/
  boxN : ℕ → α → α
  /-- Overhead for verifying a proof of bound `n` inside the proof system. -/
  verif : ℕ → ℕ
  /-- Necessitation at every bound. -/
  boxN_top (n : ℕ) : boxN n ⊤ = ⊤
  /-- Increasing the resource bound only increases provability. -/
  boxN_mono_bound {m n : ℕ} (h : m ≤ n) (a : α) : boxN m a ≤ boxN n a
  /-- Provability distributes over conjunction at each bound. -/
  boxN_inf (n : ℕ) (a b : α) : boxN n (a ⊓ b) = boxN n a ⊓ boxN n b
  /-- Bounded `Σ₁`-completeness: an `n`-bounded proof can be verified within bound `verif n`. -/
  boxN_verif (n : ℕ) (a : α) : boxN n a ≤ boxN (verif n) (boxN n a)

namespace BoundedProvabilityAlgebra

scoped[BoundedProvability] notation:75 "□⟨" n "⟩ " a:75 =>
  Rati.Modal.BoundedProvabilityAlgebra.boxN n a

open scoped BoundedProvability

variable {α : Type*} [Rati.Modal.BoundedProvabilityAlgebra α]

/-- `□⟨n⟩` is monotone in its proposition argument. -/
theorem boxN_mono (n : ℕ) : Monotone (boxN (α := α) n) := by
  intro a b hab
  have h : □⟨n⟩ a = □⟨n⟩ a ⊓ □⟨n⟩ b := by
    rw [← boxN_inf, inf_eq_left.mpr hab]
  exact h.le.trans inf_le_right

/-- Bounded Axiom K at each bound `n`. -/
theorem boxN_himp (n : ℕ) (a b : α) : □⟨n⟩ (a ⇨ b) ≤ □⟨n⟩ a ⇨ □⟨n⟩ b := by
  rw [le_himp_iff, ← boxN_inf]
  exact boxN_mono n himp_inf_le

/-- Every unbounded `ProvabilityAlgebra` induces a constant-bound `BoundedProvabilityAlgebra`
with `verif = id`. -/
@[instance_reducible]
def ofProvabilityAlgebra (β : Type*) [ProvabilityAlgebra β] : BoundedProvabilityAlgebra β where
  toHeytingAlgebra := inferInstance
  boxN _ a := ProvabilityAlgebra.box a
  verif := id
  boxN_top _ := ProvabilityAlgebra.box_top
  boxN_mono_bound _ _ := le_rfl
  boxN_inf _ := ProvabilityAlgebra.box_inf
  boxN_verif _ a := ProvabilityAlgebra.box_box a

/-! ### Critch-Style Bounded FairBot Cooperation -/

/-- A resource-bounded `FairBot` searching for proofs within bound `N`. -/
def IsBoundedFairBot {Agent : Type*} (coop : Agent → Agent → α) (N : ℕ) (A : Agent) : Prop :=
  ∀ B, coop A B = □⟨N⟩ (coop A B ⇨ coop B A)

/-- **Critch's Asymmetric Bound Implication (No Unbounded Löb Needed)**:
If `A` is a `BoundedFairBot` at bound `N`, `B` is a `BoundedFairBot` at bound `M`, and `B`'s
budget suffices to verify `A`'s proofs (`verif N ≤ M`), then `coop A B ≤ coop B A`. -/
theorem boundedFairBot_le_opp {Agent : Type*} {coop : Agent → Agent → α} {N M : ℕ} {A B : Agent}
    (hA : IsBoundedFairBot coop N A) (hB : IsBoundedFairBot coop M B)
    (hbound : verif (α := α) N ≤ M) :
    coop A B ≤ coop B A := by
  calc
    coop A B = □⟨N⟩ (coop A B ⇨ coop B A) := hA B
    _ ≤ □⟨verif (α := α) N⟩ (□⟨N⟩ (coop A B ⇨ coop B A)) := boxN_verif N _
    _ = □⟨verif (α := α) N⟩ (coop A B) := by rw [← hA B]
    _ ≤ □⟨verif (α := α) N⟩ (coop B A ⇨ coop A B) :=
      boxN_mono _ (le_himp_iff.mpr inf_le_left)
    _ ≤ □⟨M⟩ (coop B A ⇨ coop A B) := boxN_mono_bound hbound _
    _ = coop B A := (hB A).symm

/-- **Bounded Mutual Cooperation**: Under the verification bound `verif N ≤ M`, both bounded
FairBots cooperate (`coop A B = ⊤ ∧ coop B A = ⊤`). -/
theorem boundedFairBot_mutual_coop {Agent : Type*} {coop : Agent → Agent → α}
    {N M : ℕ} {A B : Agent}
    (hA : IsBoundedFairBot coop N A) (hB : IsBoundedFairBot coop M B)
    (hbound : verif (α := α) N ≤ M) :
    coop A B = ⊤ ∧ coop B A = ⊤ := by
  have hle : coop A B ≤ coop B A := boundedFairBot_le_opp hA hB hbound
  have hAB : coop A B = ⊤ := by
    rw [hA B, himp_eq_top_iff.mpr hle, boxN_top]
  have hBA : coop B A = ⊤ := eq_top_iff.mpr (hAB ▸ hle)
  exact ⟨hAB, hBA⟩

end BoundedProvabilityAlgebra

/-! ### Concrete Strictly-Graded Model on `NatKripke` -/

/-- A strictly-graded `BoundedProvabilityAlgebra` on `NatKripke`, capping Kripke height at `b`
for every non-`⊤` proposition. -/
noncomputable instance : BoundedProvabilityAlgebra NatKripke where
  boxN b a :=
    letI := Classical.propDecidable
    if a = ⊤ then ⊤ else ⟨{n | n ≤ b ∧ ∀ m < n, m ∈ a.toSet}⟩
  verif := id
  boxN_top b := by simp
  boxN_mono_bound {m n} hmn a := by
    classical
    by_cases ha : a = ⊤
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      intro k ⟨hkm, hall⟩
      exact ⟨hkm.trans hmn, hall⟩
  boxN_inf b a c := by
    classical
    by_cases ha : a = ⊤ <;> by_cases hc : c = ⊤
    · simp [ha, hc]
    · simp [ha, hc]
    · simp [ha, hc]
    · have hac : a ⊓ c ≠ ⊤ := fun h => ha (inf_eq_top_iff.mp h).1
      simp only [ha, hc, hac, ↓reduceIte]
      ext k
      change (k ≤ b ∧ ∀ m < k, m ∈ a.toSet ∩ c.toSet) ↔
        (k ≤ b ∧ ∀ m < k, m ∈ a.toSet) ∧ (k ≤ b ∧ ∀ m < k, m ∈ c.toSet)
      exact ⟨fun ⟨hkb, h⟩ => ⟨⟨hkb, fun m hm => (h m hm).1⟩, ⟨hkb, fun m hm => (h m hm).2⟩⟩,
        fun ⟨⟨hkb, h1⟩, ⟨_, h2⟩⟩ => ⟨hkb, fun m hm => ⟨h1 m hm, h2 m hm⟩⟩⟩
  boxN_verif b a := by
    classical
    by_cases ha : a = ⊤
    · simp [ha]
    · simp only [ha, ↓reduceIte, id_eq]
      by_cases hbox : (⟨{n | n ≤ b ∧ ∀ m < n, m ∈ a.toSet}⟩ : NatKripke) = ⊤
      · simp [hbox]
      · simp only [hbox, ↓reduceIte]
        intro k ⟨hkb, hall⟩
        refine ⟨hkb, fun m hmk => ⟨(Nat.le_of_lt hmk).trans hkb, fun j hjm => ?_⟩⟩
        exact hall j (hjm.trans hmk)

end Rati.Modal
