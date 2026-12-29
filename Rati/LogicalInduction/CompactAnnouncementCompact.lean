/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementProjection

/-!
# Finite covers of the possible continuation values

The nonwinning outputs of a bid have all live marks between
zero and one. They lie in a fixed finite-dimensional space.
Finite tests distinguish them to any desired precision, even
for unbounded claims and unbounded price sets.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

variable {F : Finset Φ} {T : Finset World}

theorem differences (r : Φ → ℚ) (a b : Gamble Φ ℚ) :
    value (a - b) r = value a r - value b r := by
  rw [sub_eq_add_neg, value_add, ← neg_one_smul ℚ b, value_scale, neg_one_mul, sub_eq_add_neg]

theorem supported_sub (ha : a.2.support ⊆ F) (hb : b.2.support ⊆ F) :
    (a - b).2.support ⊆ F := by
  classical
  apply Finsupp.support_subset_iff.mpr
  intro i miss
  simp only [Prod.snd_sub, Finsupp.sub_apply, Finsupp.notMem_support_iff.mp
    (fun hi => miss (ha hi)), Finsupp.notMem_support_iff.mp (fun hi => miss (hb hi)),
    sub_zero]

/-- Test a bound on the samples, then transfer a one-sided
inequality from the samples to all live marks. -/
theorem testing (s : Set World) (eval : World → Φ → ℚ) (F : Finset Φ)
    (nn : 0 ≤ K) (pos : 0 < d) :
    ∃ T : Finset World, (∀ w ∈ T, w ∈ s) ∧
      ∀ b : Gamble Φ ℚ, b.2.support ⊆ F → b.2 ∈ bounded s eval →
        (∀ w ∈ T, |value b (eval w)| ≤ K) →
        ∀ w ∈ s, ∃ v ∈ T, |value b (eval w) - value b (eval v)| ≤ d := by
  by_cases live : s.Nonempty
  · exact sample_marks eval live F nn pos
  exact ⟨∅, by simp, fun _ _ _ _ w hw => (live ⟨w, hw⟩).elim⟩

/-- Realize each occupied finite cell by an actual input. -/
theorem representatives {U : Type*} (A : Set U) (f : World → U → ℚ) (T : Finset World)
    (bounded : ∀ v ∈ T, Limited A (f v)) (pos : 0 < d) :
    ∃ S : Finset U, (∀ y ∈ S, y ∈ A) ∧
      ∀ x ∈ A, ∃ y ∈ S, ∀ v ∈ T, |f v x - f v y| ≤ d := by
  classical
  by_cases live : A.Nonempty
  case neg => exact ⟨∅, by simp, fun x hx => (live ⟨x, hx⟩).elim⟩
  choose N cell close using fun v : T => (bounded v v.property).code pos
  let : Nonempty A := live.to_subtype
  let key (x : A) := fun v : T => cell v x.val
  let pick (c) := Function.invFun key c
  refine ⟨univ.image (fun c => (pick c).val), ?_, fun x hx => ?_⟩
  · intro y hy
    obtain ⟨c, _, rfl⟩ := mem_image.mp hy
    exact (pick c).property
  let u : A := ⟨x, hx⟩
  have eq : key (pick (key u)) = key u := Function.apply_invFun_apply
  exact ⟨_, mem_image.mpr ⟨key u, mem_univ _, rfl⟩, fun v hv =>
    close ⟨v, hv⟩ x hx _ (pick _).property (congrFun eq.symm ⟨v, hv⟩)⟩

theorem stock (bid : Bid Φ L) (a : Gamble Φ ℚ) :
    ∃ F : Finset Φ, ∀ p c, (next a p (L p) + (c, 0)).2.support ⊆ F := by
  classical
  obtain ⟨U, sub⟩ := bid.finite
  refine ⟨a.2.support ∪ U, fun p c => ?_⟩
  simp only [Prod.snd_add, next, trade, add_zero]
  exact Finsupp.support_add.trans (union_subset_union (Subset.refl _) (sub p))

theorem reserve (sol : Solvent W eval n a) (nn : 0 ≤ c) :
    Solvent W eval n (a + (c, 0)) := by
  intro w hw
  rw [value_add, value_cash]
  exact add_nonneg (sol w hw) nn

theorem next_cash (p : Φ → ℚ) (q : Portfolio Φ ℚ) (a : Gamble Φ ℚ) (c : ℚ) :
    next (a + (c, 0)) p q = next a p q + (c, 0) := add_right_comm ..

end Announcement

end Rati.LogicalInduction.Compact
