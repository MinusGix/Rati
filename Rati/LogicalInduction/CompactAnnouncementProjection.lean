/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncement
import Rati.LogicalInduction.CompactAnnouncementSampling

/-!
# Projecting orders onto the bounded payoff directions

There is no bound on individual claims or candidate prices.
The local upside condition implies that every solvent position
has bounded value. A switch between solvent positions therefore
already lies in the subspace of bounded orders. Project onto
that subspace before sampling.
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

def bounded (s : Set World) (eval : World → Φ → ℚ) : Submodule ℚ (Portfolio Φ ℚ) where
  carrier := {q | Limited s (fun w => Universal.value (eval w) q)}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Universal.value_zero]; exact Limited.const _ _
  add_mem' := by
    intro q r left right
    simp only [Set.mem_ofPred_eq, Universal.value_add] at *
    exact Limited.add left right
  smul_mem' := by
    intro x q ok
    simp only [Set.mem_ofPred_eq, Universal.value_smul] at *
    exact Limited.scale ok x

theorem bounded_iff {q : Portfolio Φ ℚ} : q ∈ bounded s eval ↔
    Limited s (fun w => Universal.value (eval w) q) := Iff.rfl

noncomputable def project (s : Set World) (eval : World → Φ → ℚ) :
    Portfolio Φ ℚ →ₗ[ℚ] Portfolio Φ ℚ :=
  (bounded s eval).subtype.comp (bounded s eval).subtype.leftInverse

theorem projected (q : Portfolio Φ ℚ) : project s eval q ∈ bounded s eval :=
  ((bounded s eval).subtype.leftInverse q).property

theorem fixed {q : Portfolio Φ ℚ} (h : q ∈ bounded s eval) : project s eval q = q := by
  let V := bounded s eval
  exact congrArg V.subtype (LinearMap.leftInverse_apply_of_inj V.ker_subtype ⟨q, h⟩)

theorem bounded_of_solvent (cap : FiniteUpside (W.atDay n) eval Set.univ)
    (ok : Solvent W eval n a) : a.2 ∈ bounded (W.atDay n) eval := by
  have low (w) (hw : w ∈ W.atDay n) : -a.1 ≤ Universal.value (eval w) a.2 :=
    neg_le_iff_add_nonneg'.mpr (ok w hw)
  obtain ⟨K, hi⟩ := cap _ trivial _ low
  refine bounded_iff.mpr ⟨|K| + |a.1|, by positivity, fun w hw => abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (neg_le_neg ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))).trans
      (low w hw)
  exact (hi w hw).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))

theorem trade_fixed {q : Portfolio Φ ℚ} (cap : FiniteUpside (W.atDay n) eval Set.univ)
    (ok : Solvent W eval n a) (out : Solvent W eval n (next a p q)) :
    project (W.atDay n) eval q = q := by
  have full := bounded_of_solvent cap out
  simp only [next, Prod.snd_add, trade] at full
  apply fixed
  simpa only [add_sub_cancel_left] using
    (bounded (W.atDay n) eval).sub_mem full (bounded_of_solvent cap ok)

theorem expand (F : Finset Φ) {q : Portfolio Φ ℚ} (small : q.support ⊆ F)
    (A : Portfolio Φ ℚ →ₗ[ℚ] Portfolio Φ ℚ) (r : Φ → ℚ) :
    Universal.value r (A q) =
      ∑ i ∈ F, q i * Universal.value r (A (Finsupp.single i 1)) := by
  have eq : ∑ i ∈ F, q i • Finsupp.single i (1 : ℚ) = q := by
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [← Finsupp.sum_of_support_subset q small (fun i c => Finsupp.single i c)
      (fun _ _ => Finsupp.single_zero _)]
    simp
  conv_lhs => rw [← eq, map_sum]
  simp only [map_smul, Universal.value_finset_sum, Universal.value_smul]

/-- The same samples work for every bounded combination on the
specified support, including arbitrary changes in cash. -/
theorem sample_marks (eval : World → Φ → ℚ) (live : s.Nonempty) (F : Finset Φ)
    (nn : 0 ≤ K) (pos : 0 < ε) :
    ∃ T : Finset World, (∀ w ∈ T, w ∈ s) ∧
      ∀ b : Gamble Φ ℚ, b.2.support ⊆ F → b.2 ∈ bounded s eval →
        (∀ w ∈ T, |value b (eval w)| ≤ K) →
        ∀ w ∈ s, ∃ y ∈ T, |value b (eval w) - value b (eval y)| ≤ ε := by
  classical
  let S := insert none (F.image (@some Φ))
  let v : Option Φ → World → ℚ
    | none => fun _ => 1
    | some i => fun w => Universal.value (eval w) (project s eval (Finsupp.single i 1))
  have bound : ∀ i ∈ S, Limited s (v i) := by
    rintro (_ | i) _
    · exact Limited.const _ _
    exact bounded_iff.mp (projected _)
  obtain ⟨T, inside, close⟩ := sample live S v bound nn pos
  refine ⟨T, inside, fun b small good test => ?_⟩
  let x : Option Φ → ℚ
    | none => b.1
    | some i => b.2 i
  have eq (w) : mix S v x w = value b (eval w) := by
    unfold mix S
    rw [sum_insert (by simp), sum_image (fun i _ j _ h => Option.some.inj h)]
    simp only [x, v, mul_one]
    rw [← expand F small, fixed good]
    rfl
  simpa only [eq] using close x (fun w hw => by rw [eq]; exact test w hw)

theorem sample_orders (live : s.Nonempty) (old : a.2 ∈ bounded s eval)
    (ok : Bid Φ L) (cap : ∀ p, L p ∈ bounded s eval) (nn : 0 ≤ K) (pos : 0 < ε) :
    ∃ T : Finset World, (∀ w ∈ T, w ∈ s) ∧
      ∀ p d, (∀ w ∈ T, |d * value (next a p (L p)) (eval w)| ≤ K) →
      ∀ w ∈ s, ∃ y ∈ T,
        |d * value (next a p (L p)) (eval w) - d * value (next a p (L p)) (eval y)| ≤ ε := by
  classical
  obtain ⟨F, sub⟩ := ok.finite
  obtain ⟨T, inside, test⟩ := sample_marks eval live (a.2.support ∪ F) nn pos
  refine ⟨T, inside, fun p d => ?_⟩
  have small : (d • next a p (L p)).2.support ⊆ a.2.support ∪ F := by
    simp only [Prod.smul_snd, next, Prod.snd_add, trade]
    exact Finsupp.support_smul.trans
      (Finsupp.support_add.trans (union_subset_union (Subset.refl _) (sub p)))
  have good : (d • next a p (L p)).2 ∈ bounded s eval := by
    simp only [Prod.smul_snd, next, Prod.snd_add, trade]
    exact (bounded _ _).smul_mem d ((bounded _ _).add_mem old (cap p))
  simpa only [value_scale] using test (d • next a p (L p)) small good

end Announcement

end Rati.LogicalInduction.Compact
