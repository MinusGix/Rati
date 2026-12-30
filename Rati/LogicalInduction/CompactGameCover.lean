/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGame

/-!
# Finite replies to a whole price row

Each reply depends on finitely many coordinates of a price vector.
A row with finite coordinate sets and closed under finite agreement
therefore needs only finitely many replies. Their strict cost
comparisons can be implemented by continuous features.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}


open Filter

variable {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

private theorem price_agree {p r : Φ → ℚ} (a : Gamble Φ ℚ)
    (eq : ∀ j ∈ a.2.support, p j = r j) : value a p = value a r :=
  congrArg (a.1 + ·) (Universal.value_congr eq)

theorem cover (grid : Panel.Grid A) {good : Gamble Φ ℚ → Prop}
    (all : ∀ p ∈ A, ∃ b, good b ∧ value b p < value a p) :
    ∃ F : Finset (Gamble Φ ℚ), (∀ b ∈ F, good b) ∧
      ∀ p ∈ A, ∃ b ∈ F, value b p < value a p := by
  classical
  by_contra fail
  push Not at fail
  have miss (F : Finset (Gamble Φ ℚ)) : ∃ p ∈ A, ∀ b ∈ F, good b → value a p ≤ value b p := by
    obtain ⟨p, hit, ok⟩ := fail (F.filter good) (fun _ hb => (mem_filter.mp hb).2)
    exact ⟨p, hit, fun _ hb h => ok _ (mem_filter.mpr ⟨hb, h⟩)⟩
  choose p inside wrong using miss
  let u := Ultrafilter.of (atTop : Filter (Finset (Gamble Φ ℚ)))
  obtain ⟨r, fit, agree⟩ := grid.settle_row (u := u.map p)
    (Ultrafilter.mem_map.mpr (Eventually.of_forall inside))
  obtain ⟨b, ok, cheap⟩ := all r fit
  have late : ∀ᶠ F : Finset (Gamble Φ ℚ) in u, {b} ≤ F :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  have fixed (q : Gamble Φ ℚ) : ∀ᶠ F in u, value q (p F) = value q r :=
    (show ∀ᶠ F in u, ∀ j ∈ q.2.support, p F j = r j from
      Ultrafilter.mem_map.mp (agree q.2.support)).mono fun _ eq => price_agree q eq
  obtain ⟨F, sub, x, y⟩ := (late.and ((fixed a).and (fixed b))).exists
  rw [← x, ← y] at cheap
  exact cheap.not_ge (wrong F b (sub (mem_singleton_self _)) ok)

theorem margin (grid : Panel.Grid A) (a b : Gamble Φ ℚ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ p ∈ A, value b p < value a p → δ ≤ value a p - value b p := by
  have finite (q : Gamble Φ ℚ) : ((fun p => value q p) '' A).Finite :=
    ((Panel.finite_prices grid.prices q.2).image (q.1 + ·)).subset (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  have minPos (S : Set ℚ) (small : S.Finite) :
      ∃ δ : ℚ, 0 < δ ∧ ∀ x ∈ S, 0 < x → δ ≤ x := by
    induction S, small using Set.Finite.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert x s _ _ ih =>
      obtain ⟨δ, pos, low⟩ := ih
      by_cases xp : 0 < x
      · refine ⟨min x δ, lt_min xp pos, ?_⟩
        rintro y (rfl | mem) gt
        · exact min_le_left ..
        exact (min_le_right ..).trans (low y mem gt)
      refine ⟨δ, pos, ?_⟩
      rintro y (rfl | mem) gt
      · exact (xp gt).elim
      exact low y mem gt
  obtain ⟨δ, pos, low⟩ := minPos _ (Set.Finite.image2 (· - ·) (finite a) (finite b))
  exact ⟨δ, pos, fun p h lt => low _ ⟨_, ⟨p, h, rfl⟩, _, ⟨p, h, rfl⟩, rfl⟩ (sub_pos.mpr lt)⟩

noncomputable def quote (n : ℕ) (a : Gamble Φ ℚ) : ExpressibleFeature Φ ℚ :=
  .add (.const a.1) (Language.quote n (Language.positions a.2))

theorem gate (grid : Panel.Grid A) (n : ℕ) (a b : Gamble Φ ℚ) :
    ∃ x : ExpressibleFeature Φ ℚ, x.rank ≤ n ∧ ∀ P : Market Φ ℚ,
      0 ≤ x.eval P ∧ x.eval P ≤ 1 ∧
      (value a (P n) ≤ value b (P n) → x.eval P = 0) ∧
      (P n ∈ A → value b (P n) < value a (P n) → x.eval P = 1) := by
  obtain ⟨δ, pos, low⟩ := margin grid a b
  let x := ExpressibleFeature.ctsIndGtFeature δ (quote n a) (quote n b)
  have legal : x.rank ≤ n := by
    simp [x, quote, ExpressibleFeature.rank_ctsIndGtFeature, ExpressibleFeature.rank,
      Language.quote_rank]
  have same (P : Market Φ ℚ) (g : Gamble Φ ℚ) : (quote n g).eval P = value g (P n) := by
    simp only [quote, ExpressibleFeature.eval, Language.quote_value, Language.amount_positions]
    rfl
  refine ⟨x, legal, fun P => ?_⟩
  simp only [x, ExpressibleFeature.eval_ctsIndGtFeature, same]
  exact ⟨ctsIndGt_nonneg .., ctsIndGt_le_one .., ctsIndGt_eq_zero_of_le pos,
    fun hit lt => ctsIndGt_eq_one_of_ge pos (by linarith only [low _ hit lt])⟩

end Game

end Rati.LogicalInduction.Compact
