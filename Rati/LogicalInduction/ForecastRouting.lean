/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastHierarchy

/-!
# Choosing submarkets from the observed past

Before seeing the next bit an efficient router assigns it to a concept.
A predictor on one submarket bets only on its assigned dates. It may
still read the entire public history. For any finite collection of labels
covering the path, protection on each submarket is exactly protection on
the full market.
-/

namespace Rati.LogicalInduction.Forecast.Routing

open BitCost

abbrev Router := Word → ℕ

def focus (s : Router) (i : ℕ) (f : Rule) : Rule :=
  fun w => if s w = i then f w else coin w

def Shared (s : Router) (i : ℕ) (x : Path) : Prop :=
  ∀ f : Rule, Fast f → Proper f → ¬ Wins (capital coin (focus s i f)) x

variable {s : Router} {i : ℕ} {x : Path} {f : Rule} {w : Word}

theorem fast_focus (hs : Fast s) (i : ℕ) (hf : Fast f) : Fast (focus s i f) :=
  Fast.ite (P := fun w => s w = i) (hs.eqNat (Fast.const i)) hf fast_coin

theorem proper_focus (s : Router) (i : ℕ) (hf : Proper f) : Proper (focus s i f) := by
  intro w
  by_cases e : s w = i
  · simpa [focus, e] using hf w
  · norm_num [focus, e, coin]

theorem idle (e : s w ≠ i) (f : Rule) (b : Bool) :
    capital coin (focus s i f) (w ++ [b]) = capital coin (focus s i f) w := by
  rw [capital_snoc, show focus s i f w = coin w by simp [focus, e],
    div_self (mass_pos coin_interior _ _).ne', mul_one]

theorem active (e : s w = i) (f : Rule) (b : Bool) :
    capital coin (focus s i f) (w ++ [b]) =
      capital coin (focus s i f) w * (mass (f w) b / mass (coin w) b) := by
  rw [capital_snoc, show focus s i f w = f w by simp [focus, e]]

theorem factor {C : Finset ℕ} (cover : ∀ n, s (past x n) ∈ C) (f : Rule) (n : ℕ) :
    ∏ j ∈ C, capital coin (focus s j f) (past x n) = capital coin f (past x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [past_succ]
    simp only [capital_snoc, Finset.prod_mul_distrib, ih]
    congr 1
    rw [Finset.prod_eq_single_of_mem _ (cover n)]
    · simp [focus]
    · intro j _ hj
      rw [show focus s j f (past x n) = coin (past x n) by simp [focus, hj.symm],
        div_self (mass_pos coin_interior _ _).ne']

theorem shared_of_safe (hs : Fast s) (safe : Safe x) (i : ℕ) : Shared s i x :=
  fun _ hf good => safe_iff_prediction.mp safe _ (fast_focus hs i hf) (proper_focus s i good)

theorem winning_label {C : Finset ℕ} (cover : ∀ n, s (past x n) ∈ C)
    (good : Proper f) (win : Wins (capital coin f) x) :
    ∃ i ∈ C, Wins (capital coin (focus s i f)) x := by
  by_contra! all
  have bd (j : ℕ) (hj : j ∈ C) : ∃ K : ℚ, ∀ n,
      capital coin (focus s j f) (past x n) ≤ K := by
    have a := all j hj
    unfold Wins at a
    push Not at a
    exact a
  choose! K hK using bd
  obtain ⟨n, hn⟩ := win (∏ j ∈ C, K j)
  rw [← factor cover] at hn
  exact hn.not_ge (Finset.prod_le_prod₀
    (fun i _ => capital_nonneg coin_interior (proper_focus s i good) _)
    (fun i hi => hK i hi n))

theorem finite_iff (hs : Fast s) {C : Finset ℕ} (cover : ∀ n, s (past x n) ∈ C) :
    Safe x ↔ ∀ i ∈ C, Shared s i x := by
  refine ⟨fun safe i _ => shared_of_safe hs safe i, fun all => safe_iff_prediction.mpr ?_⟩
  intro f hf good win
  obtain ⟨i, hi, win'⟩ := winning_label cover good win
  exact all i hi f hf good win'

/-- A new label at every date trivially evades each individual test,
even on a sequence where every bit is easy. -/
theorem one_use (x : Path) (i : ℕ) : Shared List.length i x := by
  intro f _ good win
  let d := capital coin (focus List.length i f)
  have bound (n : ℕ) : d (past x n) ≤ 2^i.succ := by
    induction n with
    | zero => simpa [d] using (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := i.succ))
    | succ n ih =>
      by_cases h : n = i
      · simpa only [past_length, h] using
          (capital_game coin_interior (proper_focus List.length i good)).max_capital
          (capital_nil ..) (past x (n+1))
      · have e : (past x n).length ≠ i := by simpa
        rw [past_succ]
        exact (idle e f _).le.trans ih
  obtain ⟨n, hn⟩ := win (2^i.succ)
  exact hn.not_ge (bound n)

theorem infinite_gap :
    ∃ s : Router, Fast s ∧ ∃ x : Path, (∀ i, Shared s i x) ∧ ¬ Safe x := by
  refine ⟨_, Fast.id.length, fun _ => true, one_use _,
    predictable_unsafe (Fast.const true) (fun _ => rfl)⟩

end Rati.LogicalInduction.Forecast.Routing
