/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadCriterion

/-!
# Fixing a finite opening display

An initial segment of prices can be prescribed in advance while
the designated leg is pinned at half thereafter. The compiled policies
substitute that opening segment in both their past inputs and their
price expressions. Starting at the cutoff, each policy earns exactly
the same daily profit as its simulation.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive Reader

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {v : World}

private def replay (A : Market Φ ℚ) (m : ℕ) (r : Policy Φ) : Policy Φ where
  day n h := Compile.orders 0 1 A m (r.day n fun i => if i.val < m then A i.val else h i)
  causal n _ := (Compile.orders_rank ..).trans (r.causal n _)

private theorem replay_eq (A : Market Φ ℚ) (m : ℕ) (r : Policy Φ) (P : Market Φ ℚ) :
    (replay A m r).toTrader P = r.toTrader (Compile.combine A P m) := by
  funext n
  have eq : blend 0 1 P = P := by
    funext i j
    simp [blend]
  change (Compile.orders 0 1 A m (r.day n fun i => Compile.combine A P m i.val)).toPortfolio P = _
  rw [Compile.orders_eval 0 1 P (Q := A) (fun _ _ => rfl), eq]
  rfl

/-- The entire opening can be prescribed, even for readers of both the
designated price and a spread signal with safe windows. -/
theorem pin_with_opening (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (pin : ℕ → Bool) (m : ℕ)
    (A : Market (Option Φ) ℚ) (opening : ∀ n < m, ∀ j, 0 ≤ A n j ∧ A n j ≤ 1)
    (rich : Moving.Windows s) {C : Set (Rule σ Φ)} (count : C.Countable) :
    ∃ P : Market (Option Φ) ℚ, UnitPrices P ∧
      (∀ n < m, P n = A n) ∧ (∀ n ≥ m, P n (leg pin claim n) = 1 / 2) ∧
      IsLogicalInductorStream (worlds W) (pay eval)
        ((fun r => execute s pin claim r P) '' C) P := by
  let build (r : Rule σ Φ) : Rule σ Φ := fun a => replay A m (r a)
  have base := (scaled rich).protects unit live (fun n => top (claim n)) zero
  obtain ⟨P, prices, pinned, safe⟩ :=
    pinned_of_base cap live top pin base _ (count.image build)
  let Q := Compile.combine A P m
  have early (n : ℕ) (hn : n < m) : Q n = A n := ite_eq_left hn
  have late (n : ℕ) (hn : m ≤ n) : Q n = P n := ite_eq_right (not_lt.mpr hn)
  refine ⟨Q, fun n j => ?_, early, fun n hn => ?_, ?_⟩
  · rcases lt_or_ge n m with hn | hn
    · rw [early n hn]
      exact opening n hn j
    rw [late n hn]
    exact prices n j
  · rw [late n hn, pinned]
  rintro _ ⟨r, hr, rfl⟩ exploit
  have bounded (j : Option Φ) :
      ∃ b : ℚ, ∀ w ∈ (worlds W).atDay 0, |pay eval w j| ≤ b := by
    refine ⟨1, ?_⟩
    rintro (_ | w) hw
    · simp [pay]
    cases j with
    | none => simp [pay]
    | some j =>
      obtain ⟨lo, hi⟩ := unit w (some_mem.mp hw) j
      simpa [pay, abs_of_nonneg lo] using hi
  have same (n : ℕ) (hn : m ≤ n) (w : Option World) (_hw : w ∈ (worlds W).atDay n) :
      |dayProfit Q (pay eval) (execute s pin claim r Q) w n -
        dayProfit P (pay eval) (execute s pin claim (build r) P) w n| ≤ 0 := by
    simp only [dayProfit, portfolioProfit, execute, build, replay_eq,
      show Compile.combine A P m = Q from rfl, late n hn, sub_self, abs_zero, le_refl]
  have cost : FiniteCost (fun _ => (0 : ℚ)) := ⟨fun _ => le_rfl, 0, by simp⟩
  obtain ⟨M, _, bound⟩ := close_of_tail bounded cost ⟨m, same⟩
  exact safe _ ⟨build r, ⟨r, hr, rfl⟩, rfl⟩
    (exploits_of_gap (M := M) exploit (fun n w hw => (le_abs_self _).trans (bound n w hw)))

/-- Show half for every price during the opening, and for the chosen price
on every date, while protecting against countably many adaptive policies. -/
theorem pin_after_prefix (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (pin : ℕ → Bool) (m : ℕ)
    {C : Set (Policy (Option Φ))} (count : C.Countable) :
    ∃ P : Market (Option Φ) ℚ, UnitPrices P ∧
      (∀ n, P n (leg pin claim n) = 1 / 2) ∧ (∀ n < m, ∀ j, P n j = 1 / 2) ∧
      IsLogicalInductorStream (worlds W) (pay eval) ((fun r => r.toTrader P) '' C) P := by
  let build (r : Policy (Option Φ)) : Rule Unit Φ := fun _ => r
  have rich : Moving.Windows (fun _ _ => ()) := by
    refine ⟨1, one_pos, le_rfl, fun _ => 0, ⟨fun _ => le_rfl, 0, by simp⟩,
      fun _ => ⟨(), fun l u _ gap _ => ?_⟩⟩
    obtain ⟨d, dl, du⟩ := exists_between gap
    exact ⟨d, dl, du, rfl⟩
  obtain ⟨P, prices, early, late, safe⟩ := pin_with_opening cap unit zero live top pin m
    (fun _ _ => 1 / 2) (by intros; norm_num) rich (count.image build)
  refine ⟨P, prices, fun n => ?_, fun n hn j => congrFun (early n hn) j, ?_⟩
  · rcases lt_or_ge n m with hn | hn
    · exact congrFun (early n hn) _
    exact late n hn
  rintro _ ⟨r, hr, rfl⟩
  exact safe _ ⟨build r, ⟨r, hr, rfl⟩, rfl⟩

end Rati.LogicalInduction.Universal.Effective.Spread
