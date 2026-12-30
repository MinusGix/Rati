/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadIntervals
import Rati.LogicalInduction.EffectiveLoadRenewal
import Rati.LogicalInduction.EffectiveMovingExistence

/-!
# Protecting a market against readers of delayed claims

The observation stream can have arbitrary dependencies. A budget
against feasible simultaneous purchases supplies a mixture in each
time interval. Its surviving mass determines how far to push the
prices. The selected claims may be renamed or repeated.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {Y X : Market Φ ℚ} {T : Trader Φ ℚ} {a : ℕ → ℚ} {pay : World → ℕ → ℚ}

open Reader Moving

variable {σ : Type*} {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {p : Φ → ℚ} {c : ℚ}

namespace Mixture

variable (z : Mixture W)

def fraction (n : ℕ) := z.mass n / (1 + z.mass n)

def average (eval : World → Φ → ℚ) (n : ℕ) (j : Φ) := z.valueAt eval n j / z.mass n

theorem fraction_bounds (n : ℕ) : 0 ≤ z.fraction n ∧ z.fraction n ≤ z.mass n :=
  ⟨div_nonneg (z.mass_nn n) (add_nonneg zero_le_one (z.mass_nn n)),
    div_le_self (z.mass_nn n) (le_add_of_nonneg_right (z.mass_nn n))⟩

theorem fraction_eq (n : ℕ) : (1 + z.mass n) * z.fraction n = z.mass n :=
  mul_div_cancel₀ _ (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (z.mass_nn n)))

theorem value_bounds (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (n : ℕ) (j : Φ) : 0 ≤ z.valueAt eval n j ∧ z.valueAt eval n j ≤ z.mass n :=
  ⟨z.nonneg (fun w hw => (unit w (W.anti (Nat.zero_le _) hw) j).1),
    z.mono (fun w hw => (unit w (W.anti (Nat.zero_le _) hw) j).2)⟩

theorem average_unit (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1) :
    UnitPrices (z.average eval) := by
  intro n j
  obtain ⟨lo, hi⟩ := z.value_bounds unit n j
  refine ⟨div_nonneg lo (z.mass_nn n), ?_⟩
  rcases (z.mass_nn n).eq_or_lt with eq | lt
  · simp [average, ← eq]
  exact (div_le_one lt).mpr hi

theorem average_eq (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (n : ℕ) (j : Φ) : z.mass n * z.average eval n j = z.valueAt eval n j := by
  rcases (z.mass_nn n).eq_or_lt with eq | lt
  · obtain ⟨lo, hi⟩ := z.value_bounds unit n j
    rw [← eq, zero_mul]
    exact le_antisymm lo (hi.trans_eq eq.symm)
  exact mul_div_cancel₀ _ lt.ne'

theorem discount (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (n : ℕ) (matchPay : ∀ w ∈ W.atDay n, pay w n = eval w (claim n)) :
    (1 + z.mass n) * (z.fraction n * (1 - z.average eval n (claim n))) =
      z.sum n (fun w => 1 - pay w n) := by
  have eq : z.sum n (fun w => pay w n) = z.valueAt eval n (claim n) :=
    le_antisymm (z.mono (fun w hw => (matchPay w hw).le))
      (z.mono (fun w hw => (matchPay w hw).ge))
  rw [← mul_assoc, fraction_eq, mul_sub, mul_one, average_eq _ unit, sum_sub, eq]
  rfl

end Mixture

namespace Schedule

variable (z : Schedule W)

def fraction (n : ℕ) := (z.book n).fraction n

def average (eval : World → Φ → ℚ) (n : ℕ) := (z.book n).average eval n

theorem mix (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (p : Φ → ℚ) (c : ℚ) (P : Market Φ ℚ) :
    z.Mixes eval (blend p (c/2) P) (tilt p c (z.average eval) z.fraction P) := by
  intro n j
  rw [tilt, mul_add, ← mul_assoc, fraction, Mixture.fraction_eq,
    average, Mixture.average_eq _ unit, ← mul_assoc, mul_sub, mul_one, Mixture.fraction_eq]
  ring

theorem covers (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (n : ℕ) (matchPay : ∀ w ∈ W.atDay n, pay w n = eval w (claim n))
    (small : (z.book n).mass n ≤ 1) {d : ℚ} (nn : 0 ≤ d)
    (low : 2 * d ≤ (z.book n).sum n (fun w => 1 - pay w n)) :
    d ≤ z.fraction n * (1 - z.average eval n (claim n)) := by
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg one_pos ((z.book n).mass_nn n))
  rw [fraction, average, Mixture.discount _ unit _ matchPay]
  exact (mul_le_mul_of_nonneg_right (by linarith : 1 + (z.book n).mass n ≤ 2) nn).trans low

end Schedule

/-- A positive criterion requiring small tails for just one choice of
left endpoints. -/
def TailWindows (W : WorldStream World) (pay : World → ℕ → ℚ) (s : ℕ → ℚ → σ) : Prop :=
  ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∃ a : ℕ → ℚ, Tails W pay a ∧
    ∀ n, ∃ b, Signal.DenseAnswer (s n) (a n) c b

theorem TailWindows.windows (rich : TailWindows W pay s) : Load.Windows W pay s := by
  obtain ⟨c, pos, le, a, tails, hits⟩ := rich
  exact ⟨c, pos, le, a, tails.1, hits⟩

theorem Windows.tailWindows (rich : Load.Windows W pay s)
    (regular : ∀ a, Cost W pay a → Tails W pay a) : TailWindows W pay s := by
  obtain ⟨c, pos, le, a, cost, hits⟩ := rich
  exact ⟨c, pos, le, a, regular a cost, hits⟩

/-- The auxiliary payoffs only have to coincide with the actual ones
on their observation dates. A surviving world is unnecessary if the
given reference satisfies all the daily bounds. -/
theorem TailWindows.protects (rich : TailWindows W pay s) (h : OpenDays W pay)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (same : ∀ n, ∀ w ∈ W.atDay n, pay w n = eval w (claim n))
    (ref : ∀ n, Respects (W.atDay n) eval p) (bound : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (top : ∀ n, p (claim n) = 1) :
    Moving.Protects W eval s claim := by
  obtain ⟨c, pos, le, a, tails, dense⟩ := rich
  obtain ⟨z, small, m, covers⟩ :=
    (tails.scale (by norm_num : (0 : ℚ) < 2)).schedule h (half_pos pos)
  let t := fun n => if m ≤ n then s n else fun _ => s n 0
  have late (n) (hn : m ≤ n) : t n = s n := ite_eq_left hn
  have narrow (n) : 0 ≤ z.fraction n ∧ z.fraction n ≤ c / 2 := by
    obtain ⟨nn, ht⟩ := (z.book n).fraction_bounds n
    exact ⟨nn, ht.trans (small n)⟩
  apply protects_of_tilt unit ref bound top (Z := z.average eval)
    (fun n => (z.book n).average_unit unit n) pos le narrow late
  · intro n
    by_cases hn : m ≤ n
    · rw [late n hn]
      obtain ⟨b, ok⟩ := dense n
      have room := z.covers unit n (same n) ((small n).trans (by linarith)) (tails.1.1 n)
        (covers n hn)
      exact ⟨b, fun l u lo => ok l u (room.trans_lt lo)⟩
    refine ⟨s n 0, fun l u _ lt _ => ?_⟩
    obtain ⟨d, dl, du⟩ := exists_between lt
    exact ⟨d, dl, du, by simp [t, hn]⟩
  have bounded (j) : ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b :=
    ⟨1, fun w hw => (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  exact Schedule.transfer bounded (tilt_causal _ _ _ _) (z.mix unit p c)

end Rati.LogicalInduction.Universal.Effective.Load
