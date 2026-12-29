/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFaceBase

/-!
# Persistence and late ticket tests have multiplicative cost

Buy one unit of each coordinate, choosing its own winning world.
After the update sell the entire basket for a certified one. Buying
on day zero forces factor `D * k`. Moving the purchases to the sale
date gives the exact same-day threshold `k`.
-/

namespace Rati.LogicalInduction.Universal.Face

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {k n m : ℕ} {D F : R}

noncomputable def buy (pos : 0 ≤ D) (m : ℕ) (i : Fin k) : Bet k D :=
  ⟨m, Nat.zero_le _, Finsupp.single i 1, 0,
    fun w _ => by rw [value_single, one_mul]; exact nonneg pos w i,
    if m = 0 then some (true, i) else some (false, i), by
      split
      · exact Or.inl ‹m = 0›
      exact survives i m⟩

noncomputable def sell (D : R) (hk : 0 < k) (hn : 0 < n) : Bet k D :=
  ⟨n, Nat.zero_le _, -(Simplex.basket R univ), -1, fun w hw => by
    obtain ⟨i, rfl⟩ := later hn hw
    simp [value_neg, payoff, Simplex.basket_some], _, survives ⟨0, hk⟩ n⟩

/-- Buy at `m` and sell the basket on a positive date `n`. -/
noncomputable def certificate (hk : 0 < k) (pos : 0 ≤ D) (m : ℕ) (hn : 0 < n) :
    List (Bet k D) :=
  sell D hk hn :: univ.toList.map (buy pos m)

theorem certificate_length (hk : 0 < k) (pos : 0 ≤ D) (m : ℕ) (hn : 0 < n) :
    (certificate hk pos m hn).length = k + 1 := by simp [certificate]

theorem certificate_cancel (hk : 0 < k) (pos : 0 ≤ D) (m : ℕ) (hn : 0 < n) :
    ((certificate hk pos m hn).map Ticket.shares).sum = 0 := by
  simp [certificate, List.map_map, sum_map_toList, Function.comp_def, buy, sell, Simplex.basket]

theorem certificate_demand (hk : 0 < k) (pos : 0 ≤ D) (m : ℕ) (hn : 0 < n) (F : R) :
    ((certificate hk pos m hn).map (Ticket.demand F)).sum =
      (if m = 0 then D else 1) * k / F - 1 := by
  have long (i : Fin k) : (buy pos m i).demand F = (if m = 0 then D else 1) / F := by
    by_cases h : m = 0 <;> simp [buy, Ticket.demand, h, payoff, Simplex.payoff]
  have short : (sell D hk hn).demand F = -1 := by
    simp [sell, Ticket.demand, payoff, value_neg, Simplex.basket_some]
  simp only [certificate, List.map_cons, List.sum_cons, short, List.map_map,
    sum_map_toList, Function.comp_apply, long, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  ring

/-- Every positive date separately admits exactly factor `k`. -/
theorem same_day_iff (hk : 0 < k) (stretch : 0 ≤ D) (hn : 0 < n) (pos : 0 < F) :
    (∀ ts : List (Bet k D), (∀ t ∈ ts, t.day = n) → (ts.map Ticket.shares).sum = 0 →
      (ts.map (Ticket.demand F)).sum ≤ 0) ↔ (k : R) ≤ F := by
  constructor
  · intro pass
    have same (t) (ht : t ∈ certificate hk stretch n hn) : t.day = n := by
      rcases List.mem_cons.mp ht with rfl | mem
      · rfl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
      rfl
    have lim := pass _ same (certificate_cancel ..)
    rw [certificate_demand, ite_eq_right hn.ne', one_mul, sub_nonpos,
      div_le_iff₀ pos, one_mul] at lim
    exact lim
  intro enough ts same cancel
  have fit (t : Bet k D) (ht : t ∈ ts) : t.demand F ≤ value (mean R k) t.shares := by
    have today : 0 < t.day := (same t ht).symm ▸ hn
    have cover : Centered ((worlds k).atDay t.day) (payoff D) (mean R k) (F - 1) :=
      fun q risk w hw => (centered_later k D today q risk w hw).trans (sub_le_sub enough le_rfl)
    rw [centered_floor_iff, sub_add_cancel] at cover
    exact (t.demand_le pos).mpr (cover _ _ t.valid _ t.possible)
  have cost : (ts.map (Ticket.demand F)).sum ≤ value (mean R k) (ts.map Ticket.shares).sum := by
    clear cancel same
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, value_add]
      exact add_le_add (fit t (by simp)) (ih fun _ ht => fit _ (List.mem_cons_of_mem _ ht))
  rwa [cancel, value_zero] at cost

theorem same_day (hk : 0 < k) (stretch : 0 ≤ D) (hn : 0 < n) (ts : List (Bet k D))
    (same : ∀ t ∈ ts, t.day = n) (cancel : (ts.map Ticket.shares).sum = 0) :
    (ts.map (Ticket.demand (k : R))).sum ≤ 0 :=
  (same_day_iff hk stretch hn (by exact_mod_cast hk : (0 : R) < k)).mpr le_rfl ts same cancel

/-- The product, with the start date fixed at zero, is exact. -/
theorem balanced_iff (hk : 0 < k) (two : 2 ≤ D) (pos : 0 < F) :
    Balanced (worlds k) (payoff D) 0 F ↔ D * k ≤ F := by
  constructor
  · intro pass
    have lim := pass _ (certificate_cancel hk (by linarith : 0 ≤ D) 0 (by decide : 0 < 1))
    rw [certificate_demand, ite_eq_left rfl, sub_nonpos, div_le_iff₀ pos, one_mul] at lim
    exact lim
  exact fun enough => balanced_of_common pos (fun i _ => centered hk two enough i)

/-- All three tests on a single finite evidence stream, over any ordered field. -/
theorem sharp (hk : 0 < k) (two : 2 ≤ D) :
    PersistsAt (worlds k) (payoff D) 0 D ∧
    (∀ n ≥ 1, ∀ ts : List (Bet k D), (∀ t ∈ ts, t.day = n) → (ts.map Ticket.shares).sum = 0 →
      (ts.map (Ticket.demand (k : R))).sum ≤ 0) ∧
    ∀ F : R, 0 < F → (Balanced (worlds k) (payoff D) 0 F ↔ D * k ≤ F) :=
  ⟨persists hk two, fun _ hn => same_day hk (by linarith : 0 ≤ D) hn,
    fun _ pos => balanced_iff hk two pos⟩

end Rati.LogicalInduction.Universal.Face
