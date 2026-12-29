/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskComplete

/-!
# When does recovery force convergence?

Being able to reinvest on every claim at arbitrarily late dates
forces each claim's remaining loss to vanish. The proof only uses
recovery of singleton positions. It works with arbitrary local
eligibility predicates and requires no common bound over claims.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

variable {E : ℕ × Φ → ℚ → Prop} {i : ℕ × Φ} {u : ℚ}

theorem unit_stake (up : 0 < u)
    (upper : ∀ w ∈ W.atDay i.1, 1 - eval w i.2 ≤ u) :
    Feasible W eval {i} (fun _ => 1 / u) := by
  refine ⟨fun _ _ => (one_div_pos.mpr up).le, fun n w hw => ?_⟩
  rw [sum_singleton, one_div_mul_eq_div]
  apply (div_le_one up).mpr
  unfold loss
  split
  · next le => exact upper w (W.anti le hw)
  exact up.le

/-- If a claim becomes eligible arbitrarily late then a uniform
recovery fraction can be applied repeatedly to that very claim. -/
theorem Releases.contract (save : Releases W eval E m) {j : Φ}
    (bound : ∃ K, ∀ w ∈ W.atDay 0, 1 - eval w j ≤ K)
    (often : ∀ k, ∃ t ≥ k, Known W eval (t, j) ∨ ∃ l, E (t, j) l) :
    ∀ ε : ℚ, 0 < ε → ∃ n, ∀ w ∈ W.atDay n, 1 - eval w j ≤ ε := by
  intro ε ep
  obtain ⟨K, cap⟩ := bound
  obtain ⟨ρ, rp, restores⟩ := save
  let a := max (1/2) (1 - ρ)
  let b := max 1 K
  have ap : 0 < a := lt_max_of_lt_left (by norm_num)
  have low : a < 1 := max_lt (by norm_num) (by linarith)
  have bp : 0 < b := lt_max_of_lt_left one_pos
  have iter (k : ℕ) : ∃ n, ∀ w ∈ W.atDay n, 1 - eval w j ≤ a ^ k * b := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact ⟨0, fun w hw => (cap w hw).trans (le_max_right ..)⟩
    | succ k ih =>
      obtain ⟨n, prev⟩ := ih
      let u := a ^ k * b
      have up : 0 < u := mul_pos (pow_pos ap k) bp
      obtain ⟨t, late, old | ⟨l, hit⟩⟩ := often (max m n)
      · exact ⟨t, fun w hw => by
          rw [show eval w j = 1 from old w hw, sub_self]
          exact (mul_pos (pow_pos ap _) bp).le⟩
      have upper (w) (hw : w ∈ W.atDay t) : 1 - eval w j ≤ u :=
        prev w (W.anti (max_le_iff.mp late).2 hw)
      have ok : Basket W eval E m {(t, j)} (fun _ => 1 / u) (fun _ => l) := by
        refine ⟨unit_stake (i := (t, j)) up upper, fun i hi => ?_⟩
        rw [mem_singleton.mp hi]
        exact ⟨(max_le_iff.mp late).1, hit⟩
      obtain ⟨r, small⟩ := restores _ _ _ ok
      refine ⟨max t r, fun w hw => ?_⟩
      have tail := small _ (le_max_right t r) w hw
      simp only [sum_singleton, loss, ite_eq_left (le_max_left t r), one_div_mul_eq_div] at tail
      rw [pow_succ', mul_assoc]
      exact (div_le_iff₀ up).mp (tail.trans (le_max_right ..))
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (div_pos ep bp) low
  obtain ⟨n, good⟩ := iter k
  exact ⟨n, fun w hw => (good w hw).trans ((lt_div_iff₀ bp).mp small).le⟩

theorem fades_iff_releases (bounded : BoundedLoss W eval) :
    Fades W eval ↔ ∃ m, Releases W eval (fun _ _ => True) m := by
  refine ⟨fun fade => ⟨0, fade.releases⟩, ?_⟩
  rintro ⟨m, restore⟩ j
  exact restore.contract (bounded j) fun k => ⟨k, le_rfl, .inr ⟨0, trivial⟩⟩

end Risk

end Rati.LogicalInduction.Compact
