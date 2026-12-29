/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskPoolPositions

/-!
# Which positions need to release capital?

Only baskets of missing price intervals sufficiently near the reference
price at late dates enter the recovery test. A claim whose menu is dense
in that region need never release its risk.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

def Eligible (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (c : ℚ) (i : ℕ × Φ) (l : ℚ) :=
  ∃ w ∈ W.atDay i.1, Hole (D i.1 i.2) (c * (1 - eval w i.2)) l

def Renews (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  ∃ c : ℚ, 0 < c ∧ ∃ m, Releases W eval (Eligible W eval D c) m

def Small (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ ε : ℚ, 0 < ε → ∃ m, RelativeCap W eval D c m ε

theorem Fades.renews (fade : Fades W eval) : Renews W eval D :=
  ⟨1, one_pos, 0, fade.releases⟩

theorem Eligible.widen {i : ℕ × Φ} {b l : ℚ} (ok : Eligible W eval D c i l)
    (pos : 0 < c) (le : c ≤ b) : Eligible W eval D b i l := by
  obtain ⟨w, hw, r, lp, lt, top, miss⟩ := ok
  have nn : 0 ≤ 1 - eval w i.2 := by
    by_contra! neg
    exact (mul_neg_of_pos_of_neg pos neg).not_ge (lp.trans (lt.trans top)).le
  exact ⟨w, hw, r, lp, lt, top.trans_le (mul_le_mul_of_nonneg_right le nn), miss⟩

theorem Affordable.small (ok : Affordable W eval D) (release : Renews W eval D) :
    Small W eval D := by
  obtain ⟨b, bp, le, m, B, bound⟩ := ok
  obtain ⟨a, ap, k, renew⟩ := release
  let c := min a b
  have cp : 0 < c := lt_min ap bp
  refine ⟨c, cp, (min_le_right ..).trans le, fun ε ep => ?_⟩
  by_contra fail
  unfold RelativeCap at fail
  push Not at fail
  have recovers : Releases W eval (Eligible W eval D c) k := by
    obtain ⟨ρ, rp, save⟩ := renew
    exact ⟨ρ, rp, fun T y e good => save T y e ⟨good.1, fun i hi =>
      ⟨(good.2 i hi).1, (good.2 i hi).2.widen cp (min_le_left ..)⟩⟩⟩
  obtain ⟨S, x, d, good, large⟩ := recovers.grow fail ep m (B + 1)
  exact (lt_add_one B).not_ge (large.trans (bound S x d ⟨good.1, fun i hi =>
    ⟨(good.2 i hi).1, (good.2 i hi).2.widen cp (min_le_right ..)⟩⟩))

theorem Small.affordable (ok : Small W eval D) : Affordable W eval D := by
  obtain ⟨c, pos, le, tiny⟩ := ok
  obtain ⟨m, bound⟩ := tiny 1 one_pos
  exact ⟨c, pos, le, m, 1, bound⟩

theorem small_iff_affordable (release : Renews W eval D) :
    Small W eval D ↔ Affordable W eval D :=
  ⟨Small.affordable, fun ok => ok.small release⟩

end Risk

end Rati.LogicalInduction.Compact
