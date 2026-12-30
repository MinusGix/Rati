/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskFold

/-!
# Measuring losses in units of remaining uncertainty

For each date and claim choose a rational upper bound within a
factor of two of a possible loss, unless the claim is settled.
No extreme world, positive lower limit, or uniform bound over all
claims is required. A copy of the claim, indexed by the date, has
exactly the rescaled payoff on every world still live at that date.
In earlier worlds its payoff can be clipped at zero.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

variable {u : ℕ → Φ → ℚ} {i : ℕ × Φ} {j : Φ}
open Moving (QuoteMap)

structure Scale (W : WorldStream World) (eval : World → Φ → ℚ) (u : ℕ → Φ → ℚ) : Prop where
  pos : ∀ n j, 0 < u n j
  upper : ∀ n j, ∀ w ∈ W.atDay n, 1 - eval w j ≤ u n j
  lower : ∀ n j, Open W eval (n, j) → ∃ w ∈ W.atDay n, u n j ≤ 2 * (1 - eval w j)

theorem Limits.scale (h : Limits W eval) : ∃ u, Scale W eval u := by
  classical
  have existsOne (n : ℕ) (j : Φ) : ∃ z : ℚ, 0 < z ∧
      (∀ w ∈ W.atDay n, 1 - eval w j ≤ z) ∧
      (Open W eval (n, j) → ∃ w ∈ W.atDay n, z ≤ 2 * (1 - eval w j)) := by
    by_cases old : Known W eval (n, j)
    · refine ⟨1, one_pos, fun w live => ?_, fun fresh => (fresh old).elim⟩
      simp [show eval w j = 1 from old w live]
    unfold Known at old
    push Not at old
    obtain ⟨v, hv, ne⟩ := old
    have vp : 0 < 1 - eval v j := sub_pos.mpr
      (lt_of_le_of_ne (h.top v (W.anti (Nat.zero_le _) hv) j) ne)
    let A := (fun w => 1 - eval w j) '' W.atDay n
    obtain ⟨K, top⟩ := h.bound j
    have bounded : BddAbove A := by
      refine ⟨K, ?_⟩
      rintro _ ⟨w, live, rfl⟩
      exact top w (W.anti (Nat.zero_le _) live)
    obtain ⟨_, ⟨w, live, rfl⟩, best⟩ := near_max
      (S := A) ⟨_, v, hv, rfl⟩ bounded (half_pos vp)
    have key := best _ ⟨v, hv, rfl⟩
    exact ⟨2 * (1 - eval w j), by linarith,
      fun y hy => by linarith only [best _ ⟨y, hy, rfl⟩, key], fun _ => ⟨w, live, le_rfl⟩⟩
  choose u pos upper lower using existsOne
  exact ⟨u, pos, upper, lower⟩

def scaled (eval : World → Φ → ℚ) (u : ℕ → Φ → ℚ) (w : World) (i : ℕ × Φ) :=
  max 0 (1 - (1 - eval w i.2) / u i.1 i.2)

def publish (z p : ℚ) := 1 - z * (1 - p)

def readPrice (z p : ℚ) := 1 - (1 - p) / z

def requests (D : ℕ → Φ → Set ℚ) (u : ℕ → Φ → ℚ) (n : ℕ) (i : ℕ × Φ) :=
  {p | n = i.1 → publish (u n i.2) p ∈ D n i.2}

def restore (u : ℕ → Φ → ℚ) : QuoteMap Φ (ℕ × Φ) := ⟨fun n j => (n, j), u⟩

theorem publish_read {z : ℚ} (pos : 0 < z) (p : ℚ) :
    publish z (readPrice z p) = p := by
  unfold publish readPrice
  rw [sub_sub_cancel, mul_div_cancel₀ _ pos.ne', sub_sub_cancel]

theorem Scale.cube (a : Scale W eval u) (h : Limits W eval) (face : Face W eval) :
    Cube W (scaled eval u) where
  unit w hw i := ⟨le_max_left .., max_le zero_le_one (sub_le_self _
    (div_nonneg (sub_nonneg.mpr (h.top w hw i.2)) (a.pos _ _).le))⟩
  near n S ε pos := by
    obtain ⟨w, hw, ok⟩ := face.approx n S Prod.snd (fun i => ε * u i.1 i.2)
      (fun i => mul_pos pos (a.pos ..))
    refine ⟨w, hw, fun i hi => ?_⟩
    unfold scaled
    have bound := (div_le_iff₀ (a.pos ..)).mpr (ok i hi)
    rw [sub_le_comm]
    exact (sub_le_sub_left bound 1).trans (le_max_right ..)

theorem Scale.value (a : Scale W eval u) {w : World} (hw : w ∈ W.atDay n) (j : Φ) :
    scaled eval u w (n, j) = readPrice (u n j) (eval w j) :=
  max_eq_right (sub_nonneg.mpr ((div_le_one (a.pos ..)).mpr (a.upper n j w hw)))

theorem Scale.restore (a : Scale W eval u) (n) (w) (hw : w ∈ W.atDay n) (j : Φ) :
    eval w j = (Risk.restore u).quote n (scaled eval u w) j := by
  change _ = publish (u n j) (scaled eval u w (n, j))
  rw [a.value hw, publish_read (a.pos ..)]

theorem Scale.known (a : Scale W eval u) :
    Known W (scaled eval u) (n, (n, j)) ↔ Known W eval (n, j) := by
  constructor
  · intro old w hw
    change eval w j = 1
    have same : scaled eval u w (n, j) = 1 := old w hw
    rw [a.restore n w hw j]
    simp [Risk.restore, QuoteMap.quote, same]
  intro old w hw
  have same : eval w j = 1 := old w hw
  simp [scaled, same]

theorem Scale.precise (a : Scale W eval u) (ok : Precise W eval D) :
    Precise W (scaled eval u) (requests D u) := by
  obtain ⟨k, accurate⟩ := ok
  refine ⟨k, ?_⟩
  rintro n late ⟨t, j⟩ known ε ep
  by_cases eq : n = t
  · subst t
    have pos := a.pos n j
    obtain ⟨p, fit, close⟩ := accurate n late j (a.known.mp known) _ (mul_pos ep pos)
    refine ⟨readPrice (u n j) p, fun _ => ?_, ?_⟩
    · simpa [publish_read pos] using fit
    rw [readPrice, sub_sub_cancel, abs_div, abs_of_pos pos]
    exact (div_le_iff₀ pos).mpr close
  exact ⟨1, fun e => (eq e).elim, by simpa using ep.le⟩
end Risk

end Rati.LogicalInduction.Compact
