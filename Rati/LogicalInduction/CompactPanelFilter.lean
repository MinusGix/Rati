/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanel

/-!
# One filter of possible rows meeting every individual test

Finite tests need not have a common rational solution. An ultrafilter
keeps them jointly available as each new test is considered. Every
bounded coordinate can then be approximated to arbitrary accuracy,
without taking a limit in the field.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

open Filter

variable {u : Ultrafilter (Φ → ℚ)}

def Trials (u : Ultrafilter (Φ → ℚ)) (s : Set World) (eval : World → Φ → ℚ)
    (r : Φ → ℚ) (a : ℚ) :=
  ∀ q, Spread s eval q 1 → ∀ᶠ p in u, value r q - value p q ≤ a

theorem Test.filter (ok : Test s eval r A a) :
    ∃ u : Ultrafilter (Φ → ℚ), (∀ᶠ p in u, p ∈ A) ∧ Trials u s eval r a := by
  classical
  choose p fit correct using ok
  let v := Ultrafilter.of (atTop : Filter (Finset (Portfolio Φ ℚ)))
  refine ⟨v.map p, Ultrafilter.mem_map.mpr (Eventually.of_forall fit), fun q wide => ?_⟩
  have late : ∀ᶠ F : Finset (Portfolio Φ ℚ) in v, {q} ≤ F :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  exact Ultrafilter.mem_map.mpr (late.mono fun F ge => correct F q
    (ge (mem_singleton_self _)) wide)

theorem Trials.price (h : Trials u s eval r a) (pos : 0 < d) (wide : Spread s eval q d) :
    ∀ᶠ p in u, |value p q - value r q| ≤ a * d := by
  refine ((h _ (wide.normalize pos)).and (h _ (wide.neg.normalize pos))).mono ?_
  rintro p ⟨low, high⟩
  simp only [value_smul, value_neg, inv_mul_eq_div, ← sub_div, div_le_iff₀ pos] at low high
  exact abs_le.mpr ⟨by linarith only [low], by linarith only [high]⟩

def LocalBound {ι : Type*} (v : Ultrafilter ι) (f : ι → ℚ) :=
  ∃ b : ℚ, 0 < b ∧ ∀ᶠ i in v, |f i| ≤ b

theorem LocalBound.const (c : ℚ) : LocalBound u (fun _ => c) :=
  ⟨|c| + 1, by positivity, Eventually.of_forall fun _ => le_add_of_nonneg_right zero_le_one⟩

theorem Trials.bounded_at (h : Trials u s eval r a) {j : Φ}
    (bounded : ∃ K, ∀ w ∈ s, |eval w j| ≤ K) :
    LocalBound u (fun p => p j) := by
  obtain ⟨K, cap⟩ := bounded
  let d := 2 * |K| + 1
  have wide : Spread s eval (Finsupp.single j 1) d := by
    intro w hw v hv
    simp only [value_single, one_mul]
    unfold d
    linarith only [(abs_le.mp (cap w hw)).2, (abs_le.mp (cap v hv)).1, le_abs_self K]
  refine ⟨|r j| + |a * d| + 1, by positivity, ?_⟩
  refine (h.price (show 0 < d by unfold d; positivity) wide).mono fun p high => ?_
  simp only [value_single, one_mul] at high
  linarith only [abs_sub_abs_le_abs_sub (p j) (r j), high, le_abs_self (a * d)]

/-- A bounded rational coordinate can be confined to a short
interval. Use a cut and an approximate maximum of its lower side. -/
theorem LocalBound.close {ι : Type*} {v : Ultrafilter ι} {f : ι → ℚ}
    (h : LocalBound v f) (pos : 0 < ε) :
    ∀ᶠ i in v, ∀ᶠ j in v, |f i - f j| ≤ ε := by
  obtain ⟨b, _, bound⟩ := h
  let S := {x | ∀ᶠ i in v, x ≤ f i}
  have ok : -b ∈ S := bound.mono fun _ le => (abs_le.mp le).1
  have top : BddAbove S := by
    refine ⟨b, fun x (hx : ∀ᶠ i in v, x ≤ f i) => ?_⟩
    obtain ⟨_, le, cap⟩ := (hx.and bound).exists
    exact le.trans (abs_le.mp cap).2
  obtain ⟨a, (low : ∀ᶠ i in v, a ≤ f i), best⟩ := near_max ⟨-b, ok⟩ top (half_pos pos)
  have high : ∀ᶠ i in v, ¬ a + ε ≤ f i :=
    Ultrafilter.eventually_not.mpr fun past => (by linarith only [pos, best _ past])
  exact (low.and high).mono fun i hi =>
    (low.and high).mono fun j hj => abs_le.mpr (by
      constructor <;> linarith only [hi.1, not_le.mp hi.2, hj.1, not_le.mp hj.2])

end Panel

end Rati.LogicalInduction.Compact
