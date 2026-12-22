/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Patterns.Copies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hiding which question is real

I ask several questions. One is real and the others are tests. I expect the answers `r`. An
imitator may have studied me and may use everything that reaches it. It fools me if it answers
every test as expected and the real question differently. No assumption is made about what
imitators are like.
-/

@[expose] public section

namespace Rati.Patterns
open Finset

variable {Q A V O W : Type*}

/-- Every test is answered as expected, and the real question `z` is not. -/
def Fooled (r s : Q → A) (z : Q) : Prop := s z ≠ r z ∧ ∀ q, q ≠ z → s q = r q

/-- The questions answered unexpectedly are the real one and nothing else. -/
theorem fooled_iff (r s : Q → A) (z : Q) : Fooled r s z ↔ ∀ q, s q ≠ r q ↔ q = z := by
  constructor
  · rintro ⟨here, others⟩ q
    exact ⟨fun h => by_contra fun ne => h (others q ne), fun h => h ▸ here⟩
  · exact fun h => ⟨(h z).mpr rfl, fun q ne => by_contra fun d => ne ((h q).mp d)⟩

/-- The same answers cannot fool me about two different questions. -/
theorem Fooled.unique {r s : Q → A} {y z : Q} (hy : Fooled r s y) (hz : Fooled r s z) : y = z :=
  ((fooled_iff r s z).mp hz y).mp hy.1

/-! ## Fooling is guessing -/

/-- **From any imitator we can read off a guess that is right whenever it fools me.** Here `view w`
is all that reaches the imitator in the world `w`, and `real w` is the real question. -/
theorem guess_of_imitator [Nonempty Q] (view : W → V) (real : W → Q) (r : Q → A)
    (s : V → Q → A) :
    ∃ guess : V → Q, ∀ w, Fooled r (s (view w)) (real w) → guess (view w) = real w := by
  classical
  refine ⟨fun v => if h : ∃ z, Fooled r (s v) z then h.choose else Classical.arbitrary Q,
    fun w h => ?_⟩
  have e : ∃ z, Fooled r (s (view w)) z := ⟨_, h⟩
  simp only [e, dite_true]
  exact e.choose_spec.unique h

/-- **And every guess gives an imitator that fools me exactly when the guess is right.** -/
theorem imitator_of_guess [Nontrivial A] (view : W → V) (real : W → Q) (r : Q → A)
    (guess : V → Q) :
    ∃ s : V → Q → A, ∀ w, Fooled r (s (view w)) (real w) ↔ guess (view w) = real w := by
  classical
  choose other differs using fun a : A => exists_ne a
  refine ⟨fun v q => if q = guess v then other (r q) else r q, fun w => ?_⟩
  rw [fooled_iff]
  have e (q) : (if q = guess (view w) then other (r q) else r q) ≠ r q ↔ q = guess (view w) := by
    split_ifs with h <;> simp [h, differs]
  simp only [e]
  exact ⟨fun h => (h _).mp rfl, fun h q => by rw [h]⟩

/-- When questions come one at a time, the imitator answers from what has reached it so far. Then
fooling me is the same as an alarm that uses only this and rings at the real question alone. -/
theorem alarm_iff [Nontrivial A] (seen : Q → W → O) (real : W → Q) (r : Q → A) (F : Set W) :
    (∃ s : Q → O → A, ∀ w, Fooled r (fun q => s q (seen q w)) (real w) ↔ w ∈ F) ↔
      ∃ ring : Q → O → Prop, ∀ w, (∀ q, ring q (seen q w) ↔ q = real w) ↔ w ∈ F := by
  classical
  constructor
  · rintro ⟨s, h⟩
    exact ⟨fun q o => s q o ≠ r q, fun w => by rw [← h w, fooled_iff]⟩
  · rintro ⟨ring, h⟩
    choose other differs using fun a : A => exists_ne a
    refine ⟨fun q o => if ring q o then other (r q) else r q, fun w => ?_⟩
    rw [← h w, fooled_iff]
    refine forall_congr' fun q => iff_congr ?_ Iff.rfl
    by_cases c : ring q (seen q w) <;> simp [c, differs]

/-! ## How much a leak is worth -/

open Classical in
/-- Draw the real question evenly. Let `p z v` be the chance that `v` reaches the imitator when `z`
is real, and `p₀` any fixed law to compare with. I am fooled at most once in as many times as there
are questions, plus the average amount by which `p z` exceeds `p₀`. -/
theorem leak_bound [Fintype Q] [Nonempty Q] [Fintype V] (p : Q → V → ℚ) (p₀ : V → ℚ)
    (nonneg : ∀ v, 0 ≤ p₀ v) (total : ∑ v, p₀ v = 1) (r : Q → A) (s : V → Q → A) :
    (∑ z, ∑ v, if Fooled r (s v) z then p z v else 0) / Fintype.card Q ≤
      1 / Fintype.card Q + (∑ z, ∑ v, max (p z v - p₀ v) 0) / Fintype.card Q := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have once (v) : (∑ z, if Fooled r (s v) z then p₀ v else 0) ≤ p₀ v := by
    by_cases h : ∃ z, Fooled r (s v) z
    · obtain ⟨z, hz⟩ := h
      rw [sum_eq_single z]
      · simp [hz]
      · intro y _ ne
        exact ite_eq_right fun hy => ne (hy.unique hz)
      · simp
    · push Not at h
      simpa [h] using nonneg v
  calc
    _ ≤ ∑ z, ∑ v, ((if Fooled r (s v) z then p₀ v else 0) + max (p z v - p₀ v) 0) := by
      refine sum_le_sum fun z _ => sum_le_sum fun v _ => ?_
      split_ifs
      · linarith [le_max_left (p z v - p₀ v) 0]
      · simp
    _ = (∑ v, ∑ z, if Fooled r (s v) z then p₀ v else 0) +
        ∑ z, ∑ v, max (p z v - p₀ v) 0 := by
      simp only [sum_add_distrib]
      rw [sum_comm]
    _ ≤ _ := by
      have := sum_le_sum fun v (_ : v ∈ univ) => once v
      rw [total] at this
      linarith

/-- If the place `p` that settles which question is real cannot reach the imitator before all
answers are in, then at most one choice of the real question lets it fool me. -/
theorem out_of_reach {P : Type*} [DecidableEq P] {near : P → Set P} {L : Law P V}
    (hL : L.Local near) {t : ℕ} {n p : P} (far : p ∉ reach near t n) (x : P → V)
    (real : V → Q) (r : Q → A) (answers : V → Q → A) {c d : V}
    (hc : Fooled r (answers (L.run t (Function.update x p c) n)) (real c))
    (hd : Fooled r (answers (L.run t (Function.update x p d) n)) (real d)) : real c = real d := by
  have same : L.run t (Function.update x p c) n = L.run t (Function.update x p d) n :=
    run_eq_of_reach hL fun q hq => by
      have : q ≠ p := fun e => far (e ▸ hq)
      simp [Function.update_of_ne this]
  rw [same] at hc
  exact hc.unique hd

/-! ## Dealing with someone unknown -/

open Classical in
/-- **I help whoever passes every test. Helping costs `g` and being helped is worth `v`.** Whoever
they are, my average result is exactly `v - g` for each one who passes, less `v` times the chance
of being fooled. -/
theorem dealing [Fintype W] (weight : W → ℚ) (real : W → Q) (answer : W → Q → Bool) (v g : ℚ) :
    (∑ w, if ∀ q, q ≠ real w → answer w q = true
      then weight w * help v g true (answer w (real w)) else 0) =
    (v - g) * (∑ w, if ∀ q, q ≠ real w → answer w q = true then weight w else 0) -
      v * ∑ w, if Fooled (fun _ => true) (answer w) (real w) then weight w else 0 := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases pass : ∀ q, q ≠ real w → answer w q = true
  · have f : Fooled (fun _ => true) (answer w) (real w) ↔ answer w (real w) = false := by
      rw [Fooled, and_iff_left pass, ne_eq, Bool.not_eq_true]
    rw [ite_eq_left pass, ite_eq_left pass]
    cases h : answer w (real w) <;> simp [f, h, help] <;> ring
  · have f : ¬ Fooled (fun _ => true) (answer w) (real w) := fun h => pass h.2
    rw [ite_eq_right pass, ite_eq_right pass, ite_eq_right f]
    ring

end Rati.Patterns
