/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PatternSplit
import Rati.Condensation.SlotResponse
import Rati.Condensation.RoundedResponse

/-!
# Uniform bounds on the response to one fallback term

Only finitely many local weights and factors occur. The constant
may depend on the source, the label and the interpolation block.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus Filter
variable {I E D K Y : Type} [Fintype I] [Fintype D] [Fintype E] [DecidableEq K] [Fintype Y]
    {κ : Law D} {σ : Law E} {P : Spectrum κ K}
    {N t : ℕ} {ε C L : ℝ} {S : Set ℝ} {p : Y → ℝ}
    {B : LocalBlock σ P S N ε I}

structure Control (B : LocalBlock σ P S N ε I) (p : Y → ℝ) (C L : ℝ) : Prop where
  one : 1 ≤ L
  atoms : (Fintype.card I : ℝ) ≤ L
  terms : (Fintype.card Y : ℝ) ≤ L
  cost : C ≤ L
  weights : ∀ x i, ‖B.u x i‖ ≤ L
  values : ∀ i y, ‖act (B.mark i) (p y)‖ ≤ L

theorem control (B : LocalBlock σ P S N ε I) (p : Y → ℝ) (C : ℝ) :
    ∃ L, Control B p C L := by
  have v : ∀ᶠ L : ℝ in atTop, ∀ x i, ‖B.u x i‖ ≤ L :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have h : ∀ᶠ L : ℝ in atTop, ∀ i y, ‖act (B.mark i) (p y)‖ ≤ L :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  suffices ∀ᶠ L : ℝ in atTop, Control B p C L from this.exists
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Fintype.card I : ℝ),
    eventually_ge_atTop (Fintype.card Y : ℝ),eventually_ge_atTop C,v,h] with L a b c d e f
  exact ⟨a,b,c,d,e,f⟩

def fallback (i : I → Aut) (p : Y → ℝ) (G : (Slot t → I) → ℂ) (a : Slot t → Y)
    (x : Slot t → I) := G x * ∏ j, act (i (x j)) (p (a j))

namespace Control
variable (h : Control B p C L)
include h

theorem pos : 0 < L := zero_lt_one.trans_le h.one

theorem count (t : ℕ) : (Fintype.card (Slot t → Y) : ℝ) ≤ L^(16*t) :=
  (count_slots h.terms).trans (pow_le_pow_right₀ h.one (by omega))

theorem bound (n : 0 ≤ C) {G : (Slot t → I) → ℂ} (g : ∀ x, ‖G x‖ ≤ C ^ t)
    (w : Slot t → Fin B.size → E) (a : Slot t → Y) :
    ‖response (B.u ∘ w) (fallback B.mark p G a)‖ ≤ L^(26*t) := by
  have u := h.pos.le
  have m := tensor_bound (B.u ∘ w) (fun v i => h.weights (w v) i)
  have l (x : Slot t → I) : ‖fallback B.mark p G a x‖ ≤ L^(10*t) := by
    rw [fallback,norm_mul]
    have y : ‖G x‖ ≤ L^(2*t) :=
      ((g x).trans (pow_le_pow_left₀ n h.cost _)).trans (pow_le_pow_right₀ h.one (by omega))
    rw [show 10*t = 2*t + 8*t by omega,pow_add]
    exact mul_le_mul y (pow_bound h.one le_rfl _ fun _ => h.values _ _) (norm_nonneg _)
      (pow_nonneg u _)
  unfold response
  rw [show 26*t = 8*t + (8*t + 10*t) by omega,pow_add,pow_add]
  refine sum_bound (by positivity) (fun x => ?_) (count_slots h.atoms)
  rw [norm_mul]
  exact mul_le_mul (m _) (l _) (norm_nonneg _) (pow_nonneg u _)

end Control

end Rati.Condensation.Law.Marginal.Arithmetic
