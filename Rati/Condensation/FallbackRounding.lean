/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FallbackBounds
import Rati.Condensation.ProfileExpansion

/-!
# Rounding one arbitrary table behind the comparison test

The coefficient sizes do not enter. Each term has a real response
on the source grid, and the fallback weight vanishes where exact
agreement with the original table is required.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
variable {I E D K Y : Type} [Fintype I] [Fintype D] [Fintype E] [DecidableEq K] [Fintype Y]
    {κ : Law D} {σ : Law E} {P : Spectrum κ K}
    {N t r b : ℕ} {ε C L : ℝ} {A : Set ℝ} {p : Y → ℝ}
    {B : LocalBlock σ P (products A (2048 + 1)) N ε I}
    {F : (Slot t → K) → ℂ} {G U : (Slot t → I) → ℂ}

open scoped Pointwise in
omit [Fintype Y] in
theorem Split.grid (h : Split A B.mark P r C F G U) (q : ∀ a, p a ∈ A)
    (a : Slot t → Y) (w : Slot t → Fin B.size → E) :
    Mesh (N ^ (B.precision * 8 * t)) (response (B.u ∘ w) (fallback B.mark p U a)) := by
  have z : pureTerm B.mark (p ∘ a) ∈ forms A B.mark (fun _ => 1) :=
    forms.term fun v => by rw [products,pow_one]; exact Set.mem_insert_of_mem _ (q _)
  exact B.slot_grid (forms.mul h.fall z) w

theorem Split.round (h : Split A B.mark P r C F G U) [Finite K]
    (l : Control B p C L) (u : 0 ≤ C) (n : 0 < N) (q : ∀ a, p a ∈ A)
    {v : Y → K → ℂ} (z : ∀ i k, ∑ y, act i (p y) * v y k = hit (P.node i) k)
    (e : L ^ (16 * t) * (((N ^ (b * t) : ℕ) : ℝ)⁻¹ * L ^ (26 * t)) ≤ (1 / 4 : ℝ) ^ t) :
    ∃ R : (Slot t → I) → ℂ,
      (∀ x j, Tolerates r x j → R x = F (P.node ∘ B.mark ∘ x)) ∧
      ∀ w : Slot t → Fin B.size → E,
        Mesh (N ^ ((b + B.precision * 8) * t)) (response (B.u ∘ w) R) ∧
        |(response (B.u ∘ w) R).re -
          (response (B.u ∘ w) (fun x => F (P.node ∘ B.mark ∘ x))).re| ≤ (1/4 : ℝ)^t := by
  obtain ⟨c,y⟩ := expand_table (π := P.node ∘ B.mark) (i := B.mark) (p := p)
    (v := v) (fun j => z (B.mark j)) F
  let f := fallback B.mark p U
  have d (x) : F (P.node ∘ B.mark ∘ x) = G x + ∑ a, c a * f a x := by
    refine (h.identity x).symm.trans (congrArg (G x + ·) ?_)
    change U x * F ((P.node ∘ B.mark) ∘ x) = _
    rw [y,mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm ..
  let M := N ^ (b*t)
  have m : 0 < M := pow_pos n _
  refine ⟨fun x => G x + ∑ a, snap M (c a) * f a x,fun x j s => ?_,fun w => ?_⟩
  · rw [d]
    simp only [f,fallback,h.zero x j s,zero_mul,mul_zero,sum_const_zero]
  have g (a) := h.grid q a w
  rw [show (fun x => F (P.node ∘ B.mark ∘ x)) = _ from funext d]
  simp only [response_add,response_sum,response_mul]
  constructor
  · rw [add_mul,pow_add]
    exact ((B.slot_grid h.main w).scale (dvd_mul_left _ _)).add
      (Mesh.sum fun a _ => (snap_grid m _).mul (g a))
  rw [real_error M _ c _ (fun a => (g a).real (pow_pos n _))]
  have := l.pos
  refine (Complex.abs_re_le_norm _).trans ((sum_bound (by positivity)
    (fun a => ?_) (l.count t)).trans e)
  rw [norm_mul]
  exact mul_le_mul (snap_error m _) (l.bound u h.bound w a) (norm_nonneg _) (by positivity)

end Rati.Condensation.Law.Marginal.Arithmetic
