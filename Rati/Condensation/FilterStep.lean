/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FilterPrecision

/-!
# Passing power estimates through a square root

On the first block take a truncated product at each of two opposite
slopes. A common second block implements their sum using estimates
for powers of the squared bias.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open BitPoly
namespace SignedFilter

variable {σ : Law Bool} {d b j m t u : ℕ}

theorem step (o : Odd d) (z : σ.p true ^ d * σ.p true = 1 / 2)
    (l : 0 < t) (h : 53 * t ≤ u) (k : j + 24 * t * d ≤ u)
    {v : ℕ → (Fin m → Bool) → ℝ}
    (q : ∀ i ≤ u, Estimate σ u b ((σ.p true ^ 2) ^ i) (1 / 2 ^ u) (v i)) :
    ∃ w : (Fin (24 * t + m) → Bool) → ℝ,
      Estimate σ t (77 * t + b) (σ.p true ^ j) (1 / 2 ^ t) w := by
  let p := σ.p true
  have y : p ∈ Icc (0 : ℝ) 1 := ⟨(σ.pos true).le,σ.p.le_one _⟩
  have s : p ^ d ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg y.1 _, pow_le_one₀ y.1 y.2⟩
  obtain ⟨a,g,r,wBefore,e⟩ := OnGrid.down (53*t) (pow_nonneg y.1 j)
  have c : a ∈ Icc (0 : ℝ) 1 := ⟨r,wBefore.trans (pow_le_one₀ y.1 y.2)⟩
  let F := correct p (p^d) a j t (n := 24*t)
  have lift (x : Fin (24*t) → Bool) : ∃ f : (Fin m → Bool) → ℝ,
      Estimate σ t (77 * t + b) (F x) (2 * (2 * 2 ^ (2 * (24*t))) * (1 / 2^u)) f := by
    have A := (corrected_pair (p := p) o g c j t x).replace
      (show 0 ≤ (1:ℝ) / 2^u by positivity) (fun i a => q i (a.trans k))
    obtain ⟨f,a'⟩ := A
    refine ⟨fun w => a + f w, (a'.shift (g.mono (by omega))).mono ?_ ?_ le_rfl⟩ <;> omega
  choose f e' using lift
  refine ⟨fun w => f (w ∘ firstBlock (24*t) m) (w ∘ lastBlock (24*t) m),
    fun _ => (e' _).grid _, fun w => ?_, ?_⟩
  · let x := w ∘ firstBlock (24*t) m
    exact (abs_sub_le _ (F x) _).trans
      ((add_le_add ((e' x).error _) (correct_error y s r wBefore e x)).trans (total_error l h))
  have a' := correct_mean z (n := 24*t) (r := t) (by omega) j a
  apply a'.substitute (g := fun x y => f x y - p^j)
  intro x
  change OrthogonalBelow σ _ (fun w => f x w - p^j - (F x - p^j))
  simpa only [sub_sub_sub_cancel_right] using (e' x).exact_mean

end SignedFilter

/-- For p^(d+1) = 1/2 with d odd, the opposite slope is available
as a power of p. -/
theorem PowerGrid.square_root {σ : Law Bool} {d : ℕ}
    (o : Odd d) (z : σ.p true ^ d * σ.p true = 1 / 2)
    (h : PowerGrid σ (σ.p true ^ 2)) : PowerGrid σ (σ.p true) := by
  obtain ⟨C,c,h⟩ := h
  let L := 53 + 24*d
  refine ⟨77+C*L, by positivity,fun t l => ?_⟩
  have k : 53*t ≤ L*t := Nat.mul_le_mul_right t (Nat.le_add_right _ _)
  obtain ⟨m,b,v,q⟩ := h (L*t) (lt_of_lt_of_le (by positivity) k)
  have step (j : ℕ) (u : j ≤ t) : ∃ w : (Fin (24 * t + m) → Bool) → ℝ,
      Estimate σ t (77*t+C*(L*t)) (σ.p true ^ j) (1 / 2 ^ t) w := by
    apply SignedFilter.step o z l k _ q
    rw [show L*t = 53*t + 24*t*d by unfold L; ring]
    omega
  choose! f a using step
  rw [Nat.add_mul, Nat.mul_assoc]
  exact ⟨24*t + m, by omega, f, a⟩

end Rati.Condensation.Law.Marginal
