/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HiddenSample
import Rati.Condensation.MomentSampler
import Rati.Condensation.MomentBasis

/-!
# Sampling an exact word from the power estimates and one hidden seed
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open BitPoly BitMoments

variable {E D : Type} [Fintype E] [Fintype D]
    {μ : Law E} {σ : Law Bool} {α : Law D}
    {n m k r b t : ℕ}

theorem BitMoments.Budget.combine (h : Budget σ n r t) (l : 6 * t ≤ b)
    (p : α.IsUniform) (a : Fintype.card D = 2 ^ b)
    {v : ℕ → (Fin m → E) → ℝ}
    (q : ∀ j ≤ 6 * t, Estimate μ (6 * t) b (σ.p true ^ j) (1 / 2 ^ (6 * t)) (v j))
    {f : (Fin k → E) → D} (g : IsolatedDraw μ α r f) :
    ∃ F : (Fin (m + k) → E) → Fin n → Bool, SeparateTuples μ σ r r F := by
  let y (i : ℕ) (x : Fin m → E) := if i = 0 then 1 else v i x
  have u (i) (w : i ≤ r) : Estimate μ r b (σ.p true ^ i) (1 / 2 ^ (6 * t)) (y i) := by
    by_cases e : i = 0
    · subst i
      simp only [y,↓reduceIte,pow_zero]
      exact Estimate.const .one _ (by positivity)
    have l := h.order
    simpa only [y,e,↓reduceIte] using (q i (by omega)).mono (s := r) (by omega) le_rfl le_rfl
  have ex (x : Fin m → E) := h.sample (z := fun i => y i x) l p a (by simp [y])
    (fun i u' => (u i u').grid x) (fun i u' => (u i u').error x)
  choose T z using ex
  refine ⟨fun w => T (w ∘ firstBlock m k) (f (w ∘ lastBlock m k)),BitMoments.complete ?_⟩
  intro A b
  exact estimated_sample (g := fun x d => allOn A (T x d))
    (u A.card b).exact_mean g (fun x => z x A b)

end Rati.Condensation.Law.Marginal
