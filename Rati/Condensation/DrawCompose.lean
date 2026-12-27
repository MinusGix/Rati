/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DrawCondition

/-!
# Composition multiplies the first order at which dependence can occur
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Function
variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]
    {μ : Law E} {κ : Law D} {ν : Law F}
    {n m k r s : ℕ} {f : (Fin m → E) → D}
    {j : Fin m → Fin n} {A : Finset (Fin n)}

/-- If the first layer hides r letters and the second hides s
draws, a test must touch at least (r+1)(s+1) letters to affect the result. -/
theorem IsolatedDraw.comp {g : (Fin k → D) → F} (a : IsolatedDraw μ κ r f)
    (b : IsolatedDraw κ ν s g) {ι : Fin k → Fin m → Fin n} (u : Injective (uncurry ι))
    {t : ℕ} (l : t < (s + 1) * (r + 1)) :
    IsolatedDraw μ ν t (fun x => g (fun i => f (view (ι i) x))) := by
  intro y A p v d
  obtain ⟨w, z, h⟩ := a.pull_test u d
  have k : (exposed ι r A).card ≤ s := Nat.le_of_lt_succ
    (Nat.lt_of_mul_lt_mul_right ((exposed_card u).trans_lt (p.trans_lt l)))
  exact (h (fun x => hit y (g x) - ν.p y)).trans (b y k w z)

theorem IsolatedDraw.join {g : (Fin k → D) → F} (a : IsolatedDraw μ κ r f)
    (b : IsolatedDraw κ ν s g) {t : ℕ} (l : t < (s + 1) * (r + 1)) :
    ∃ h : (Fin (k * m) → E) → F, IsolatedDraw μ ν t h :=
  ⟨_, a.comp b (ι := fun i j => finProdFinEquiv (i, j)) finProdFinEquiv.injective l⟩

/-- A single copy hiding one input bootstraps to all powers of two. -/
theorem IsolatedDraw.iterate {g : (Fin m → E) → E} (a : IsolatedDraw μ μ 1 g) (d : ℕ) :
    ∃ h : (Fin (m ^ d) → E) → E, IsolatedDraw μ μ (2 ^ d - 1) h := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨_, IsolatedDraw.one μ⟩
  | succ d ih =>
    obtain ⟨h, b⟩ := ih
    rw [pow_succ]
    apply a.join b
    have e : 0 < 2 ^ d := by positivity
    rw [pow_succ, Nat.sub_add_cancel e]
    omega

end Rati.Condensation.Law.Marginal
