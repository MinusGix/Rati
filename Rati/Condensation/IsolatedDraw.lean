/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TestOverlap

/-!
# A deterministic random draw with exact local independence
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Function
variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]
    {μ : Law E} {κ : Law D} {ν : Law F}
    {n m k r s : ℕ} {f : (Fin m → E) → D}
    {j : Fin m → Fin n} {A : Finset (Fin n)}

open Classical in
/-- Indicator for a prescribed outcome. -/
def hit (a b : D) : ℝ := if b = a then 1 else 0

/-- A deterministic draw from one row of a channel. The row can
assign zero probability to some of the labels. -/
def IsolatedRow (μ : Law E) (q : D → ℝ) (r : ℕ) (f : (Fin m → E) → D) :=
  ∀ d, Centered (fun _ => μ) r (fun w => hit d (f w) - q d)

/-- A deterministic draw with law κ independent of every
input tuple of length at most r. -/
def IsolatedDraw (μ : Law E) (κ : Law D) (r : ℕ) (f : (Fin m → E) → D) :=
  IsolatedRow μ κ.p r f

theorem IsolatedDraw.mono (a : IsolatedDraw μ κ r f) (b : s ≤ r) :
    IsolatedDraw μ κ s f :=
  fun d _ h => a d (h.trans b)

theorem IsolatedDraw.test (a : IsolatedDraw μ κ r f) (l : Injective j)
    {v : (Fin n → E) → ℝ} (u : Uses A v) (b : (touched j A).card ≤ r) (d : D) :
    (μ.iid n).p.expect (fun w => hit d (f (view j w)) * v w) =
      κ.p d * (μ.iid n).p.expect v := by
  have h := (a d).overlap l u b
  simp only [sub_mul, ProbDist.expect_sub, ProbDist.expect_const_mul] at h
  exact sub_eq_zero.mp h

theorem IsolatedDraw.push (a : IsolatedDraw μ κ r f) : (μ.iid m).Push κ f := by
  classical
  intro d
  have e := (a d) (s := ∅) (by simp) (fun _ => 1) (by intro _ _ _; rfl)
  simp only [mul_one, ProbDist.expect_sub, ProbDist.expect_const, sub_eq_zero] at e
  simpa [ProbDist.expect, hit, mass, mul_ite, tensor_apply, iid_apply] using e

theorem IsolatedDraw.zero (p : (μ.iid m).Push κ f) : IsolatedDraw μ κ 0 f := by
  classical
  intro d A l v u
  have s : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero l)
  subst A
  obtain ⟨w⟩ := (μ.iid m).nonempty
  have z : v = fun _ => v w := funext fun _ => u (by simp)
  have e : (μ.iid m).p.expect (fun w => hit d (f w)) = κ.p d := by
    simpa [hit, ProbDist.expect, mass, mul_ite] using p d
  rw [z, ProbDist.expect_mul_const, ProbDist.expect_sub, ProbDist.expect_const]
  change ((μ.iid m).p.expect (fun w => hit d (f w)) - κ.p d) * v w = 0
  rw [e, sub_self, zero_mul]

theorem IsolatedDraw.one (μ : Law E) : IsolatedDraw μ μ 0 (fun w : Fin 1 → E => w 0) :=
  .zero (μ.iid_at 1 0)

end Rati.Condensation.Law.Marginal
