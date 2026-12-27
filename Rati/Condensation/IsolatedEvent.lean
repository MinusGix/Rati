/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RowDivisibility
import Rati.Condensation.HistogramBias

/-!
# Fixing a letter leaves a deterministic event independent of the other inspected inputs
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Function Marginal
variable {E : Type} [Fintype E] {μ : Law E} {n r : ℕ} {q : ℝ}

/-- A deterministic event of probability q independent of
every choice of at most r input positions. -/
def IsolatedEvent (μ : Law E) (n r : ℕ) (q : ℝ) :=
  ∃ f : (Fin n → E) → Bool,
    Centered (fun _ => μ) r (fun w => (if f w then 1 else 0) - q)

theorem Marginal.Centered.tail {f : (Fin (n + 1) → E) → ℝ} {g : (Fin n → E) → ℝ}
    (a : Centered (fun _ => μ) r f) (e : ∀ w u, f (prepend E n (w, u)) = g w) :
    Centered (fun _ => μ) r g := by
  intro A k v u
  let t := fun w : Fin (n + 1) → E => v (w ∘ Fin.succ)
  have h : Uses (A.map (Fin.succEmb n)) t := fun _ _ p =>
    u (fun i b => p _ (Finset.mem_map_of_mem _ b))
  have y := a (by rwa [Finset.card_map] : (A.map (Fin.succEmb n)).card ≤ r) t h
  have z := ((μ.iid_prepend n).expect (fun w => f w * t w)).trans y
  change ((μ.iid n).prod μ).p.expect (fun w =>
    f (prepend E n w) * t (prepend E n w)) = 0 at z
  rw [prod_expect] at z
  refine Eq.trans ?_ z
  refine (μ.iid n).p.expect_congr fun w => ?_
  simp only [e, t, comp_def, prepend_succ, ProbDist.expect_const]

variable {G J D : Type} [Fintype G] [Fintype J] {ρ : Law G} {σ : Law J}
    {j : G → J} {t : G → D} {d : (Fin (n + 1) → J) → Fin (n + 1) → D}

open Classical in
theorem Marginal.Tuples.centered_head
    (a : Tuples (σ.iid (n + 1)) (fun w i => (w i, d w i)) ρ (fun z => (j z, t z)) (r + 1))
    {x : J} {y : D} (b : ρ.mass (fun z => (j z, t z)) (x, y) = q * ρ.mass j x) :
    Centered (fun _ => σ) r (fun w =>
      (if d (prepend J n (w, x)) 0 = y then (1 : ℝ) else 0) - q) := by
  classical
  let f := fun v => (if v = y then (1:ℝ) else 0) - q
  have e : ρ.p.expect (fun z => if j z = x then f (t z) else 0) = 0 := by
    rw [← sub_eq_zero] at b
    refine Eq.trans ?_ b
    rw [ProbDist.expect, mass, mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases u : j z = x <;> by_cases w : t z = y <;> simp [f, u, w] <;> ring
  apply (TwoReader.Experiment.row_centered a 0 x (f := f) e).tail
  intro w u
  have p : update (prepend J n (w, u)) 0 x = prepend J n (w, x) := by
    funext i
    cases i using Fin.cases <;> simp
  simp [p, f]

theorem Marginal.Tuples.isolated
    (a : Tuples (σ.iid (n + 1)) (fun w i => (w i, d w i)) ρ (fun z => (j z, t z)) (r + 1))
    {x : J} {y : D} (b : ρ.mass (fun z => (j z, t z)) (x, y) = q * ρ.mass j x) :
    σ.IsolatedEvent n r q := by
  classical
  refine ⟨fun w => decide (d (prepend J n (w, x)) 0 = y), ?_⟩
  simpa only [decide_eq_true_eq] using a.centered_head b

end Rati.Condensation.Law
