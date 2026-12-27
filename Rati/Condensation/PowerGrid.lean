/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedEvaluations
import Rati.Condensation.OrthogonalBlocks
import Rati.Condensation.DrawCondition

/-!
# Dyadic estimators of powers with exact local means

The values may be signed. The approximation is pointwise, while the
conditional means on any r fixed inputs are exact. A single block and
a common binary denominator serve all the requested powers.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset BitPoly

variable {E F : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {m n j k d b r t : ℕ} {p z : ℝ}

structure Estimate (μ : Law E) (r b : ℕ) (z ε : ℝ) (v : (Fin m → E) → ℝ) : Prop where
  grid : ∀ w, OnGrid b (v w)
  error : ∀ w, |v w - z| ≤ ε
  exact_mean : OrthogonalBelow μ (r + 1) (fun w => v w - z)

/-- Input count and fair-bit precision are both linear in t. The t
moments are approximated simultaneously, with exact means after fixing
up to t coordinates. -/
def PowerGrid (μ : Law E) (p : ℝ) :=
  ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, 0 < t → ∃ m ≤ C*t, ∃ v : ℕ → (Fin m → E) → ℝ,
    ∀ j ≤ t, Estimate μ t (C*t) (p^j) (1 / 2^t) (v j)

theorem Estimate.const (h : OnGrid b z) (μ : Law E) {ε : ℝ} (l : 0 ≤ ε) :
    Estimate (m := m) μ r b z ε (fun _ => z) := by
  refine ⟨fun _ => h,fun _ => by simpa using l,?_⟩
  simpa only [sub_self] using (OrthogonalBelow.zero (m := m) (μ := μ) (k := r+1))

theorem PowerGrid.half (μ : Law E) : PowerGrid μ (1/2) := by
  refine ⟨1,by decide,fun t _ => ⟨0, Nat.zero_le _, fun j _ => (1/2)^j,fun j l => ?_⟩⟩
  simp only [one_mul,div_pow,one_pow]
  exact Estimate.const ((OnGrid.unit j).mono l) μ (show 0 ≤ (1:ℝ)/2^t by positivity)

theorem OrthogonalBelow.from_draw {z : (Fin n → F) → ℝ} (h : OrthogonalBelow ν k z)
    {f : (Fin m → E) → F} (u : (μ.iid m).Push ν f) :
    OrthogonalBelow μ k (fun w : Fin (n*m) → E =>
      z (fun i => f (view (fun j => finProdFinEquiv (i,j)) w))) := by
  intro A l v a
  let ι (i : Fin n) (j : Fin m) := finProdFinEquiv (i,j)
  have g : Injective (uncurry ι) := finProdFinEquiv.injective
  obtain ⟨y, e, b⟩ := (IsolatedDraw.zero u).pull_test g a
  have c : (exposed ι 0 A).card ≤ A.card := by simpa using exposed_card (r := 0) (A := A) g
  exact (b z).trans (h (c.trans_lt l) y e)

/-- Each inspected raw input touches at most one of the disjoint draws. -/
theorem PowerGrid.from_draw (h : PowerGrid ν p)
    {f : (Fin m → E) → F} (u : (μ.iid m).Push ν f) : PowerGrid μ p := by
  obtain ⟨C,s,v⟩ := h
  refine ⟨C*(m+1), by positivity, fun t ht => ?_⟩
  obtain ⟨n,l,g,a⟩ := v t ht
  have le : C*t*(m+1) = C*(m+1)*t := by ring
  refine ⟨n*m,(Nat.mul_le_mul l (Nat.le_succ m)).trans_eq le,
    fun j w => g j (fun i => f (view (fun b => finProdFinEquiv (i,b)) w)),fun j e => ?_⟩
  exact ⟨fun _ => ((a j e).grid _).mono ((Nat.le_mul_of_pos_right _
    (Nat.succ_pos m)).trans_eq le), fun _ => (a j e).error _, (a j e).exact_mean.from_draw u⟩

/-- Freeze the first block while averaging the second. The first block
may choose a different exact estimator on every word. -/
theorem OrthogonalBelow.substitute {f : (Fin m → E) → ℝ}
    {g : (Fin m → E) → (Fin n → E) → ℝ} (a : OrthogonalBelow μ k f)
    (h : ∀ x, OrthogonalBelow μ k (fun y => g x y - f x)) :
    OrthogonalBelow μ k (fun w : Fin (m+n) → E =>
      g (w ∘ firstBlock m n) (w ∘ lastBlock m n)) := by
  intro A l v u
  have e := (a.pad n) l v u
  rw [← (μ.iid_append m n).mean, prod_expect] at e ⊢
  simp only [append_first,append_last] at e ⊢
  refine Eq.trans ((μ.iid m).p.expect_congr fun x => ?_) e
  have le := touched_blocks A
  have r := h x (s := touched (lastBlock m n) A) (by omega) _ (u.lastBlock x)
  simpa only [sub_mul,ProbDist.expect_sub,sub_eq_zero] using r

end Rati.Condensation.Law.Marginal
