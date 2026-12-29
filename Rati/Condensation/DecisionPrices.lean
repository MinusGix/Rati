/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DecisionTransfer
import Rati.Learning.DesignPrices

/-!
# One set of prices certifies the optimal decision guarantee

Strictly above the least storage rate, the same decision
witness works even outside the budget. Account for the two
readers and their union at three fixed nonnegative prices.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Rati.Learning Law

open Channel
variable {E X D : Type} [Fintype E] [Fintype D] [Nonempty D]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {v t : ℝ}

def adjustment (c : Option Bool → ℝ) (v : ℝ) (p : Option Bool → ℝ) :=
  ∑ i, c i * (p i - v)

structure Support (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (v t : ℝ)
    (c : Option Bool → ℝ) (π : ProbDist E ℝ) (u : E → D → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  bounded : UnitPayoff u
  lower : ∀ {B : Type} [Fintype B] (L : Channel E B ℝ) (p : Option Bool → ℝ),
    Allocated μ x L p →
      t ≤ K.bayesValue π u - L.bayesValue π u + adjustment c v p

theorem prices (K : Channel E D ℝ) (b : singleRate μ x < v) :
    ∃ c π u, Support μ x K v (minimumError μ x K v) c π u := by
  classical
  have : Nonempty E := μ.nonempty
  have slack : ∃ L : Channel E D ℝ, ∃ p, Allocated μ x L p ∧ ∀ i, p i < v := by
    obtain ⟨_,l,_,_⟩ := (Region.via (K:=K) (region_one.mpr le_rfl))
    exact ⟨_,_,allocated_iff.mpr l,fun _ => b⟩
  have lower (L : Channel E D ℝ) (p) (l : Allocated μ x L p) (h : p ≤ fun _ => v) :
      minimumError μ x K v ≤ L.deficiency K := by
    obtain ⟨F,B,i,j,ν,z,q,s,c,r⟩ := l
    refine (least_error K b.le).2 ⟨F,B,i,j,ν,z,q,s,(costs_le s q).mp (c.trans h),?_⟩
    simpa only [zero_add] using (simulates_zero.mpr r).trans (best_simulation L K).1
  obtain ⟨c,π,u,g,a,r⟩ := (allocated_convex μ x).priced_task
    (fun _ _ h G => h.post G) K (v:=fun _ => v) slack lower
  refine ⟨c,π,u,g,a,?_⟩
  intro B _ L p l
  obtain ⟨M,f,e⟩ := l.action π u
  rw [e]
  exact r M p f

namespace Support

variable {c : Option Bool → ℝ} {π : ProbDist E ℝ} {u : E → D → ℝ}
    (h : Support μ x K v t c π u)
include h

theorem at_budget : Obstruction μ x K v t π u := by
  refine ⟨h.bounded,?_⟩
  intro A _ L l
  simpa [adjustment] using h.lower L _ (allocated_iff.mpr l)

theorem bound {w a : ℝ} (r : Region μ x K w a) :
    t ≤ a + (∑ i, c i) * (w - v) := by
  obtain ⟨L,l,s,_⟩ := r.via
  have g := protects_of_simulates r.nonneg.2 s π u h.bounded
  rw [Finset.sum_mul]
  exact (h.lower L _ (allocated_iff.mpr l)).trans (add_le_add_left g _)

theorem slope :
    (∑ i, c i) * (v - singleRate μ x) ≤ 1 - t := by
  have b := h.bound (w:=singleRate μ x) (a:=1) (region_one.mpr le_rfl)
  rw [← neg_sub v, mul_neg] at b
  linarith only [b]

theorem block {n : ℕ} [NeZero n] {A : Type} [Fintype A] {w : ℝ}
    {M : Channel E (A × Fin n) ℝ} (a : Published μ x n w M) :
    t ≤ K.bayesValue π u - M.bayesValue π u + (∑ i, c i) * (w - v) := by
  rw [Finset.sum_mul]
  exact h.lower M _ (allocated_iff.mpr a.dominated)

/-- Any reader with a positive price uses its entire budget in
every optimal solution, even when the optimal signal is not unique. -/
theorem tight {A : Type} [Fintype A] {L : Channel E A ℝ} {p : Option Bool → ℝ}
    (l : Allocated μ x L p) (b : p ≤ fun _ => v) (g : Protects L K t)
    (i : Option Bool) (a : 0 < c i) : p i = v := by
  have f := g π u h.bounded
  have d := h.lower L p l
  have z : 0 ≤ adjustment c v p := by linarith only [f,d]
  have m (j) : c j * (p j - v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (h.nonneg j) (sub_nonpos.mpr (b j))
  have k := (Finset.sum_eq_zero_iff_of_nonpos (fun j (_ : j ∈ Finset.univ) => m j)).mp
    ((Finset.sum_nonpos (fun j _ => m j)).antisymm z) i (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left a.ne')

end Support

end Rati.Condensation.TwoReader.Experiment
