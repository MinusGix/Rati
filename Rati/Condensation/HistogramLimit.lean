/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramBound
import Rati.Condensation.BlockMasks

/-!
# Uniform lossless storage for every positive source law

An encoder is fixed before the probabilities. Even a refinement of
both words can use that encoder if it adds no mutual information.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist
open Filter Topology

variable {E F X Y U V : Type} [Fintype E] [Fintype F] [Fintype U] [Fintype V]

theorem allowance_small (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, allowance d n < n * ε := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [overhead_small (d*(d+2)+2*d) (Nat.succ_pos (d+1)) (half_pos he),
    t.eventually (eventually_gt_atTop (16 * ↑(d*(d+2)) / ε^2 : ℝ)),
    eventually_gt_atTop 0] with n b h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have r : 2 * √((n:ℝ) * ↑(d*(d+2))) ≤ ε/2*n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have h' := (div_lt_iff₀ (sq_pos_of_pos he)).mp h
    nlinarith only [mul_lt_mul_of_pos_left h' hn']
  unfold allowance
  linarith only [b,r]

variable {n : ℕ} {x : Bool → E → X} {s : Sample E n → Label E n} {a : ℝ}

/-- One shared file, with the original observations in the private
slots, retains the counts and meets a uniform bound on total excess. -/
def Keeps (x : Bool → E → X) (s : Sample E n → Label E n) (a : ℝ) : Prop :=
  (∀ w, (s w).2 = counts n w) ∧
  Decodes (words n x) (raw (words n x) s) ∧
  ∀ μ : Law E, worst (μ.iid n) (words n x) (raw (words n x) s) ∈
    Icc (n * singleRate μ x) (n * singleRate μ x + a)

theorem universal (x : Bool → E → X) (n : ℕ) :
    ∃ s : Sample E n → Label E n, Keeps x s (allowance (Fintype.card E) n) := by
  obtain ⟨f,b⟩ := fit x n
  let s := fun w => (f w,counts n w)
  refine ⟨s,fun _ => rfl,raw_decodes _ _,fun μ => ⟨?_,?_⟩⟩
  · exact (block_lower μ x n).trans (best_le (x := words n x) (μ.iid n).push_id
      (raw_decodes _ s))
  rw [raw_worst]
  exact b μ

/-- The starting length works for all pairs of reports on this alphabet. -/
theorem uniform (E X : Type) [Fintype E] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Bool → E → X,
      ∃ s : Sample E n → Label E n, Keeps x s (n * ε) := by
  filter_upwards [allowance_small (Fintype.card E) he] with n b
  intro x
  obtain ⟨s,h,d,k⟩ := universal x n
  exact ⟨s,h,d,fun μ => ⟨(k μ).1,(k μ).2.trans (by gcongr)⟩⟩

theorem Keeps.refined (h : Keeps x s a) {μ : Law E} {ν : Law F}
    {p : F → Sample E n} {y : Bool → F → Y} (push : ν.Push (μ.iid n) p)
    (finer : ∀ i, Function.FactorsThrough (words n x i ∘ p) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    Decodes y (raw y (s ∘ p)) ∧
      worst ν y (raw y (s ∘ p)) ∈ Icc (n * singleRate μ x) (n * singleRate μ x + a) := by
  refine ⟨raw_decodes _ _,(refined_bounds push finer same).1.trans
    (best_le (x := y) ν.push_id (raw_decodes _ _)),?_⟩
  have u := (h.2.2 μ).2
  rw [raw_worst] at u ⊢
  exact (objective_refinement push finer same (s ∘ p)).trans
    ((objective_pull push _ s).trans_le u)

/-- The shared file can ignore both private masks, even if the masks
are entire words with dependencies between positions. -/
theorem Keeps.masks (h : Keeps x s a) (μ : Law E) (α : Law U) (β : Law V) :
    let y := masked (U := U) (V := V) (words n x)
    Decodes y (raw y (s ∘ Prod.fst)) ∧
      worst ((μ.iid n).prod (α.prod β)) y (raw y (s ∘ Prod.fst)) ∈
        Icc (n * singleRate μ x) (n * singleRate μ x + a) :=
  h.refined ((μ.iid n).prod_fst _) (fun _ _ _ e => congrArg Prod.fst e)
    (info_masked _ _ _ _).le

end Rati.Condensation.TwoReader.Histogram
