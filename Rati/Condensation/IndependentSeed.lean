/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Entropy

/-!
# Independent randomness for a finite extension

A finite extension can be sampled by first drawing the base point,
then consulting an independent table with one entry per fibre.
Each entry has the exact law conditional on that base point.
-/

noncomputable section
namespace Rati.Condensation.Law

variable {E F : Type} [Fintype E] [Fintype F]

def prod (μ : Law E) (ν : Law F) : Law (E × F) where
  p := μ.p.prod ν.p
  pos w := mul_pos (μ.pos w.1) (ν.pos w.2)

theorem prod_apply (μ : Law E) (ν : Law F) (w : E × F) :
    (μ.prod ν).p w = μ.p w.1 * ν.p w.2 := rfl

/-- Realize the entire extension, including any extra records, from the
base law and an independent finite seed. The base point is preserved. -/
theorem Push.independent_seed {μ : Law E} {ν : Law F} {π : E → F} (push : μ.Push ν π) :
    ∃ (K : Type) (_ : Fintype K) (κ : Law K) (read : F × K → E),
      (ν.prod κ).Push μ read ∧ ∀ w, π (read w) = w.1 := by
  classical
  let fibre (i : F) := {w // π w = i}
  let K := (i : F) → fibre i
  let prob := fun (i : F) (w : fibre i) => μ.p w.val / ν.p i
  have pos (i : F) (w : fibre i) : 0 < prob i w := div_pos (μ.pos _) (ν.pos _)
  have total (i : F) : ∑ w, prob i w = 1 := by
    unfold prob
    rw [← Finset.sum_div, div_eq_iff (ν.pos i).ne', one_mul, ← push i, Law.mass]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun w => by simp) μ.p).symm
  let κ : Law K := {
    p := {
      prob := fun f => ∏ i, prob i (f i)
      nonneg := fun f => (Finset.prod_pos fun i _ => pos i (f i)).le
      sum_eq_one := by rw [← Fintype.prod_sum prob]; simp [total] }
    pos := fun f => Finset.prod_pos fun i _ => pos i (f i) }
  let read := fun w : F × K => (w.2 w.1).val
  have same (w) : π (read w) = w.1 := (w.2 w.1).property
  refine ⟨K, inferInstance, κ, read, ?_, same⟩
  intro e
  rw [Law.mass, Fintype.sum_prod_type, Finset.sum_eq_single (π e)]
  · let test := fun (i : F) (w : fibre i) =>
      if i = π e then (if w.val = e then (1 : ℝ) else 0) else 1
    have eval : (∑ f : K, if read (π e, f) = e then κ.p f else 0) = μ.p e / ν.p (π e) := by
      calc
        _ = ∑ f : K, ∏ i, test i (f i) * prob i (f i) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [Finset.prod_mul_distrib]
          have h : (∏ i, test i (f i)) = if read (π e, f) = e then 1 else 0 :=
            Fintype.prod_ite_eq' (π e) (fun i => if (f i).val = e then 1 else 0)
          rw [h, ite_mul, one_mul, zero_mul]
        _ = _ := by
          rw [← Fintype.prod_sum (fun i w => test i w * prob i w), Finset.prod_eq_single (π e)]
          · rw [Finset.sum_eq_single (⟨e, rfl⟩ : fibre (π e))]
            · simp [test, prob]
            · intro w _ ne
              simp [test, show w.val ≠ e from fun h => ne (Subtype.ext h)]
            · simp
          · intro i _ ne
            simpa [test, ne] using total i
          · simp
    simp only [prod_apply, ← mul_ite_zero, ← Finset.mul_sum, eval]
    exact mul_div_cancel₀ _ (ν.pos _).ne'
  · intro i _ ne
    apply Finset.sum_eq_zero
    intro f _
    exact ite_eq_right (fun h => ne ((same (i, f)).symm.trans (congrArg π h)))
  · simp

end Rati.Condensation.Law
