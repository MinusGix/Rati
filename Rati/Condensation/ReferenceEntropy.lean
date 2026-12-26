/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Entropy
import Rati.Condensation.Independence

/-!
# Entropy and log loss for a reference subprobability table
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X : Type} [Fintype E] [Fintype X] (μ : Law E) (x : E → X)

theorem mass_sum : ∑ a, μ.mass x a = 1 := by
  simpa only [mul_one,μ.p.sum_eq_one] using
    μ.group_on x Finset.univ (fun _ => Finset.mem_univ _) (fun _ => 1)

/-- Expected log loss of a subprobability table. Equality determines
the entire table, even on outcomes that never occur. -/
theorem reference_entropy (q : X → ℝ) (nonneg : ∀ a, 0 ≤ q a)
    (positive : ∀ w, 0 < q (x w)) (total : ∑ a, q a ≤ 1) :
    μ.H x ≤ μ.p.expect (fun w => -log (q (x w))) ∧
    (μ.H x = μ.p.expect (fun w => -log (q (x w))) ↔ μ.mass x = q) := by
  let p := μ.mass x
  have pt (a) : p a ≠ 0 → q a ≠ 0 := by
    intro ne
    obtain ⟨w,rfl⟩ := (μ.mass_pos_iff x a).mp ((μ.mass_nonneg x a).lt_of_ne ne.symm)
    exact (positive w).ne'
  let loss := fun a => p a * log (p a / q a)
  have le (a) (_ : a ∈ Finset.univ) : p a - q a ≤ loss a :=
    sub_le_mul_log_div (μ.mass_nonneg x a) (nonneg a) (pt a)
  have base : 0 ≤ ∑ a, (p a - q a) := by
    rw [Finset.sum_sub_distrib,show ∑ a, p a = 1 from μ.mass_sum x]
    exact sub_nonneg.mpr total
  have eq : ∑ a, loss a = μ.p.expect (fun w => -log (q (x w))) - μ.H x := by
    unfold loss p
    rw [μ.group_on x Finset.univ (fun _ => Finset.mem_univ _)
      (fun a => log (μ.mass x a / q a)),ProbDist.expect,H,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [log_div (μ.mass_pos x w).ne' (positive w).ne']
    ring
  have lower := base.trans (Finset.sum_le_sum le)
  refine ⟨sub_nonneg.mp (eq ▸ lower),?_,?_⟩
  · intro e
    rw [e,sub_self] at eq
    have t := (Finset.sum_eq_sum_iff_of_le le).mp
      ((Finset.sum_le_sum le).antisymm (eq.trans_le base))
    funext a
    by_contra ne
    exact (sub_lt_mul_log_div (μ.mass_nonneg x a) (nonneg a) (pt a) ne).ne
      (t a (Finset.mem_univ _))
  intro h
  rw [← h]
  rfl

omit [Fintype X] in
theorem expect_tight {f g : E → ℝ} (le : ∀ a, f a ≤ g a) (eq : μ.p.expect f = μ.p.expect g) :
    ∀ a, f a = g a := by
  have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun a _ => mul_le_mul_of_nonneg_left (le a) (μ.p.nonneg a))).mp eq
  exact fun a => mul_left_cancel₀ (μ.pos a).ne' (h a (Finset.mem_univ a))

end Rati.Condensation.Law
