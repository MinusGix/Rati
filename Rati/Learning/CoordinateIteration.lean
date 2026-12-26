/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.CoordinateProduct

/-!
# Iterating the one-coordinate bound over a fixed sample size

The prior weights are allowed to be unnormalized. A single update
leaves them in product form, so the induction works at every history.
-/

noncomputable section
namespace Rati.Learning.Coordinate
open Real Set

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] (α : ProbDist I ℝ)
  (K : Channel Bool Y ℝ)

def mass (u : I → Bool → ℝ) (θ : I → Bool) := ∏ i, u i (θ i)

theorem mass_update (u : I → Bool → ℝ) (θ : I → Bool) (i : I) (y : Y) :
    mass (update K u i y) θ = mass u θ * K (θ i) y := by
  unfold mass
  rw [← Finset.mul_prod_erase Finset.univ (fun j => update K u i y j (θ j))
    (Finset.mem_univ i),← Finset.mul_prod_erase Finset.univ (fun j => u j (θ j))
      (Finset.mem_univ i)]
  have eq : (∏ j ∈ Finset.univ.erase i, update K u i y j (θ j)) =
      ∏ j ∈ Finset.univ.erase i, u j (θ j) := by
    apply Finset.prod_congr rfl
    intro j h
    rw [update,Function.update_of_ne (Finset.mem_erase.mp h).1]
  rw [eq,update,Function.update_self,observe]
  ring

variable {q : I → ℝ} {u : I → Bool → ℝ}

/-- Any payoff satisfying the stated zero-sample bound is controlled
after observing N independent coordinate samples. -/
theorem iterate (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (hu : ∀ i b, 0 ≤ u i b)
    (N : ℕ) (f : (Fin N → I × Y) → (I → Bool) → ℝ)
    (h : ∀ w v, (∀ i b, 0 ≤ v i b) → ∑ θ, mass v θ * f w θ ≤ potential q v) :
    (∑ w, ∑ θ, mass u θ * (sample α K).iid N θ w * f w θ) ≤
      potential (fun i => q i * factor α K i ^ N) u := by
  induction N generalizing u with
  | zero =>
    simpa [Channel.iid_apply] using h default u hu
  | succ N ih =>
    let r := fun i => q i * factor α K i ^ N
    have hr (i) : r i ∈ Icc (0 : ℝ) 1 := by
      have ha := factor_range α K i
      exact ⟨mul_nonneg (hq i).1 (pow_nonneg ha.1 _),
        (mul_le_of_le_one_right (hq i).1 (pow_le_one₀ ha.1 ha.2)).trans (hq i).2⟩
    have endeq : (fun i => q i * factor α K i ^ (N+1)) =
        fun i => r i * factor α K i := by
      funext i
      rw [pow_succ,← mul_assoc]
    rw [endeq,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => I × Y)),
      Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine le_trans ?_ (step α K hr hu)
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    let extend := fun w : Fin N → I × Y => Fin.cons (α := fun _ => I × Y) (i,y) w
    have prev := ih (update_nonneg K hu i y) (fun w => f (extend w))
      (fun w => h (extend w))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left prev (α.nonneg i))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro θ _
    rw [mass_update,Fin.consEquiv_apply,Channel.iid_apply,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Channel.iid_apply,extend]
    change mass u θ * (α i * K (θ i) y * _) * _ ≤ _
    exact le_of_eq (by ring)

end Rati.Learning.Coordinate
