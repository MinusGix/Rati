/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GreedyCover

/-!
# Mutual information pays for a compatible selection

After restriction to the labels that can occur with an input, the
marginal label law gives a reference conditional distribution.
Comparing the expected log likelihoods bounds the covering price.
-/

noncomputable section
namespace Rati.Condensation.Cover
open Real Set Rati.Learning

variable {E X B : Type} [Fintype E] [Fintype B]
    (μ : Law E) (x : E → X) (q : E → B)

/-- Candidate labels are drawn from the marginal of the auxiliary record. -/
private def marginal : ProbDist B ℝ where
  prob := μ.mass q
  nonneg := μ.mass_nonneg q
  sum_eq_one := by
    simpa only [mul_one,μ.p.sum_eq_one] using
      μ.group_on q Finset.univ (fun _ => Finset.mem_univ _) (fun _ => 1)

private def pair (w : E) := (x w,q w)

/-- A candidate label is acceptable if it occurs with this observation. -/
private def compatible (a : X) (b : B) := ∃ w, x w = a ∧ q w = b

private def prob (a : X) := chance (marginal μ q) (compatible x q) a

private theorem prob_pos (w : E) : 0 < prob μ x q (x w) := by
  apply Finset.sum_pos'
  · intro b _
    split
    · exact μ.mass_nonneg _ _
    exact le_rfl
  have h : compatible x q (x w) (q w) := ⟨w,rfl,rfl⟩
  exact ⟨q w,Finset.mem_univ _,by rw [ite_eq_left h];exact μ.mass_pos q w⟩

/-- Ratio of the marginal restricted to one fibre to the true
conditional distribution. Only the realized pairs are charged. -/
private def ratio (p : X × B) :=
  μ.mass x p.1 * μ.mass q p.2 / (prob μ x q p.1 * μ.mass (pair x q) p)

private theorem ratio_mean :
    μ.p.expect (ratio μ x q ∘ pair x q) = 1 := by
  classical
  let xs := Finset.univ.image x
  let all : Finset (X × B) := xs ×ˢ Finset.univ
  have mem (w : E) : pair x q w ∈ all := Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,Finset.mem_univ _⟩
  have line (a : X) (ha : a ∈ xs) :
      (∑ b, μ.mass (pair x q) (a,b) * ratio μ x q (a,b)) = μ.mass x a := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ha
    have p := (prob_pos μ x q w).ne'
    conv_rhs => rw [← div_mul_cancel₀ (μ.mass x (x w)) p]
    unfold prob at *
    rw [chance,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : compatible x q (x w) b
    · rw [ite_eq_left h]
      change _ = _ * μ.mass q b
      have ht : μ.mass (pair x q) (x w,b) ≠ 0 :=
        ((μ.mass_pos_iff _ _).mpr (by simpa [pair,compatible] using h)).ne'
      simp only [ratio,prob,chance]
      unfold chance at p
      field_simp
    rw [ite_eq_right h,mul_zero]
    have ht : μ.mass (pair x q) (x w,b) = 0 := by
      refine le_antisymm (not_lt.mp fun hh => h ?_) (μ.mass_nonneg _ _)
      obtain ⟨t,ht⟩ := (μ.mass_pos_iff _ _).mp hh
      exact ⟨t,congrArg Prod.fst ht,congrArg Prod.snd ht⟩
    rw [ht,zero_mul]
  unfold ProbDist.expect Function.comp
  rw [← μ.group_on (pair x q) all mem (ratio μ x q)]
  unfold all
  rw [Finset.sum_product,Finset.sum_congr rfl line]
  simpa only [mul_one,μ.p.sum_eq_one] using μ.group x (fun _ => 1)

private theorem information :
    μ.p.expect (fun w => -log (prob μ x q (x w))) ≤ μ.H q - μ.given q x := by
  have hp (w : E) : 0 < ratio μ x q (pair x q w) :=
    div_pos (mul_pos (μ.mass_pos x w) (μ.mass_pos q w))
      (mul_pos (prob_pos μ x q w) (μ.mass_pos _ w))
  have bound := log_mean_le μ hp one_pos (ratio_mean μ x q).le
  rw [log_one] at bound
  have point (w : E) : -log (prob μ x q (x w)) =
      -log (μ.mass q (q w)) - μ.charge q x w + log (ratio μ x q (pair x q w)) := by
    have same : μ.mass (pair x q) (pair x q w) =
        μ.mass (fun t => (q t,x t)) (q w,x w) := by
      unfold Law.mass
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with h k l
      · rfl
      · exact False.elim (k (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      · exact False.elim (h (Prod.ext (congrArg Prod.snd l) (congrArg Prod.fst l)))
      rfl
    simp only [ratio,show (pair x q w).1 = x w from rfl,show (pair x q w).2 = q w from rfl]
    rw [log_div (mul_pos (μ.mass_pos x w) (μ.mass_pos q w)).ne'
      (mul_pos (prob_pos μ x q w) (μ.mass_pos (pair x q) w)).ne',
      log_mul (μ.mass_pos x w).ne' (μ.mass_pos q w).ne',
      log_mul (prob_pos μ x q w).ne' (μ.mass_pos (pair x q) w).ne',same]
    unfold Law.charge
    ring
  simp only [point,ProbDist.expect_add,ProbDist.expect_sub,Law.expect_charge]
  exact add_le_of_nonpos_right bound

/-- Reassign the auxiliary labels inside each fibre of x. Every
output pair was possible before the reassignment, but the entropy of
the new labels is bounded by mutual information plus a small overhead. -/
theorem reassign :
    ∃ e : E → E, (∀ w, x (e w) = x w) ∧
      μ.H (q ∘ e) ≤ μ.H q - μ.given q x + overhead (Fintype.card B) := by
  obtain ⟨s,valid,bound⟩ := choose μ (marginal μ q)
    (fun w b => compatible x q (x w) b) (prob_pos μ x q)
  choose e he using valid
  have eq : q ∘ e = s := funext fun w => (he w).2
  refine ⟨e,fun w => (he w).1,?_⟩
  rw [eq]
  exact bound.trans (add_le_add_left (information μ x q) _)

end Rati.Condensation.Cover
