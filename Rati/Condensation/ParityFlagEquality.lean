/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityExactFlags

/-!
# Equality in the row and column entropy bounds

The strict positivity of the law promotes almost-sure statements to
identities of the entire partition.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

variable {I S : Type} [Fintype I]

/-- Equality in a pointwise bound on an expectation, on its support. -/
theorem expect_tight (μ : ProbDist I ℝ) {f g : I → ℝ} (h : ∀ i, f i ≤ g i)
    (le : μ.expect g ≤ μ.expect f) {i : I} (hi : 0 < μ i) : f i = g i := by
  have e := (μ.expect_mono h).antisymm le
  exact mul_left_cancel₀ hi.ne' ((Finset.sum_eq_sum_iff_of_le
    (fun j _ => mul_le_mul_of_nonneg_left (h j) (μ.nonneg j))).mp e i (Finset.mem_univ _))

theorem expect_zero (μ : ProbDist I ℝ) {f : I → ℝ} (h : ∀ i, 0 ≤ f i)
    (he : μ.expect f = 0) {i : I} (hi : 0 < μ i) : f i = 0 :=
  (expect_tight μ (f := fun _ => 0) h (by rw [he,ProbDist.expect_const]) hi).symm

theorem expect_one (μ : ProbDist I ℝ) {f : I → ℝ} (h : ∀ i, f i ≤ 1)
    (he : μ.expect f = 1) {i : I} (hi : 0 < μ i) : f i = 1 :=
  expect_tight μ (g := fun _ => 1) h (by rw [he,ProbDist.expect_const]) hi

variable (μ : Law I) (s : I → S) (u : I → Bool)

private theorem heavy (le : μ.H s < log 2) : ∃ l, 1/2 < μ.mass s l := by
  by_contra! small
  apply le.not_ge
  rw [← μ.p.expect_const (log 2)]
  apply μ.p.expect_mono
  intro i
  have a := log_le_log (μ.mass_pos s i) (small (s i))
  rw [one_div,Real.log_inv] at a
  linarith only [a]

/-- If every flagged observation carries a label of conditional mass
at most half, meeting the binary entropy budget forces exactly the
partition into flagged and unflagged observations. -/
theorem paid_partition (small : μ.mass u true < 1 / 2)
    (pay : ∀ i, u i = true → μ.mass s (s i) ≤ 1 / 2)
    (budget : μ.H s ≤ binEntropy (μ.mass u true)) :
    ∀ i j, s i = s j ↔ u i = u j := by
  classical
  obtain ⟨l,hl⟩ := heavy μ s (budget.trans_lt
    (binEntropy_lt_log_two.mpr (by linarith only [small])))
  let v := fun i => decide (s i ≠ l)
  have miss : μ.mass v true = 1 - μ.mass s l := by
    rw [eq_sub_iff_add_eq,Law.mass,Law.mass,← Finset.sum_add_distrib,← μ.p.sum_eq_one]
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : s i = l <;> simp [v,a]
  have cmp (i : I) (_ : i ∈ Finset.univ) :
      (if u i = true then μ.p i else 0) ≤ (if v i = true then μ.p i else 0) := by
    by_cases a : u i = true
    · have e : s i ≠ l := fun eq => hl.not_ge (eq ▸ pay i a)
      simp [v,a,e]
    · cases v i <;> simp [a,μ.p.nonneg]
  have mass (w : I → Bool) : μ.mass w true = ∑ i, if w i = true then μ.p i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    cases a : w i <;> simp
  have sub : μ.mass u true ≤ μ.mass v true := by
    rw [mass,mass]
    exact Finset.sum_le_sum cmp
  have f : Function.FactorsThrough v s := fun _ _ eq => by simp [v,eq]
  have bound := μ.H_mono f
  rw [μ.H_binary] at bound
  have same : μ.mass u true = μ.mass v true := by
    apply sub.eq_or_lt.resolve_right
    intro lt
    exact (binEntropy_strictMonoOn ⟨μ.mass_nonneg u true,by linarith only [small]⟩
      ⟨μ.mass_nonneg v true,by linarith only [miss,hl]⟩ lt).not_ge (bound.trans budget)
  have eq : u = v := by
    funext i
    rw [mass,mass] at same
    have a := (Finset.sum_eq_sum_iff_of_le cmp).mp same i (Finset.mem_univ _)
    cases h : u i <;> cases g : v i <;> simp [h,g,(μ.pos i).ne',(μ.pos i).ne] at a ⊢
  rw [eq]
  have rev := (μ.H_eq_iff f).mp (by rw [μ.H_binary]; exact bound.antisymm (same ▸ budget))
  exact fun _ _ => ⟨fun e => f e,fun e => rev e⟩

end Rati.Condensation.NoisyParity.Masks.Weak
