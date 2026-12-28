/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Entropy

/-!
# Majorization from a lower bound on remaining mass

After removing any k outcomes let at least R k mass remain. Then
the successive differences of R give a lower bound for every
additive cost with decreasing supporting slopes. No ordering or
common alphabet for the reference and the source is required.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {U : Type} [Fintype U] {μ : Law U} {R F : ℕ → ℝ}

/-- A lower bound on the mass left after k arbitrary deletions. -/
structure TailBound (μ : Law U) (R : ℕ → ℝ) : Prop where
  start : R 0 = 1
  nonneg : ∀ k, 0 ≤ R k
  down : Antitone R
  mass : ∀ (s : Finset U) (k : ℕ), s.card + k = Fintype.card U →
    R k ≤ ∑ i ∈ s, μ.p i

namespace TailBound

theorem card (h : μ.TailBound R) {k : ℕ} (pos : 0 < R k) : k < Fintype.card U := by
  by_contra! l
  have k := (h.down l).trans (h.mass ∅ _ (by simp))
  simp only [Finset.sum_empty] at k
  exact pos.not_ge k

/-- Peel off a largest remaining atom. Charge the excess over the
required tail mass at the slope from the previous step. -/
private theorem partial_cost (h : μ.TailBound R) (f a : ℝ → ℝ)
    (anti : AntitoneOn a (Ioi 0))
    (line : ∀ x y, 0 < x → 0 ≤ y → f y + a x * (x - y) ≤ f x)
    (stop : ∀ k, R k = 0 → F k ≤ 0)
    (step : ∀ k, F k ≤ f (R k - R (k + 1)) + F (k + 1))
    (s : Finset U) (k : ℕ) (size : s.card + k = Fintype.card U)
    (b : ℝ) (bound : ∀ i ∈ s, b ≤ a (μ.p i)) :
    F k + b * ((∑ i ∈ s, μ.p i) - R k) ≤ ∑ i ∈ s, f (μ.p i) := by
  classical
  induction s using Finset.strongInductionOn generalizing k b with
  | _ s ih =>
    have tail := h.mass s k size
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      rw [Finset.sum_empty] at tail
      have z := tail.antisymm (h.nonneg k)
      simpa [z] using stop k z
    obtain ⟨i,hi,top⟩ := Finset.exists_max_image s μ.p ne
    have rest := ih (s.erase i) (Finset.erase_ssubset hi) (k + 1)
      (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ne; omega)
      (a (μ.p i)) (fun j hj => anti (μ.pos j) (μ.pos i) (top j (Finset.mem_of_mem_erase hj)))
    have shift := mul_le_mul_of_nonneg_right (bound i hi) (sub_nonneg.mpr tail)
    have tangent := line (μ.p i) _ (μ.pos i) (sub_nonneg.mpr (h.down (Nat.le_succ k)))
    rw [← Finset.sum_erase_add s _ hi] at shift
    rw [← Finset.sum_erase_add s _ hi,← Finset.sum_erase_add s (fun j => f (μ.p j)) hi]
    linarith only [tangent,shift,rest,step k]

/-- F k is a lower bound on the remaining reference cost, with
the certificate supplied by the stop and step conditions. -/
theorem cost_le (h : μ.TailBound R) (f a : ℝ → ℝ)
    (anti : AntitoneOn a (Ioi 0))
    (line : ∀ x y, 0 < x → 0 ≤ y → f y + a x * (x - y) ≤ f x)
    (stop : ∀ k, R k = 0 → F k ≤ 0)
    (step : ∀ k, F k ≤ f (R k - R (k + 1)) + F (k + 1)) :
    F 0 ≤ ∑ i, f (μ.p i) := by
  have b := h.partial_cost f a anti line stop step Finset.univ 0 (by simp)
    (a 1) (fun i hi => anti (μ.pos i) (show (0 : ℝ) < 1 from one_pos) (by
      rw [← μ.p.sum_eq_one]
      exact Finset.single_le_sum (fun j _ => μ.p.nonneg j) hi))
  simpa only [μ.p.sum_eq_one,h.start,sub_self,mul_zero,add_zero] using b

theorem tangent (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    negMulLog y + (-log x - 1) * (x - y) ≤ negMulLog x := by
  rcases hy.eq_or_lt with rfl|pos
  · simp only [negMulLog]
    linarith only [hx]
  have a := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hx pos)) pos.le
  rw [log_div hx.ne' pos.ne',sub_mul,sub_mul,div_mul_cancel₀ _ pos.ne'] at a
  simp only [negMulLog]
  linarith only [a]

end TailBound

theorem H_id_eq (μ : Law U) : μ.H id = ∑ i, negMulLog (μ.p i) := by
  classical
  simp [H,mass,negMulLog]

theorem TailBound.entropy (h : μ.TailBound R) (F : ℕ → ℝ)
    (stop : ∀ k, R k = 0 → F k ≤ 0)
    (step : ∀ k, F k ≤ negMulLog (R k - R (k + 1)) + F (k + 1)) :
    F 0 ≤ μ.H id := by
  rw [H_id_eq]
  exact h.cost_le negMulLog (fun t => -log t - 1)
    (fun _ hx _ _ lt => sub_le_sub (neg_le_neg (log_le_log hx lt)) le_rfl) TailBound.tangent
    stop step

end Rati.Condensation.Law
