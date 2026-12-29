/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PilotScore

/-!
# Unbiased block averages that adapt to the data

Use a pilot to choose a score, then apply it to a separate
sample. Every candidate has the same mean at every state, so
random selection adds no variance to the conditional mean.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {A Θ : Type*} [Fintype A] {k m : ℕ} {r v c : ℝ}

def selected (g : (Fin k → A) → A → ℝ) (m : ℕ) (w : Fin (k + m) → A) :=
  sampleAverage (g ((Fin.appendEquiv k m).symm w).1) ((Fin.appendEquiv k m).symm w).2

theorem selected_mean (P : ProbDist A ℝ) (g : (Fin k → A) → A → ℝ)
    (hm : 0 < m) (he : ∀ u, P.expect (g u) = c) :
    (P.iid (k + m)).expect (selected g m) = c := by
  refine (add_law P (fun u w => sampleAverage (g u) w)).trans ?_
  simp only [expect_sampleAverage _ _ hm, he, expect_const]

theorem selected_variance (P : ProbDist A ℝ) (g : (Fin k → A) → A → ℝ)
    (hm : 0 < m) (he : ∀ u, P.expect (g u) = c) :
    spread (P.iid (k + m)) (selected g m) =
      (P.iid k).expect (fun u => spread P (g u)) / m := by
  rw [spread_eq, selected_mean P g hm he]
  refine (add_law P (fun u w => (sampleAverage (g u) w - c) ^ 2)).trans ?_
  have hs (u : Fin k → A) :
      (P.iid m).expect (fun w => (sampleAverage (g u) w - c) ^ 2) =
        spread P (g u) / m := by
    rw [← he u, variance_sampleAverage _ _ hm, spread]
  simp_rw [hs, div_eq_mul_inv, expect_mul_const]

variable {K : Channel Θ A ℝ} {U : Channel Θ Bool ℝ}

theorem amortize (k : ℕ) (hr : 0 < r) (hc : r < c) :
    ∃ m : ℕ, 0 < m ∧ ((k : ℝ) + m) * (r + (c-r)/2) ≤ m * c := by
  obtain ⟨m,h⟩ := exists_nat_gt (k * (c+r) / (c-r))
  have hm : 0 < (m:ℝ) := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_pos (hr.trans hc) hr).le)
      (sub_pos.mpr hc).le) h
  exact ⟨m,Nat.cast_pos.mp hm,by linarith only [(div_lt_iff₀ (sub_pos.mpr hc)).mp h]⟩

/-- Unit-normalized variance approaches the pair bound. -/
theorem Comparison.block [Nonempty Θ] (h : Comparison K U r)
    (ha : JointlyAffine K U) (hr : 0 < r) (hv : 0 < v)
    (hu : ∀ x, v ≤ coinVar (U x true)) (hc : r < c) :
    ∃ j : ℕ, 0 < j ∧ ∃ f : (Fin j → A) → ℝ, (∀ x, (K.iid j x).expect f = U x true) ∧
      ∀ x, spread (K.iid j x) f ≤ c / j * coinVar (U x true) := by
  have ht := half_pos (sub_pos.mpr hc)
  obtain ⟨k,g,hm,hs⟩ := h.choose_score ha hr.le hv hu (mul_pos ht hv)
  obtain ⟨m,hp,hb⟩ := amortize k hr hc
  refine ⟨k+m,by omega,selected g m,fun x =>
    selected_mean _ _ hp (fun u => hm u x),fun x => ?_⟩
  change spread ((K x).iid (k+m)) _ ≤ _
  rw [selected_variance (K x) g hp (fun u => hm u x), div_mul_eq_mul_div, Nat.cast_add,
    div_le_div_iff₀ (by positivity : 0 < (m:ℝ)) (by positivity)]
  have hx : ((K x).iid k).expect (fun w => spread (K x) (g w)) ≤
      (r + (c-r)/2) * coinVar (U x true) := by
    linarith only [hs x, mul_le_mul_of_nonneg_left (hu x) ht.le]
  linarith only [mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ k+m),
    mul_le_mul_of_nonneg_right hb (hv.le.trans (hu x))]

end Rati.Learning.SampleConversion
