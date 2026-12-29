/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinCriterion
import Rati.Learning.ThinnedRate

/-!
# Extending a finite sample by a short suffix

Keep the original readings. Draw the suffix independently from
the empirical histogram. The joint error is small uniformly over
the law when the additional fraction is small.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

open Rati.Math.Triangular

variable {Θ A : Type*} [Fintype A] {m n k : ℕ} {ε : ℝ} {M N : ℕ → ℕ}

theorem empirical_cell (P : ProbDist A ℝ) [NeZero m] (i : A) :
    (P.iid m).expect (fun w => term (P i) (empirical w i)) ≤ 1 / m := by
  classical
  let f (a : A) : ℝ := if a = i then 1 else 0
  have hv (Q : ProbDist A ℝ) : Q.expect f = Q i := by simp [expect, f]
  have hf : P.expect (fun i => f i ^ 2) = P i := by simp [expect,f,ite_pow]
  have hm (w : Fin m → A) : empirical w i = sampleAverage f w :=
    (hv (empirical w)).symm.trans (empirical_expect w f)
  have hp := NeZero.pos m
  rcases (P.nonneg i).eq_or_lt with hz|hz
  · have hb (x : ℝ) : term 0 x = x := by
      by_cases he : x = 0
      · simp [he, term_self]
      unfold term
      rw [zero_add,zero_sub,neg_sq,sq,mul_div_cancel_right₀ _ he]
    simp only [← hz,hb,hm,expect_sampleAverage P f hp,hv]
    positivity
  have he := P.variance_sampleAverage f hp
  rw [hf,hv] at he
  have hx : (P.iid m).expect (fun w => term (P i) (empirical w i)) ≤
      (P.iid m).expect (fun w => (sampleAverage f w - P i)^2 * (P i)⁻¹) := by
    apply expect_mono
    intro w
    rw [term,← hm,← div_eq_mul_inv,sub_sq_comm]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hz
      (le_add_of_nonneg_right ((empirical w).nonneg _))
  rw [expect_mul_const,he] at hx
  refine hx.trans ?_
  field_simp
  linarith only [hz]

theorem empirical_discrimination (P : ProbDist A ℝ) [NeZero m] :
    (P.iid m).expect (fun w => P.triangular (empirical w)) ≤
      Fintype.card A / (m : ℝ) := by
  unfold triangular
  rw [expect_sum _ (fun i w => term (P i) (empirical w i))]
  simpa [div_eq_mul_inv] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => empirical_cell P (m := m) i)

theorem append_test (P : ProbDist A ℝ) (z : (Fin (m + k) → A) → ℝ) :
    (P.iid (m+k)).expect z = (P.iid m).expect fun w =>
      (P.iid k).expect (fun u => z (Fin.append w u)) := by
  simpa only [show ∀ w : Fin (m+k) → A, Fin.append ((Fin.appendEquiv m k).symm w).1
    ((Fin.appendEquiv m k).symm w).2 = w from (Fin.appendEquiv m k).apply_symm_apply]
    using add_law P (fun w u => z (Fin.append w u))

theorem extend (K : Channel Θ A ℝ) [NeZero m] (he : 0 ≤ ε)
    (h : k * (Fintype.card A : ℝ) ≤ 2 * m * ε ^ 2) :
    (K.iid m).Simulates (K.iid (m+k)) ε := by
  classical
  let G : Channel (Fin m → A) (Fin (m+k) → A) ℝ :=
    ⟨fun w => ((empirical w).iid k).map (fun u => Fin.append w u)⟩
  refine ⟨G,fun x => tv_test fun z hz => ?_⟩
  let P := K x
  let D (w : Fin m → A) := tvDist (P.iid k) ((empirical w).iid k)
  have hl : (P.iid m).expect D ≤ ε := by
    have ha : (P.iid m).expect D ^ 2 ≤ (P.iid m).expect (fun w => D w ^ 2) := by
      simpa using (P.iid m).mean_error_le D 0
    have hb (w : Fin m → A) : D w ^ 2 ≤ (k / 2 : ℝ) * P.triangular (empirical w) := by
      unfold D
      linarith only [((P.iid k).tv_sq_triangular ((empirical w).iid k)).trans
        (P.triangular_iid (empirical w) k)]
    have hc := ha.trans ((P.iid m).expect_mono hb)
    rw [expect_const_mul] at hc
    have hh := hc.trans (mul_le_mul_of_nonneg_left (empirical_discrimination P)
      (by positivity : 0 ≤ (k / 2 : ℝ)))
    have hp : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
    have hd : (k / 2 : ℝ) * (Fintype.card A / (m:ℝ)) ≤ ε ^ 2 := by
      field_simp
      linarith only [h]
    exact le_of_sq_le_sq (hh.trans hd) he
  change (P.iid (m+k)).expect z ≤ ((P.iid m).bind G.kernel).expect z + _
  rw [append_test,expect_bind]
  refine le_trans ?_ (add_le_add_right hl _)
  rw [← expect_add]
  apply expect_mono
  intro w
  change _ ≤ (((empirical w).iid k).map (fun u => Fin.append w u)).expect z + D w
  rw [expect_map, ← sub_le_iff_le_add']
  exact (abs_le.mp (abs_expect_sub_le_tvDist _ _ (fun u => z (Fin.append w u))
    (fun u => (hz _).1) (fun u => (hz _).2))).2

/-- The identity rate is attainable from below, even for
sources with arbitrarily rare or impossible outcomes. -/
theorem identity_rate (K : Channel Θ A ℝ)
    (hn : Tendsto N atTop atTop) (h : AtLeast M N 1) : Vanishing K K M N := by
  intro ε he
  let a := (Fintype.card A : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hd : 0 < a + 2 * ε ^ 2 := by positivity
  have hc : a / (a + 2 * ε ^ 2) < 1 := (div_lt_one hd).mpr (by
    exact lt_add_of_pos_right _ (by positivity))
  filter_upwards [h _ (div_nonneg ha hd.le) hc,
    (h.growing zero_lt_one hn).eventually (eventually_gt_atTop 0)] with i hi hm
  rw [div_mul_eq_mul_div,div_lt_iff₀ hd] at hi
  let _ : NeZero (M i) := ⟨hm.ne'⟩
  rcases le_total (N i) (M i) with h'|h'
  · exact relax (Channel.simulates_zero.mpr (K.iid_blackwellDominates_of_le h')) he.le
  have hb : ((↑(N i - M i) : ℝ) * a) ≤ 2 * M i * ε ^ 2 := by
    rw [Nat.cast_sub h']
    linarith only [hi]
  exact resize (extend K he.le hb) le_rfl (by omega)

/-- A fixed pilot and a bounded rounding error don't affect the price. -/
theorem AtLeast.allowance {r : ℝ} {J : ℕ → ℕ} (h : AtLeast M N r)
    (hn : Tendsto N atTop atTop) (k b : ℕ) (hj : ∀ i, J i ≤ N i + b) :
    AtLeast (fun i => M i - k) J r := by
  intro c hc hcr
  obtain ⟨d,hd,hd'⟩ := exists_between hcr
  have ht : Tendsto (fun i => (N i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [h d (hc.trans hd.le) hd',
    (ht.const_mul_atTop (sub_pos.mpr hd)).eventually (eventually_ge_atTop
      ((k:ℝ)+c*b))] with i hi hl
  have hx : (J i:ℝ) ≤ N i + (b:ℝ) := by exact_mod_cast hj i
  have hk : (M i:ℝ) ≤ (↑(M i - k) : ℝ) + (k:ℝ) := by
    exact_mod_cast (by omega : M i ≤ M i - k + k)
  change (k:ℝ) + c*b ≤ (d - c) * N i at hl
  linarith only [hi,hl,hk,mul_le_mul_of_nonneg_left hx hc]

end Rati.Learning.SampleConversion
