/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryWaiting

/-!
# Anytime one-sided tests and time to detection

Use the likelihood ratio of a candidate v against fair actions.
Every truth pointing in the opposite direction is controlled by
the same threshold, even when the truth varies with time.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.Waiting

open Rati.Learning Classification BinaryRegression DiscountProbe MeasureTheory Filter Set
open scoped ENNReal

variable {u v : ℕ → ℝ} {n : ℕ} {E : Events} {δ t : ℝ}

def alarm (v : ℕ → ℝ) (δ : ℝ) : Events := fun n a =>
  cost v n - Real.log δ ≤ total v n a

theorem cost_add_le (h : ∀ i, u i * v i ≤ 0) (n : ℕ) :
    cost (u+v) n ≤ cost u n + cost v n := by
  rw [cost, cost, cost, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, ← Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
  apply Real.log_le_log (Real.cosh_pos _)
  rw [Real.cosh_add]
  apply add_le_of_nonpos_right
  rcases (mul_nonpos_iff.mp (h i)) with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.sinh_nonneg_iff.mpr hu)
      (Real.sinh_nonpos_iff.mpr hv)
  exact mul_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr hu)
    (Real.sinh_nonneg_iff.mpr hv)

theorem alarm_le (h : ∀ i, u i * v i ≤ 0) (hδ : 0 < δ) {a : Row n}
    (ha : alarm v δ n a) : truth u n a ≤ δ * truth (u+v) n a := by
  have hp (w : ℕ → ℝ) : 0 < truth w n a := law_pos _ _
  rw [← Real.log_le_log_iff (hp u) (mul_pos hδ (hp _)),
    Real.log_mul hδ.ne' (hp _).ne']
  change cost v n - Real.log δ ≤ total v n a at ha
  linarith only [total_log u a, total_log (u+v) a, total_plus u v a, cost_add_le h n, ha]

theorem alarm_safe (h : ∀ i, u i * v i ≤ 0) (hδ : 0 < δ) :
    (streamLaw u).real (PrefixEvent.ever (alarm v δ)) ≤ δ := by
  let q : Weight := fun n a => δ * truth (u+v) n a
  have hq : SuperWeight q := by
    refine ⟨fun n a => mul_nonneg hδ.le ((truth _ n).nonneg a), fun n a => ?_⟩
    unfold q
    rw [← mul_add]
    exact le_of_eq (congrArg (δ * ·) ((truth_coherent (u+v)).split n a))
  refine le_of_tendsto (PrefixEvent.deadline_limit (alarm v δ) (streamLaw u))
    (Eventually.of_forall fun m => ?_)
  have he := crossing_measure (X := coord) (D := truth u) (E := alarm v δ)
    (prefix_preserving u m) (truth_coherent u) hq (Nat.zero_le m)
    (fun _ _ _ _ ha => alarm_le h hδ ha)
  rw [show ∑ a, q 0 a = δ by simp only [q, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]]
    at he
  refine le_trans (measureReal_mono ?_) he
  intro s hs
  obtain ⟨n,hn,ha⟩ := (PrefixEvent.byTime_prefix (alarm v δ) m s).mp hs
  exact ⟨n,⟨Nat.zero_le n, hn⟩,ha⟩

theorem union_safe {I : Type*} [Countable I] {F : I → Events} {p : I → ℝ}
    (h : ∀ i, (streamLaw u).real (PrefixEvent.ever (F i)) ≤ p i)
    (hs : HasSum p δ) :
    (streamLaw u).real (PrefixEvent.ever (fun n a => ∃ i, F i n a)) ≤ δ := by
  have hp (i : I) : 0 ≤ p i := measureReal_nonneg.trans (h i)
  have he := (measure_iUnion_le (μ := streamLaw u) (fun i => PrefixEvent.ever (F i))).trans
    (tsum_le_tsum (g := fun i => ENNReal.ofReal (p i)) (fun i => by
      have hi := ENNReal.ofReal_le_ofReal (h i)
      rw [ofReal_measureReal] at hi
      exact hi))
  rw [← ENNReal.ofReal_tsum_of_nonneg hp hs.summable, hs.tsum_eq] at he
  refine le_trans (measureReal_mono ?_) (le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top he)
    (le_of_eq (ENNReal.toReal_ofReal (hs.nonneg hp))))
  rintro s ⟨n,i, ha⟩
  exact mem_iUnion.mpr ⟨i,n,ha⟩

theorem total_scale (t : ℝ) (v : ℕ → ℝ) (a : Row n) :
    total (t • v) n a = t * total v n a := by
  simp only [total, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem info_scale (t : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    info (t • v) n = t ^ 2 * info v n := by
  simp only [info, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow]

theorem tail_screen (v : ℕ → ℝ) (b : ℝ) (u : ℕ → ℝ)
    (h : ∀ a : Row n, b ≤ total v n a → E n a) :
    tail u E n ≤ Real.exp (b + cost (u-v) n - cost u n) := by
  classical
  rw [tail_eq, ProbDist.chance, ProbDist.expect]
  conv => rhs; rw [← mul_one (Real.exp _), ← (truth (u-v) n).sum_eq_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : PrefixEvent.byTime E n a
  · rw [ite_eq_right (not_not.mpr ha), mul_zero]
    exact mul_nonneg (Real.exp_pos _).le ((truth _ _).nonneg _)
  have ht : total v n a < b := lt_of_not_ge fun he => ha ⟨n,le_rfl,h a he⟩
  rw [ite_eq_left ha, mul_one, truth_ratio u (u-v) a, sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (sub_le_sub (add_le_add_left ht.le _) le_rfl)) ((truth _ _).nonneg _)

/-- Approximate the true path u by v. Test any positive multiple of
v, paying one complexity term and a squared approximation error. -/
theorem tail_upper (v : ℕ → ℝ) (ht : 0 < t) (u : ℕ → ℝ)
    (h : ∀ a, alarm (t • v) δ n a → E n a) :
    tail u E n ≤ Real.exp (t * info v n / 2 - Real.log δ / t +
      info (u-v) n / 2 - cost u n) := by
  have he (a : Row n) (ha : t * info v n / 2 - Real.log δ / t ≤ total v n a) : E n a := by
    apply h a
    rw [alarm, total_scale]
    have hc := cost_le (t • v) n
    rw [info_scale] at hc
    have hh := mul_le_mul_of_nonneg_left ha ht.le
    rw [mul_sub, mul_div_cancel₀ _ ht.ne'] at hh
    linarith only [hh, hc]
  exact (tail_screen v _ u he).trans (Real.exp_le_exp.mpr
    (sub_le_sub (add_le_add_right (cost_le (u-v) n) _) le_rfl))

end Rati.SLT.BinaryEvidence.Waiting
