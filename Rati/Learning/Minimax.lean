/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FiniteSample
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Total Variation, Pinsker's Inequality, Le Cam's Lower Bound, and Fano's Inequality

Statistical lower bounds and information-theoretic metric inequalities built on
`Rati.Learning.Channel`, `Rati.Learning.Information`, and `Rati.Learning.FiniteSample`:

## Main definitions & results

1. **`ℝ`-free Total Variation Distance (`tvDist`)**:
   * `tvDist p q := (1 / 2) * ∑ x, |p x - q x|` over any linearly ordered field `R`.
   * Metric properties: `tvDist_nonneg`, `tvDist_self`, `tvDist_symm`, `tvDist_eq_zero_iff`,
     `tvDist_le_one`, `tvDist_triangle`.
   * Variational / Scheffé representations: `tvDist_eq_sum_max`, `tvDist_eq_sum_pos`,
     `abs_event_sub_le_tvDist`, `abs_expect_sub_le_tvDist_of_bounds`, `abs_expect_sub_le_tvDist`.
   * Data Processing Inequality: `tvDist_bind_le`, `tvDist_comp_le`,
     `tvDist_le_of_blackwellDominates`.
2. **Pinsker's Inequality** (over `ℝ`):
   * `binary_pinsker_ineq`: 1D binary Pinsker inequality via mean-value monotonicity.
   * `pinsker_ineq`: `2 * (tvDist p q) ^ 2 ≤ klDiv p q` under `AbsCont p q`, via `log_sum_ineq`.
   * `tvDist_le_sqrt_klDiv`: `tvDist p q ≤ Real.sqrt (klDiv p q / 2)`.
3. **Le Cam's Two-Point Minimax Lower Bound & Finite-`T` Sample Complexity**:
   * `errorProb` (deterministic estimators `Y → Θ`) and `randErrorProb` (randomized decoding
     channels `Channel Y Θ R`), with `randErrorProb_ofDet`.
   * `ℝ`-free `lecam_two_point_rand` and `lecam_two_point`:
     `(1 - tvDist (K false) (K true)) / 2 ≤ errorProb ProbDist.uniform K est`.
   * Finite-`T` KL lower bounds `lecam_iid_kl_lower_rand`, `lecam_iid_kl_lower`, and
     sample-complexity corollaries `lecam_sample_complexity_rand`, `lecam_sample_complexity`.
4. **Fano's Inequality** (over `ℝ`):
   * `binaryEntropy`, `binaryEntropy_nonneg`, `binaryEntropy_le_log_two`.
   * `fano_ineq` and `fano_ineq_rand`:
     `condEntropy μ K ≤ binaryEntropy pe + pe * Real.log (Fintype.card Θ - 1)`.
   * Corollaries: `fano_error_lower`, `fano_error_lower_rand`, `fano_uniform_error_lower`,
     `fano_uniform_error_lower_rand`, `fano_iid_uniform_error_lower`, and
     `fano_iid_sample_complexity`.
-/

namespace Rati.Learning

/-! ### §1 Total Variation Distance (`ℝ`-free) -/

section TotalVariation

variable {Θ α β R : Type*} [Fintype α] [Fintype β]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Total variation distance `TV(p, q) = (1 / 2) * ∑ x, |p x - q x|` over a linearly ordered
field `R`. -/
def tvDist (p q : ProbDist α R) : R :=
  (1 / 2 : R) * ∑ x : α, |p x - q x|

lemma tvDist_nonneg (p q : ProbDist α R) : 0 ≤ tvDist p q := by
  unfold tvDist
  refine mul_nonneg ?_ (Finset.sum_nonneg fun x _ => abs_nonneg _)
  positivity

@[simp]
lemma tvDist_self (p : ProbDist α R) : tvDist p p = 0 := by
  simp [tvDist]

omit [IsStrictOrderedRing R] in
lemma tvDist_symm (p q : ProbDist α R) : tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm (p x) (q x)

lemma tvDist_eq_zero_iff (p q : ProbDist α R) : tvDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold tvDist at h
    have hhalf : (1 / 2 : R) ≠ 0 := by positivity
    have hsum : ∑ x : α, |p x - q x| = 0 := (mul_eq_zero.mp h).resolve_left hhalf
    have hall : ∀ x ∈ (Finset.univ : Finset α), |p x - q x| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg _).mp hsum
    ext x
    exact sub_eq_zero.mp (abs_eq_zero.mp (hall x (Finset.mem_univ x)))
  · rintro rfl
    exact tvDist_self p

lemma tvDist_le_one (p q : ProbDist α R) : tvDist p q ≤ 1 := by
  unfold tvDist
  have hsum : ∑ x : α, |p x - q x| ≤ 2 := by
    calc ∑ x : α, |p x - q x|
        ≤ ∑ x : α, (p x + q x) := by
          refine Finset.sum_le_sum fun x _ => ?_
          calc |p x - q x| ≤ |p x| + |q x| := abs_sub (p x) (q x)
            _ = p x + q x := by
              rw [abs_of_nonneg (p.nonneg x), abs_of_nonneg (q.nonneg x)]
      _ = ∑ x : α, p x + ∑ x : α, q x := Finset.sum_add_distrib
      _ = 2 := by rw [p.sum_eq_one, q.sum_eq_one]; norm_num
  have hhalf : (0 : R) ≤ 1 / 2 := by positivity
  calc (1 / 2 : R) * ∑ x : α, |p x - q x|
      ≤ (1 / 2 : R) * 2 := mul_le_mul_of_nonneg_left hsum hhalf
    _ = 1 := by ring

lemma tvDist_triangle (p q r : ProbDist α R) : tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun x _ => abs_sub_le (p x) (q x) (r x)

/-- Scheffé positive-part identity: `TV(p, q) = ∑ x, max (p x - q x) 0`. -/
lemma tvDist_eq_sum_max (p q : ProbDist α R) :
    tvDist p q = ∑ x : α, max (p x - q x) 0 := by
  have hpt : ∀ x : α, (2 : R) * max (p x - q x) 0 = |p x - q x| + (p x - q x) := by
    intro x
    rcases le_total 0 (p x - q x) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have hsum : (2 : R) * ∑ x : α, max (p x - q x) 0 = ∑ x : α, |p x - q x| := by
    rw [Finset.mul_sum]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one,
      sub_self, add_zero]
  unfold tvDist
  rw [← hsum]
  ring

/-- Scheffé event identity: `TV(p, q) = ∑_{x : q x ≤ p x} (p x - q x)`. -/
lemma tvDist_eq_sum_pos (p q : ProbDist α R) :
    tvDist p q = ∑ x ∈ Finset.univ.filter (fun x => q x ≤ p x), (p x - q x) := by
  rw [tvDist_eq_sum_max, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · exact max_eq_left (sub_nonneg.mpr h)
  · exact max_eq_right (sub_nonpos.mpr (le_of_not_ge h))

lemma event_sub_le_tvDist (p q : ProbDist α R) (S : Finset α) :
    ∑ x ∈ S, p x - ∑ x ∈ S, q x ≤ tvDist p q := by
  rw [tvDist_eq_sum_max, ← Finset.sum_sub_distrib]
  calc ∑ x ∈ S, (p x - q x)
      ≤ ∑ x ∈ S, max (p x - q x) 0 := Finset.sum_le_sum fun x _ => le_max_left _ _
    _ ≤ ∑ x ∈ Finset.univ, max (p x - q x) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun x _ _ => le_max_right _ _

/-- Event-probability discrepancy bound: `|p(S) - q(S)| ≤ TV(p, q)` for every event `S`. -/
theorem abs_event_sub_le_tvDist (p q : ProbDist α R) (S : Finset α) :
    |∑ x ∈ S, p x - ∑ x ∈ S, q x| ≤ tvDist p q := by
  rw [abs_le]
  refine ⟨?_, event_sub_le_tvDist p q S⟩
  have h := event_sub_le_tvDist q p S
  rw [tvDist_symm] at h
  linarith

/-- Expectation discrepancy bound for any bounded function `a ≤ f ≤ b`:
`|𝔼_p[f] - 𝔼_q[f]| ≤ (b - a) * TV(p, q)`. -/
theorem abs_expect_sub_le_tvDist_of_bounds (p q : ProbDist α R) (f : α → R) {a b : R}
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    |p.expect f - q.expect f| ≤ (b - a) * tvDist p q := by
  have hone : ∀ p' q' : ProbDist α R, p'.expect f - q'.expect f ≤ (b - a) * tvDist p' q' := by
    intro p' q'
    have hshift : p'.expect f - q'.expect f = ∑ x : α, (p' x - q' x) * (f x - a) := by
      unfold ProbDist.expect
      have h0 : ∑ x : α, (p' x - q' x) * a = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, p'.sum_eq_one, q'.sum_eq_one,
          sub_self, zero_mul]
      calc ∑ x : α, p' x * f x - ∑ x : α, q' x * f x
          = ∑ x : α, (p' x - q' x) * f x := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x : α, (p' x - q' x) * f x - ∑ x : α, (p' x - q' x) * a := by rw [h0, sub_zero]
        _ = ∑ x : α, (p' x - q' x) * (f x - a) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
    rw [hshift, tvDist_eq_sum_max, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases le_total 0 (p' x - q' x) with h | h
    · rw [max_eq_left h]
      calc (p' x - q' x) * (f x - a)
          ≤ (p' x - q' x) * (b - a) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right (hb x) a) h
        _ = (b - a) * (p' x - q' x) := mul_comm _ _
    · rw [max_eq_right h, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (ha x))
  rw [abs_le]
  refine ⟨?_, hone p q⟩
  have h := hone q p
  rw [tvDist_symm] at h
  linarith

/-- Expectation discrepancy bound for `[0, 1]`-valued functions:
`|𝔼_p[f] - 𝔼_q[f]| ≤ TV(p, q)`. -/
theorem abs_expect_sub_le_tvDist (p q : ProbDist α R) (f : α → R)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    |p.expect f - q.expect f| ≤ tvDist p q := by
  simpa using abs_expect_sub_le_tvDist_of_bounds p q f h0 h1

/-- **Data Processing Inequality for Total Variation (kernel bind form)**:
pushing `p` and `q` through any Markov channel `G` cannot increase TV distance. -/
theorem tvDist_bind_le (p q : ProbDist α R) (G : Channel α β R) :
    tvDist (p.bind G.kernel) (q.bind G.kernel) ≤ tvDist p q := by
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ y : β, |p.bind G.kernel y - q.bind G.kernel y|
      = ∑ y : β, |∑ x : α, (p x - q x) * G x y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [ProbDist.bind_apply, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ y : β, ∑ x : α, |(p x - q x) * G x y| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : β, ∑ x : α, |p x - q x| * G x y := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg ((G x).nonneg y)]
    _ = ∑ x : α, |p x - q x| * ∑ y : β, G x y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : α, |p x - q x| := by
        refine Finset.sum_congr rfl fun x _ => by rw [(G x).sum_eq_one, mul_one]

/-- **Data Processing Inequality for Total Variation (channel composition form)**:
garbling a channel `K` by `G` cannot increase pairwise TV distance. -/
theorem tvDist_comp_le (K : Channel Θ α R) (G : Channel α β R) (θ₁ θ₂ : Θ) :
    tvDist (G.comp K θ₁) (G.comp K θ₂) ≤ tvDist (K θ₁) (K θ₂) :=
  tvDist_bind_le (K θ₁) (K θ₂) G

/-- Blackwell dominance implies pointwise TV dominance between every pair of hypotheses. -/
theorem tvDist_le_of_blackwellDominates {K₁ : Channel Θ α R} {K₂ : Channel Θ β R}
    (hdom : K₁.BlackwellDominates K₂) (θ₁ θ₂ : Θ) :
    tvDist (K₂ θ₁) (K₂ θ₂) ≤ tvDist (K₁ θ₁) (K₁ θ₂) := by
  rcases hdom with ⟨G, rfl⟩
  exact tvDist_comp_le K₁ G θ₁ θ₂

end TotalVariation

/-! ### §2 Pinsker's Inequality (over `ℝ`) -/

section Pinsker

variable {α : Type*} [Fintype α]

/-- Boundary case `a = 0` of binary Pinsker: `2 * b ^ 2 ≤ -log (1 - b)` for `b ∈ [0, 1)`. -/
private lemma binary_pinsker_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    2 * b ^ 2 ≤ -Real.log (1 - b) := by
  let h : ℝ → ℝ := fun t => -Real.log (1 - t) - 2 * t ^ 2
  have hderiv_at : ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivAt h ((1 - 2 * t) ^ 2 / (1 - t)) t := by
    intro t ht
    have ht1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt ht.2 hb1)
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t :=
      h1.log (ne_of_gt ht1)
    have h3 : HasDerivAt (fun x : ℝ => -Real.log (1 - x)) (-(-1 / (1 - t))) t := h2.neg
    have h4 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t ^ 1)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
    have h5 : HasDerivAt h (-(-1 / (1 - t)) - 2 * (2 * t ^ 1)) t := h3.sub h4
    have hEq : -(-1 / (1 - t)) - 2 * (2 * t ^ 1) = (1 - 2 * t) ^ 2 / (1 - t) := by
      have hne : 1 - t ≠ 0 := ne_of_gt ht1
      field_simp [hne]
      ring
    rwa [hEq] at h5
  have hcont : ContinuousOn h (Set.Icc 0 b) := fun t ht =>
    (hderiv_at t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc 0 b)) := fun t ht =>
    (hderiv_at t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) b), 0 ≤ deriv h t := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) b := interior_subset ht
    rw [(hderiv_at t htIcc).deriv]
    have ht1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt htIcc.2 hb1)
    positivity
  have hmono : MonotoneOn h (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont hdiff hnonneg
  have hle : h 0 ≤ h b := hmono ⟨le_rfl, hb0⟩ ⟨hb0, le_rfl⟩ hb0
  have h0 : h 0 = 0 := by simp [h]
  dsimp only [h] at hle h0
  linarith

/-- **1D Binary Pinsker Inequality**: for `a, b ∈ [0, 1]` with `a ≠ 0 → b ≠ 0` and
`1 - a ≠ 0 → 1 - b ≠ 0`,
`2 * (a - b) ^ 2 ≤ a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b))`. -/
theorem binary_pinsker_ineq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : a ≠ 0 → b ≠ 0) (h1 : 1 - a ≠ 0 → 1 - b ≠ 0) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  by_cases ha_eq0 : a = 0
  · subst ha_eq0
    have h1b : 1 - b ≠ 0 := h1 (by norm_num)
    have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 (fun h => h1b (by linarith))
    have hbp := binary_pinsker_zero hb0 hb_lt1
    have hEq : (0 : ℝ) * Real.log (0 / b) + (1 - 0) * Real.log ((1 - 0) / (1 - b)) =
        -Real.log (1 - b) := by
      simp [Real.log_inv]
    rw [hEq]
    linarith
  · by_cases ha_eq1 : a = 1
    · subst ha_eq1
      have hb_ne0 : b ≠ 0 := h0 one_ne_zero
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_ne0)
      have hbp := binary_pinsker_zero (sub_nonneg.mpr hb1) (by linarith : 1 - b < 1)
      have hEq : (1 : ℝ) * Real.log (1 / b) + (1 - 1) * Real.log ((1 - 1) / (1 - b)) =
          -Real.log b := by
        simp [Real.log_inv]
      rw [hEq]
      have hsub : 1 - (1 - b) = b := by ring
      rw [hsub] at hbp
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_eq1
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm (h0 ha_eq0))
      have h1a_ne0 : 1 - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt ha_lt1)
      have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 (fun h => h1 h1a_ne0 (by linarith))
      let g : ℝ → ℝ := fun t =>
        a * Real.log a - a * Real.log t + (1 - a) * Real.log (1 - a) -
          (1 - a) * Real.log (1 - t) - 2 * (a - t) ^ 2
      have hderiv_at : ∀ t : ℝ, 0 < t → t < 1 →
          HasDerivAt g ((t - a) * (1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
        intro t ht0 ht1
        have ht1' : 0 < 1 - t := sub_pos.mpr ht1
        have hd_log_t : HasDerivAt (fun x : ℝ => a * Real.log x) (a * t⁻¹) t :=
          (Real.hasDerivAt_log (ne_of_gt ht0)).const_mul a
        have hd_1sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
          (hasDerivAt_id t).const_sub (1 : ℝ)
        have hd_log_1sub :
            HasDerivAt (fun x : ℝ => (1 - a) * Real.log (1 - x))
              ((1 - a) * (-1 / (1 - t))) t :=
          (hd_1sub.log (ne_of_gt ht1')).const_mul (1 - a)
        have hd_asub : HasDerivAt (fun x : ℝ => a - x) (-1) t :=
          (hasDerivAt_id t).const_sub a
        have hd_sq :
            HasDerivAt (fun x : ℝ => 2 * (a - x) ^ 2) (2 * (2 * (a - t) ^ 1 * (-1))) t := by
          simpa using (hd_asub.pow 2).const_mul (2 : ℝ)
        have hd_c1 : HasDerivAt (fun _ : ℝ => a * Real.log a) 0 t := hasDerivAt_const t _
        have hd_c2 : HasDerivAt (fun _ : ℝ => (1 - a) * Real.log (1 - a)) 0 t :=
          hasDerivAt_const t _
        have hd_g : HasDerivAt g
            (0 - a * t⁻¹ + 0 - (1 - a) * (-1 / (1 - t)) -
              2 * (2 * (a - t) ^ 1 * (-1))) t :=
          (((hd_c1.sub hd_log_t).add hd_c2).sub hd_log_1sub).sub hd_sq
        have hEq : 0 - a * t⁻¹ + 0 - (1 - a) * (-1 / (1 - t)) -
            2 * (2 * (a - t) ^ 1 * (-1)) =
            (t - a) * (1 - 2 * t) ^ 2 / (t * (1 - t)) := by
          have hne0 : t ≠ 0 := ne_of_gt ht0
          have hne1 : 1 - t ≠ 0 := ne_of_gt ht1'
          field_simp [hne0, hne1]
          ring
        rwa [hEq] at hd_g
      have hga : g a = 0 := by dsimp only [g]; ring
      have hgb : g b = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) -
          2 * (a - b) ^ 2 := by
        dsimp only [g]
        rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos),
          Real.log_div (ne_of_gt (sub_pos.mpr ha_lt1)) (ne_of_gt (sub_pos.mpr hb_lt1))]
        ring
      have hgb_nn : 0 ≤ g b := by
        rcases le_total a b with hab | hba
        · have hcont : ContinuousOn g (Set.Icc a b) := fun t ht =>
            (hderiv_at t (lt_of_lt_of_le ha_pos ht.1)
              (lt_of_le_of_lt ht.2 hb_lt1)).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ g (interior (Set.Icc a b)) := fun t ht => by
            have htIcc := interior_subset ht
            exact (hderiv_at t (lt_of_lt_of_le ha_pos htIcc.1)
              (lt_of_le_of_lt htIcc.2 hb_lt1)).differentiableAt.differentiableWithinAt
          have hnonneg : ∀ t ∈ interior (Set.Icc a b), 0 ≤ deriv g t := by
            intro t ht
            have htIcc := interior_subset ht
            have ht0 : 0 < t := lt_of_lt_of_le ha_pos htIcc.1
            have ht1 : t < 1 := lt_of_le_of_lt htIcc.2 hb_lt1
            rw [(hderiv_at t ht0 ht1).deriv]
            have hta : 0 ≤ t - a := sub_nonneg.mpr htIcc.1
            have ht1' : 0 < 1 - t := sub_pos.mpr ht1
            positivity
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff hnonneg
          have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
          linarith
        · have hcont : ContinuousOn g (Set.Icc b a) := fun t ht =>
            (hderiv_at t (lt_of_lt_of_le hb_pos ht.1)
              (lt_of_le_of_lt ht.2 ha_lt1)).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ g (interior (Set.Icc b a)) := fun t ht => by
            have htIcc := interior_subset ht
            exact (hderiv_at t (lt_of_lt_of_le hb_pos htIcc.1)
              (lt_of_le_of_lt htIcc.2 ha_lt1)).differentiableAt.differentiableWithinAt
          have hnonpos : ∀ t ∈ interior (Set.Icc b a), deriv g t ≤ 0 := by
            intro t ht
            have htIcc := interior_subset ht
            have ht0 : 0 < t := lt_of_lt_of_le hb_pos htIcc.1
            have ht1 : t < 1 := lt_of_le_of_lt htIcc.2 ha_lt1
            rw [(hderiv_at t ht0 ht1).deriv]
            have hta : t - a ≤ 0 := sub_nonpos.mpr htIcc.2
            have ht1' : 0 < 1 - t := sub_pos.mpr ht1
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hta (sq_nonneg _))
              (le_of_lt (mul_pos ht0 ht1'))
          have hanti := antitoneOn_of_deriv_nonpos (convex_Icc b a) hcont hdiff hnonpos
          have hle := hanti ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
          linarith
      linarith

/-- **Pinsker's Inequality**: `2 * TV(p, q) ^ 2 ≤ D_KL(p ‖ q)` whenever `supp(p) ⊆ supp(q)`. -/
theorem pinsker_ineq (p q : ProbDist α ℝ) (habs : AbsCont p q) :
    2 * (tvDist p q) ^ 2 ≤ klDiv p q := by
  classical
  let S : Finset α := Finset.univ.filter (fun x => q x ≤ p x)
  let a : ℝ := ∑ x ∈ S, p x
  let b : ℝ := ∑ x ∈ S, q x
  have ha_compl : ∑ x ∈ Sᶜ, p x = 1 - a := by
    have hsum := Finset.sum_add_sum_compl S p.prob
    rw [p.sum_eq_one] at hsum
    linarith
  have hb_compl : ∑ x ∈ Sᶜ, q x = 1 - b := by
    have hsum := Finset.sum_add_sum_compl S q.prob
    rw [q.sum_eq_one] at hsum
    linarith
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => p.nonneg x
  have ha1 : a ≤ 1 := by
    have hnn : 0 ≤ ∑ x ∈ Sᶜ, p x := Finset.sum_nonneg fun x _ => p.nonneg x
    linarith
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => q.nonneg x
  have hb1 : b ≤ 1 := by
    have hnn : 0 ≤ ∑ x ∈ Sᶜ, q x := Finset.sum_nonneg fun x _ => q.nonneg x
    linarith
  have hab0 : a ≠ 0 → b ≠ 0 := by
    intro ha_ne hb_eq
    have hq0 : ∀ x ∈ S, q x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => q.nonneg x).mp hb_eq
    have hp0 : ∀ x ∈ S, p x = 0 := fun x hx => by
      by_contra hne
      exact habs x hne (hq0 x hx)
    exact ha_ne (Finset.sum_eq_zero hp0)
  have hab1 : 1 - a ≠ 0 → 1 - b ≠ 0 := by
    intro ha_ne hb_eq
    rw [← hb_compl] at hb_eq
    have hq0 : ∀ x ∈ Sᶜ, q x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => q.nonneg x).mp hb_eq
    have hp0 : ∀ x ∈ Sᶜ, p x = 0 := fun x hx => by
      by_contra hne
      exact habs x hne (hq0 x hx)
    have h0 : 1 - a = 0 := by rw [← ha_compl]; exact Finset.sum_eq_zero hp0
    exact ha_ne h0
  have hls1 : a * Real.log (a / b) ≤ ∑ x ∈ S, p x * Real.log (p x / q x) :=
    log_sum_ineq S p.prob q.prob (fun x _ => p.nonneg x) (fun x _ => q.nonneg x)
      (fun x _ hx => habs x hx)
  have hls2 : (1 - a) * Real.log ((1 - a) / (1 - b)) ≤
      ∑ x ∈ Sᶜ, p x * Real.log (p x / q x) := by
    rw [← ha_compl, ← hb_compl]
    exact log_sum_ineq Sᶜ p.prob q.prob (fun x _ => p.nonneg x) (fun x _ => q.nonneg x)
      (fun x _ hx => habs x hx)
  have hkl_split : klDiv p q =
      (∑ x ∈ S, p x * Real.log (p x / q x)) + (∑ x ∈ Sᶜ, p x * Real.log (p x / q x)) := by
    unfold klDiv
    exact (Finset.sum_add_sum_compl S (fun x => p x * Real.log (p x / q x))).symm
  have htv : tvDist p q = a - b := by
    rw [tvDist_eq_sum_pos, Finset.sum_sub_distrib]
  have hbin := binary_pinsker_ineq ha0 ha1 hb0 hb1 hab0 hab1
  rw [htv, hkl_split]
  linarith

/-- Square-root form of Pinsker's inequality: `TV(p, q) ≤ √(D_KL(p ‖ q) / 2)`. -/
theorem tvDist_le_sqrt_klDiv (p q : ProbDist α ℝ) (habs : AbsCont p q) :
    tvDist p q ≤ Real.sqrt (klDiv p q / 2) := by
  have hp := pinsker_ineq p q habs
  have hsq : (tvDist p q) ^ 2 ≤ klDiv p q / 2 := by linarith
  exact Real.le_sqrt_of_sq_le hsq

end Pinsker

/-! ### §3 Le Cam's Two-Point Minimax Lower Bound & Finite-`T` Sample Complexity -/

section LeCamAlgebraic

variable {Θ Y R : Type*} [Fintype Θ] [Fintype Y]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Misclassification (0–1 error) probability `ℙ_{(Θ, Y) ∼ μ ⊗ K}(est Y ≠ Θ)` of a
deterministic estimator `est : Y → Θ`. -/
def errorProb [DecidableEq Θ] (μ : ProbDist Θ R) (K : Channel Θ Y R) (est : Y → Θ) : R :=
  ∑ θ : Θ, ∑ y : Y, if est y ≠ θ then μ θ * K θ y else 0

lemma errorProb_nonneg [DecidableEq Θ] (μ : ProbDist Θ R) (K : Channel Θ Y R) (est : Y → Θ) :
    0 ≤ errorProb μ K est := by
  unfold errorProb
  refine Finset.sum_nonneg fun θ _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (μ.nonneg θ) ((K θ).nonneg y)
  · exact le_rfl

lemma one_sub_errorProb [DecidableEq Θ] (μ : ProbDist Θ R) (K : Channel Θ Y R) (est : Y → Θ) :
    1 - errorProb μ K est = ∑ θ : Θ, ∑ y : Y, if est y = θ then μ θ * K θ y else 0 := by
  have hsum : (∑ θ : Θ, ∑ y : Y, if est y = θ then μ θ * K θ y else 0) +
      errorProb μ K est = 1 := by
    unfold errorProb
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ θ : Θ,
        (∑ y : Y, if est y = θ then μ θ * K θ y else 0) +
          (∑ y : Y, if est y ≠ θ then μ θ * K θ y else 0) = μ θ := by
      intro θ
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ y : Y,
          (if est y = θ then μ θ * K θ y else 0) +
            (if est y ≠ θ then μ θ * K θ y else 0) = μ θ * K θ y := by
        intro y
        by_cases h : est y = θ <;> simp [h]
      simp_rw [hpt, ← Finset.mul_sum, (K θ).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact μ.sum_eq_one
  linarith

lemma errorProb_le_one [DecidableEq Θ] (μ : ProbDist Θ R) (K : Channel Θ Y R) (est : Y → Θ) :
    errorProb μ K est ≤ 1 := by
  have hnn : 0 ≤ 1 - errorProb μ K est := by
    rw [one_sub_errorProb]
    refine Finset.sum_nonneg fun θ _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact mul_nonneg (μ.nonneg θ) ((K θ).nonneg y)
    · exact le_rfl
  linarith

/-- Misclassification (0–1 error) probability `ℙ(Θ̂ ≠ Θ)` of a randomized estimator
(decoding channel) `est : Channel Y Θ R`, where `Θ̂ ∼ est(· | Y)`. -/
def randErrorProb (μ : ProbDist Θ R) (K : Channel Θ Y R) (est : Channel Y Θ R) : R :=
  ∑ θ : Θ, μ θ * (1 - (est.comp K) θ θ)

lemma randErrorProb_nonneg (μ : ProbDist Θ R) (K : Channel Θ Y R) (est : Channel Y Θ R) :
    0 ≤ randErrorProb μ K est := by
  unfold randErrorProb
  refine Finset.sum_nonneg fun θ _ =>
    mul_nonneg (μ.nonneg θ) (sub_nonneg.mpr ((est.comp K θ).le_one θ))

lemma randErrorProb_le_one (μ : ProbDist Θ R) (K : Channel Θ Y R) (est : Channel Y Θ R) :
    randErrorProb μ K est ≤ 1 := by
  unfold randErrorProb
  calc ∑ θ : Θ, μ θ * (1 - (est.comp K) θ θ)
      ≤ ∑ θ : Θ, μ θ * 1 :=
        Finset.sum_le_sum fun θ _ =>
          mul_le_mul_of_nonneg_left
            (sub_le_self 1 ((est.comp K θ).nonneg θ)) (μ.nonneg θ)
    _ = 1 := by simp [μ.sum_eq_one]

/-- Randomized error probability specializes to deterministic `errorProb` on `Channel.ofDet`. -/
lemma randErrorProb_ofDet [DecidableEq Θ] (μ : ProbDist Θ R) (K : Channel Θ Y R)
    (est : Y → Θ) :
    randErrorProb μ K (Channel.ofDet est) = errorProb μ K est := by
  unfold randErrorProb errorProb
  refine Finset.sum_congr rfl fun θ _ => ?_
  have hsub : 1 - (Channel.ofDet (R := R) est).comp K θ θ =
      ∑ y : Y, if est y ≠ θ then K θ y else 0 := by
    simp only [Channel.comp_apply, Channel.ofDet_apply]
    calc (1 : R) - ∑ y : Y, K θ y * (if θ = est y then 1 else 0)
        = (∑ y : Y, K θ y) - ∑ y : Y, K θ y * (if θ = est y then 1 else 0) := by
          rw [(K θ).sum_eq_one]
      _ = ∑ y : Y, (K θ y - K θ y * (if θ = est y then 1 else 0)) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ y : Y, if est y ≠ θ then K θ y else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : est y = θ
          · simp [h]
          · have h' : θ ≠ est y := Ne.symm h
            simp [h, h']
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- `randErrorProb` equals deterministic `errorProb` of the identity decoder on `est.comp K`. -/
lemma randErrorProb_eq_errorProb_comp_id [DecidableEq Θ] (μ : ProbDist Θ R)
    (K : Channel Θ Y R) (est : Channel Y Θ R) :
    randErrorProb μ K est = errorProb μ (est.comp K) _root_.id := by
  unfold randErrorProb errorProb
  refine Finset.sum_congr rfl fun θ _ => ?_
  have hsub : 1 - (est.comp K) θ θ =
      ∑ θ' : Θ, if θ' ≠ θ then (est.comp K) θ θ' else 0 := by
    have h1 : (1 : R) = ∑ θ' : Θ, (est.comp K) θ θ' := (est.comp K θ).sum_eq_one.symm
    have hsplit : ∑ θ' : Θ, (est.comp K) θ θ' =
        (est.comp K) θ θ + ∑ θ' : Θ, if θ' ≠ θ then (est.comp K) θ θ' else 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun θ' => (est.comp K) θ θ') (Finset.mem_univ θ)]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext θ'
      simp
    linarith
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ' _ => ?_
  simp only [id_eq]
  split_ifs <;> simp

/-- Exact binary uniform identity for any randomized estimator `est : Channel Y Bool R`. -/
lemma randErrorProb_bool_uniform (K : Channel Bool Y R) (est : Channel Y Bool R) :
    randErrorProb ProbDist.uniform K est =
      (1 - ((est.comp K) true true - (est.comp K) false true)) / 2 := by
  unfold randErrorProb
  rw [Fintype.sum_bool]
  simp only [ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat]
  have hf : (est.comp K) false true + (est.comp K) false false = 1 := by
    simpa [Fintype.sum_bool] using (est.comp K false).sum_eq_one
  have h2 : (2 : R) ≠ 0 := by positivity
  have hsub : (est.comp K) false false = 1 - (est.comp K) false true := by linarith
  rw [hsub]
  field_simp [h2]
  ring

/-- **`ℝ`-free Le Cam's Two-Point Minimax Lower Bound (randomized estimators)**:
for uniform prior on `Bool` and any randomized decoder `est : Channel Y Bool R`,
`(1 - TV(K false, K true)) / 2 ≤ ℙ(Θ̂ ≠ Θ)`. -/
theorem lecam_two_point_rand (K : Channel Bool Y R) (est : Channel Y Bool R) :
    (1 - tvDist (K false) (K true)) / 2 ≤ randErrorProb ProbDist.uniform K est := by
  rw [randErrorProb_bool_uniform]
  have hev : (est.comp K) true true - (est.comp K) false true ≤
      tvDist (est.comp K true) (est.comp K false) := by
    have h := event_sub_le_tvDist (est.comp K true) (est.comp K false) {true}
    simpa using h
  have hdpi : tvDist (est.comp K true) (est.comp K false) ≤ tvDist (K false) (K true) := by
    rw [tvDist_symm (K false) (K true)]
    exact tvDist_comp_le K est true false
  have hle : (est.comp K) true true - (est.comp K) false true ≤ tvDist (K false) (K true) :=
    le_trans hev hdpi
  have h2 : (0 : R) ≤ 2 := by positivity
  exact div_le_div_of_nonneg_right (sub_le_sub_left hle 1) h2

/-- **`ℝ`-free Le Cam's Two-Point Minimax Lower Bound (deterministic estimators)**:
for uniform prior on `Bool` and any estimator `est : Y → Bool`,
`(1 - TV(K false, K true)) / 2 ≤ errorProb ProbDist.uniform K est`. -/
theorem lecam_two_point (K : Channel Bool Y R) (est : Y → Bool) :
    (1 - tvDist (K false) (K true)) / 2 ≤ errorProb ProbDist.uniform K est := by
  rw [← randErrorProb_ofDet]
  exact lecam_two_point_rand K (Channel.ofDet est)

end LeCamAlgebraic

section LeCamFiniteSample

variable {Y : Type*} [Fintype Y]

/-- Absolute continuity is preserved under `T`-fold i.i.d. products. -/
lemma AbsCont.iid {p q : ProbDist Y ℝ} (habs : AbsCont p q) (T : ℕ) :
    AbsCont (p.iid T) (q.iid T) := by
  intro ξ hne
  simp only [ProbDist.iid_apply] at hne ⊢
  rw [Finset.prod_ne_zero_iff] at hne ⊢
  exact fun t ht => habs (ξ t) (hne t ht)

/-- **Finite-`T` Le Cam KL Lower Bound (randomized estimators)**:
`(1 - √(T * D_KL(K false ‖ K true) / 2)) / 2 ≤ randErrorProb uniform (K.iid T) est`. -/
theorem lecam_iid_kl_lower_rand (K : Channel Bool Y ℝ)
    (habs : AbsCont (K false) (K true)) (T : ℕ)
    (est : Channel (Fin T → Y) Bool ℝ) :
    (1 - Real.sqrt ((T : ℝ) * klDiv (K false) (K true) / 2)) / 2 ≤
      randErrorProb ProbDist.uniform (K.iid T) est := by
  have hlc := lecam_two_point_rand (K.iid T) est
  have hpin := tvDist_le_sqrt_klDiv ((K false).iid T) ((K true).iid T) (habs.iid T)
  rw [klDiv_iid habs T] at hpin
  change tvDist ((K.iid T) false) ((K.iid T) true) ≤
    Real.sqrt ((T : ℝ) * klDiv (K false) (K true) / 2) at hpin
  linarith

/-- **Finite-`T` Le Cam KL Lower Bound (deterministic estimators)**:
`(1 - √(T * D_KL(K false ‖ K true) / 2)) / 2 ≤ errorProb uniform (K.iid T) est`. -/
theorem lecam_iid_kl_lower (K : Channel Bool Y ℝ)
    (habs : AbsCont (K false) (K true)) (T : ℕ) (est : (Fin T → Y) → Bool) :
    (1 - Real.sqrt ((T : ℝ) * klDiv (K false) (K true) / 2)) / 2 ≤
      errorProb ProbDist.uniform (K.iid T) est := by
  rw [← randErrorProb_ofDet]
  exact lecam_iid_kl_lower_rand K habs T (Channel.ofDet est)

/-- **Le Cam Finite-`T` Sample-Complexity Lower Bound (randomized estimators)**:
achieving binary error `< 1 / 4` requires `1 / (2 * D_KL(K false ‖ K true)) < T`. -/
theorem lecam_sample_complexity_rand (K : Channel Bool Y ℝ)
    (habs : AbsCont (K false) (K true)) {T : ℕ} (est : Channel (Fin T → Y) Bool ℝ)
    (herr : randErrorProb ProbDist.uniform (K.iid T) est < 1 / 4)
    (hkl : 0 < klDiv (K false) (K true)) :
    1 / (2 * klDiv (K false) (K true)) < (T : ℝ) := by
  have hlc := lecam_iid_kl_lower_rand K habs T est
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt ((T : ℝ) * klDiv (K false) (K true) / 2) := by linarith
  have hnn : 0 ≤ (T : ℝ) * klDiv (K false) (K true) / 2 := by positivity
  have hsq : (1 / 2 : ℝ) ^ 2 < (Real.sqrt ((T : ℝ) * klDiv (K false) (K true) / 2)) ^ 2 :=
    sq_lt_sq' (by linarith) hsqrt
  rw [Real.sq_sqrt hnn] at hsq
  have hmul : 1 < (T : ℝ) * (2 * klDiv (K false) (K true)) := by linarith
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * klDiv (K false) (K true))).mpr hmul

/-- **Le Cam Finite-`T` Sample-Complexity Lower Bound (deterministic estimators)**:
achieving binary error `< 1 / 4` requires `1 / (2 * D_KL(K false ‖ K true)) < T`. -/
theorem lecam_sample_complexity (K : Channel Bool Y ℝ)
    (habs : AbsCont (K false) (K true)) {T : ℕ} (est : (Fin T → Y) → Bool)
    (herr : errorProb ProbDist.uniform (K.iid T) est < 1 / 4)
    (hkl : 0 < klDiv (K false) (K true)) :
    1 / (2 * klDiv (K false) (K true)) < (T : ℝ) := by
  rw [← randErrorProb_ofDet] at herr
  exact lecam_sample_complexity_rand K habs (Channel.ofDet est) herr hkl

end LeCamFiniteSample

/-! ### §4 Binary Entropy & Fano's Inequality (over `ℝ`) -/

section Fano

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

/-- Binary Shannon entropy `h₂(p) = -(p * log p + (1 - p) * log (1 - p))` (in nats, with
`0 * log 0 = 0`). -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

lemma binaryEntropy_eq_negMulLog (p : ℝ) :
    binaryEntropy p = Real.negMulLog p + Real.negMulLog (1 - p) := by
  unfold binaryEntropy Real.negMulLog
  ring

@[simp]
lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

@[simp]
lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

lemma binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  unfold binaryEntropy
  ring_nf

lemma binaryEntropy_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binaryEntropy p := by
  rw [binaryEntropy_eq_negMulLog]
  exact add_nonneg (Real.negMulLog_nonneg h0 h1)
    (Real.negMulLog_nonneg (sub_nonneg.mpr h1) (by linarith))

/-- Maximum binary entropy: `binaryEntropy p ≤ log 2` for all `p ∈ [0, 1]`. -/
theorem binaryEntropy_le_log_two {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binaryEntropy p ≤ Real.log 2 := by
  let d : ProbDist Bool ℝ :=
    { prob := fun b => if b then p else 1 - p
      nonneg := fun b => by cases b <;> dsimp <;> linarith
      sum_eq_one := by simp }
  have hent : entropy d = binaryEntropy p := by
    rw [binaryEntropy_eq_negMulLog]
    unfold entropy
    simp [d]
  have hle := entropy_le_log_card d
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hle
  linarith

/-- Data Processing Inequality for conditional entropy: garbling cannot decrease `H(Θ | Y)`. -/
theorem condEntropy_le_condEntropy_comp (μ : ProbDist Θ ℝ)
    (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :
    condEntropy μ K ≤ condEntropy μ (G.comp K) := by
  have h := mutualInfo_comp_le μ K G
  unfold mutualInfo at h
  linarith

/-- **Fano's Inequality** (deterministic estimators):
for any finite parameter space `Θ` with `|Θ| ≥ 2`, prior `μ`, channel `K`, and estimator
`est : Y → Θ`, letting `pe := errorProb μ K est`,
`H(Θ | Y) ≤ h₂(pe) + pe * log (|Θ| - 1)`. -/
theorem fano_ineq [DecidableEq Θ] (hcard : 2 ≤ Fintype.card Θ)
    (μ : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (est : Y → Θ) :
    condEntropy μ K ≤
      binaryEntropy (errorProb μ K est) +
        errorProb μ K est * Real.log ((Fintype.card Θ : ℝ) - 1) := by
  set pe : ℝ := errorProb μ K est
  set M : ℝ := (Fintype.card Θ : ℝ) - 1
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have hc : (2 : ℝ) ≤ (Fintype.card Θ : ℝ) := Nat.cast_le.mpr hcard
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hpe0 : 0 ≤ pe := errorProb_nonneg μ K est
  have hpe1 : pe ≤ 1 := errorProb_le_one μ K est
  by_cases hpe_eq0 : pe = 0
  · -- Case `pe = 0`: `est y = θ` almost surely, so `H(Θ | Y) = 0`.
    have hzero : ∀ θ : Θ, ∀ y : Y, est y ≠ θ → μ θ * K θ y = 0 := by
      intro θ y hne
      have hall : ∀ θ' ∈ (Finset.univ : Finset Θ),
          (∑ y' : Y, if est y' ≠ θ' then μ θ' * K θ' y' else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ =>
          Finset.sum_nonneg fun y' _ => by
            split_ifs
            · exact mul_nonneg (μ.nonneg θ') ((K θ').nonneg y')
            · exact le_rfl).mp hpe_eq0
      have hall_y := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => by
        split_ifs
        · exact mul_nonneg (μ.nonneg θ) ((K θ).nonneg y')
        · exact le_rfl).mp (hall θ (Finset.mem_univ θ)) y (Finset.mem_univ y)
      simpa [hne] using hall_y
    have hcond0 : condEntropy μ K = 0 := by
      unfold condEntropy
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun θ _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases h : est y = θ
      · have hmarg : K.marginal μ y = μ θ * K θ y := by
          simp only [Channel.marginal_apply]
          rw [Finset.sum_eq_single θ]
          · intro θ' _ hne
            exact hzero θ' y (by rw [h]; exact Ne.symm hne)
          · intro hmem; exact absurd (Finset.mem_univ θ) hmem
        rw [hmarg]
        by_cases h0 : μ θ * K θ y = 0
        · simp [h0]
        · simp [div_self h0]
      · simp [hzero θ y h]
    rw [hpe_eq0, hcond0, binaryEntropy_zero, zero_mul, add_zero]
  · by_cases hpe_eq1 : pe = 1
    · -- Case `pe = 1`: `est y ≠ θ` almost surely, so each posterior is supported on `|Θ| - 1`
      -- points and has entropy `≤ log (|Θ| - 1)`.
      have h1sub : 1 - pe = 0 := by linarith
      rw [one_sub_errorProb] at h1sub
      have hzero : ∀ θ : Θ, ∀ y : Y, est y = θ → μ θ * K θ y = 0 := by
        intro θ y heq
        have hall : ∀ θ' ∈ (Finset.univ : Finset Θ),
            (∑ y' : Y, if est y' = θ' then μ θ' * K θ' y' else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun θ' _ =>
            Finset.sum_nonneg fun y' _ => by
              split_ifs
              · exact mul_nonneg (μ.nonneg θ') ((K θ').nonneg y')
              · exact le_rfl).mp h1sub
        have hall_y := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => by
          split_ifs
          · exact mul_nonneg (μ.nonneg θ) ((K θ).nonneg y')
          · exact le_rfl).mp (hall θ (Finset.mem_univ θ)) y (Finset.mem_univ y)
        simpa [heq] using hall_y
      rw [hpe_eq1, binaryEntropy_one, one_mul, zero_add, condEntropy_eq_sum_posterior_entropy]
      have hpost_le : ∀ (y : Y) (hy : 0 < K.marginal μ y),
          entropy (K.posterior μ y hy) ≤ Real.log M := by
        intro y hy
        let s : Finset Θ := Finset.univ.erase (est y)
        have hscard : s.card = Fintype.card Θ - 1 := by
          simp [s]
        have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
        let qy : ProbDist Θ ℝ := ProbDist.uniformOn s hsne
        have hscast : (s.card : ℝ) = M := by
          rw [hscard, Nat.cast_sub (by omega : 1 ≤ Fintype.card Θ), Nat.cast_one]
        have hac : AbsCont (K.posterior μ y hy) qy := by
          intro θ hne
          have hθne : θ ≠ est y := by
            intro heq
            apply hne
            simp [Channel.posterior_apply, hzero θ y heq.symm]
          have hmem : θ ∈ s := Finset.mem_erase.mpr ⟨hθne, Finset.mem_univ θ⟩
          simp [qy, hmem, hscast, ne_of_gt hM_pos]
        have hkl := klDiv_nonneg hac
        have hkl_eq : klDiv (K.posterior μ y hy) qy =
            Real.log M - entropy (K.posterior μ y hy) := by
          unfold klDiv entropy
          have hterm : ∀ θ : Θ,
              K.posterior μ y hy θ * Real.log (K.posterior μ y hy θ / qy θ) =
                K.posterior μ y hy θ * Real.log M - Real.negMulLog (K.posterior μ y hy θ) := by
            intro θ
            by_cases hp : K.posterior μ y hy θ = 0
            · rw [hp]; simp
            · have hθne : θ ≠ est y := by
                intro heq
                exact hp (by simp [Channel.posterior_apply, hzero θ y heq.symm])
              have hmem : θ ∈ s := Finset.mem_erase.mpr ⟨hθne, Finset.mem_univ θ⟩
              have hqθ : qy θ = M⁻¹ := by simp [qy, hmem, hscast]
              rw [hqθ, div_inv_eq_mul, Real.log_mul hp (ne_of_gt hM_pos), Real.negMulLog]
              ring
          simp_rw [hterm]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (K.posterior μ y hy).sum_eq_one, one_mul]
        linarith
      calc ∑ y : Y, (if hy : 0 < K.marginal μ y then
              K.marginal μ y * entropy (K.posterior μ y hy) else 0)
          ≤ ∑ y : Y, K.marginal μ y * Real.log M := by
            refine Finset.sum_le_sum fun y _ => ?_
            split_ifs with hy
            · exact mul_le_mul_of_nonneg_left (hpost_le y hy) (le_of_lt hy)
            · exact mul_nonneg ((K.marginal μ).nonneg y) (Real.log_nonneg hM_ge1)
        _ = Real.log M := by
            rw [← Finset.sum_mul, (K.marginal μ).sum_eq_one, one_mul]
    · -- Interior case `0 < pe < 1`: direct Gibbs inequality against the auxiliary channel
      -- `q_y(θ) = (1 - pe)` if `θ = est y`, else `pe / (|Θ| - 1)`.
      have hpe_pos : 0 < pe := lt_of_le_of_ne hpe0 (Ne.symm hpe_eq0)
      have hpe_lt1 : pe < 1 := lt_of_le_of_ne hpe1 hpe_eq1
      have h1pe_pos : 0 < 1 - pe := sub_pos.mpr hpe_lt1
      let q : Y → ProbDist Θ ℝ := fun y =>
        { prob := fun θ => if θ = est y then 1 - pe else pe / M
          nonneg := fun θ => by
            split_ifs
            · exact le_of_lt h1pe_pos
            · exact div_nonneg (le_of_lt hpe_pos) (le_of_lt hM_pos)
          sum_eq_one := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (est y))]
            simp only [↓reduceIte]
            have hrest : ∑ θ ∈ Finset.univ.erase (est y),
                (if θ = est y then 1 - pe else pe / M) = pe := by
              have hcongr : ∑ θ ∈ Finset.univ.erase (est y),
                  (if θ = est y then 1 - pe else pe / M) =
                  ∑ _θ ∈ Finset.univ.erase (est y), (pe / M) :=
                Finset.sum_congr rfl fun θ hθ => by simp [(Finset.mem_erase.mp hθ).1]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem
                (Finset.mem_univ _), Finset.card_univ,
                Nat.cast_sub (by omega : 1 ≤ Fintype.card Θ), Nat.cast_one]
              exact mul_div_cancel₀ pe (ne_of_gt hM_pos)
            linarith }
      have hq_pos : ∀ y θ, 0 < q y θ := fun y θ => by
        dsimp only [q]
        split_ifs
        · exact h1pe_pos
        · exact div_pos hpe_pos hM_pos
      have hpost_le : ∀ (y : Y) (hy : 0 < K.marginal μ y),
          K.marginal μ y * entropy (K.posterior μ y hy) ≤
            -∑ θ : Θ, (μ θ * K θ y) * Real.log (q y θ) := by
        intro y hy
        have hkl : 0 ≤ klDiv (K.posterior μ y hy) (q y) :=
          klDiv_nonneg fun θ _ => ne_of_gt (hq_pos y θ)
        have hkl_eq : klDiv (K.posterior μ y hy) (q y) =
            -entropy (K.posterior μ y hy) -
              ∑ θ : Θ, K.posterior μ y hy θ * Real.log (q y θ) := by
          unfold klDiv entropy
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun θ _ => ?_
          by_cases hp : K.posterior μ y hy θ = 0
          · rw [hp]; simp
          · rw [Real.log_div hp (ne_of_gt (hq_pos y θ)), Real.negMulLog]
            ring
        have hent_le : entropy (K.posterior μ y hy) ≤
            -∑ θ : Θ, K.posterior μ y hy θ * Real.log (q y θ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hent_le (le_of_lt hy)
        have hR : K.marginal μ y * (-∑ θ : Θ, K.posterior μ y hy θ * Real.log (q y θ)) =
            -∑ θ : Θ, (μ θ * K θ y) * Real.log (q y θ) := by
          rw [mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [← mul_assoc, K.bayes_rule μ y hy θ]
        linarith
      have hcond_le : condEntropy μ K ≤
          -∑ y : Y, ∑ θ : Θ, (μ θ * K θ y) * Real.log (q y θ) := by
        rw [condEntropy_eq_sum_posterior_entropy, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs with hy
        · exact hpost_le y hy
        · have hmy0 : K.marginal μ y = 0 :=
            le_antisymm (not_lt.mp hy) ((K.marginal μ).nonneg y)
          have hall : ∀ θ : Θ, μ θ * K θ y = 0 := fun θ => by
            by_contra hne
            exact joint_absCont_marginal μ K θ y hne hmy0
          simp [hall]
      have hsum_q : ∑ y : Y, ∑ θ : Θ, (μ θ * K θ y) * Real.log (q y θ) =
          (1 - pe) * Real.log (1 - pe) + pe * Real.log (pe / M) := by
        rw [Finset.sum_comm]
        have hsplit : ∀ θ : Θ, ∑ y : Y, (μ θ * K θ y) * Real.log (q y θ) =
            (∑ y : Y, if est y = θ then μ θ * K θ y else 0) * Real.log (1 - pe) +
              (∑ y : Y, if est y ≠ θ then μ θ * K θ y else 0) * Real.log (pe / M) := by
          intro θ
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [q]
          by_cases h : est y = θ
          · simp [h]
          · have h' : θ ≠ est y := Ne.symm h
            simp [h, h']
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        rw [← one_sub_errorProb μ K est]
        rfl
      rw [hsum_q, Real.log_div (ne_of_gt hpe_pos) (ne_of_gt hM_pos)] at hcond_le
      unfold binaryEntropy
      linarith

/-- **Fano's Inequality (randomized estimators)**:
for any finite `Θ` with `|Θ| ≥ 2` and randomized decoding channel `est : Channel Y Θ ℝ`,
`H(Θ | Y) ≤ h₂(pe) + pe * log (|Θ| - 1)` where `pe := randErrorProb μ K est`. -/
theorem fano_ineq_rand (hcard : 2 ≤ Fintype.card Θ)
    (μ : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (est : Channel Y Θ ℝ) :
    condEntropy μ K ≤
      binaryEntropy (randErrorProb μ K est) +
        randErrorProb μ K est * Real.log ((Fintype.card Θ : ℝ) - 1) := by
  classical
  calc condEntropy μ K
      ≤ condEntropy μ (est.comp K) := condEntropy_le_condEntropy_comp μ K est
    _ ≤ binaryEntropy (errorProb μ (est.comp K) _root_.id) +
          errorProb μ (est.comp K) _root_.id * Real.log ((Fintype.card Θ : ℝ) - 1) :=
        fano_ineq hcard μ (est.comp K) _root_.id
    _ = binaryEntropy (randErrorProb μ K est) +
          randErrorProb μ K est * Real.log ((Fintype.card Θ : ℝ) - 1) := by
        rw [randErrorProb_eq_errorProb_comp_id]

/-- **Fano Error Lower Bound (randomized estimators)**:
`(H(μ) - I(Θ; Y) - log 2) / log (|Θ| - 1) ≤ randErrorProb μ K est`. -/
theorem fano_error_lower_rand (hcard : 2 ≤ Fintype.card Θ)
    (μ : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (est : Channel Y Θ ℝ) :
    (entropy μ - mutualInfo μ K - Real.log 2) / Real.log ((Fintype.card Θ : ℝ) - 1) ≤
      randErrorProb μ K est := by
  by_cases hcard2 : Fintype.card Θ = 2
  · rw [hcard2]
    norm_num [randErrorProb_nonneg]
  · have hcard3 : 3 ≤ Fintype.card Θ := by omega
    have hM_gt1 : (1 : ℝ) < (Fintype.card Θ : ℝ) - 1 := by
      have hc : (3 : ℝ) ≤ (Fintype.card Θ : ℝ) := Nat.cast_le.mpr hcard3
      linarith
    have hlog_pos : 0 < Real.log ((Fintype.card Θ : ℝ) - 1) := Real.log_pos hM_gt1
    have hfano := fano_ineq_rand hcard μ K est
    have hbin := binaryEntropy_le_log_two (randErrorProb_nonneg μ K est)
      (randErrorProb_le_one μ K est)
    have hmi : condEntropy μ K = entropy μ - mutualInfo μ K := by
      unfold mutualInfo; ring
    rw [div_le_iff₀ hlog_pos]
    linarith

/-- **Fano Error Lower Bound (deterministic estimators)**:
`(H(μ) - I(Θ; Y) - log 2) / log (|Θ| - 1) ≤ errorProb μ K est`. -/
theorem fano_error_lower [DecidableEq Θ] (hcard : 2 ≤ Fintype.card Θ)
    (μ : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (est : Y → Θ) :
    (entropy μ - mutualInfo μ K - Real.log 2) / Real.log ((Fintype.card Θ : ℝ) - 1) ≤
      errorProb μ K est := by
  rw [← randErrorProb_ofDet]
  exact fano_error_lower_rand hcard μ K (Channel.ofDet est)

/-- **Uniform-Prior Fano Error Lower Bound (randomized estimators)**:
`1 - (I(Θ; Y) + log 2) / log |Θ| ≤ randErrorProb uniform K est`. -/
theorem fano_uniform_error_lower_rand [Nonempty Θ] (hcard : 2 ≤ Fintype.card Θ)
    (K : Channel Θ Y ℝ) (est : Channel Y Θ ℝ) :
    1 - (mutualInfo ProbDist.uniform K + Real.log 2) / Real.log (Fintype.card Θ : ℝ) ≤
      randErrorProb ProbDist.uniform K est := by
  have hc_gt1 : (1 : ℝ) < (Fintype.card Θ : ℝ) := by
    have hc : (2 : ℝ) ≤ (Fintype.card Θ : ℝ) := Nat.cast_le.mpr hcard
    linarith
  have hlog_pos : 0 < Real.log (Fintype.card Θ : ℝ) := Real.log_pos hc_gt1
  have hM_pos : (0 : ℝ) < (Fintype.card Θ : ℝ) - 1 := by linarith
  have hlog_le : Real.log ((Fintype.card Θ : ℝ) - 1) ≤ Real.log (Fintype.card Θ : ℝ) :=
    Real.log_le_log hM_pos (by linarith)
  have hfano := fano_ineq_rand hcard ProbDist.uniform K est
  have hbin := binaryEntropy_le_log_two (randErrorProb_nonneg ProbDist.uniform K est)
    (randErrorProb_le_one ProbDist.uniform K est)
  have hpe_mul : randErrorProb ProbDist.uniform K est * Real.log ((Fintype.card Θ : ℝ) - 1) ≤
      randErrorProb ProbDist.uniform K est * Real.log (Fintype.card Θ : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le (randErrorProb_nonneg ProbDist.uniform K est)
  have hent : entropy (ProbDist.uniform (α := Θ) (R := ℝ)) = Real.log (Fintype.card Θ : ℝ) :=
    entropy_uniform
  have hmi : condEntropy ProbDist.uniform K =
      Real.log (Fintype.card Θ : ℝ) - mutualInfo ProbDist.uniform K := by
    unfold mutualInfo
    rw [hent]
    ring
  have hnum : Real.log (Fintype.card Θ : ℝ) - (mutualInfo ProbDist.uniform K + Real.log 2) ≤
      randErrorProb ProbDist.uniform K est * Real.log (Fintype.card Θ : ℝ) := by
    linarith
  have hdiv := (div_le_iff₀ hlog_pos).mpr hnum
  have hEq : (Real.log (Fintype.card Θ : ℝ) - (mutualInfo ProbDist.uniform K + Real.log 2)) /
      Real.log (Fintype.card Θ : ℝ) =
      1 - (mutualInfo ProbDist.uniform K + Real.log 2) / Real.log (Fintype.card Θ : ℝ) := by
    rw [sub_div, div_self (ne_of_gt hlog_pos)]
  linarith

/-- **Uniform-Prior Fano Error Lower Bound (deterministic estimators)**:
`1 - (I(Θ; Y) + log 2) / log |Θ| ≤ errorProb uniform K est`. -/
theorem fano_uniform_error_lower [Nonempty Θ] [DecidableEq Θ] (hcard : 2 ≤ Fintype.card Θ)
    (K : Channel Θ Y ℝ) (est : Y → Θ) :
    1 - (mutualInfo ProbDist.uniform K + Real.log 2) / Real.log (Fintype.card Θ : ℝ) ≤
      errorProb ProbDist.uniform K est := by
  rw [← randErrorProb_ofDet]
  exact fano_uniform_error_lower_rand hcard K (Channel.ofDet est)

/-- **Finite-`T` Fano Lower Bound**: combining `fano_uniform_error_lower` with i.i.d.
subadditivity `I(Θ; Y^T) ≤ T * I(Θ; Y)`. -/
theorem fano_iid_uniform_error_lower [Nonempty Θ] [DecidableEq Θ] (hcard : 2 ≤ Fintype.card Θ)
    (K : Channel Θ Y ℝ) (T : ℕ) (est : (Fin T → Y) → Θ) :
    1 - ((T : ℝ) * mutualInfo ProbDist.uniform K + Real.log 2) /
        Real.log (Fintype.card Θ : ℝ) ≤
      errorProb ProbDist.uniform (K.iid T) est := by
  have hc_gt1 : (1 : ℝ) < (Fintype.card Θ : ℝ) := by
    have hc : (2 : ℝ) ≤ (Fintype.card Θ : ℝ) := Nat.cast_le.mpr hcard
    linarith
  have hlog_pos : 0 < Real.log (Fintype.card Θ : ℝ) := Real.log_pos hc_gt1
  have hsub := mutualInfo_iid_le_mul ProbDist.uniform K T
  have hfano := fano_uniform_error_lower hcard (K.iid T) est
  have hdiv : (mutualInfo ProbDist.uniform (K.iid T) + Real.log 2) /
        Real.log (Fintype.card Θ : ℝ) ≤
      ((T : ℝ) * mutualInfo ProbDist.uniform K + Real.log 2) /
        Real.log (Fintype.card Θ : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog_pos)
  linarith

/-- **Finite-`T` Fano Sample-Complexity Lower Bound**: achieving uniform error `≤ 1 / 2`
requires `(log |Θ| / 2 - log 2) / I(Θ; Y) ≤ T`. -/
theorem fano_iid_sample_complexity [Nonempty Θ] [DecidableEq Θ] (hcard : 2 ≤ Fintype.card Θ)
    (K : Channel Θ Y ℝ) {T : ℕ} (est : (Fin T → Y) → Θ)
    (herr : errorProb ProbDist.uniform (K.iid T) est ≤ 1 / 2)
    (hmi : 0 < mutualInfo ProbDist.uniform K) :
    (Real.log (Fintype.card Θ : ℝ) / 2 - Real.log 2) / mutualInfo ProbDist.uniform K ≤
      (T : ℝ) := by
  have hc_gt1 : (1 : ℝ) < (Fintype.card Θ : ℝ) := by
    have hc : (2 : ℝ) ≤ (Fintype.card Θ : ℝ) := Nat.cast_le.mpr hcard
    linarith
  have hlog_pos : 0 < Real.log (Fintype.card Θ : ℝ) := Real.log_pos hc_gt1
  have hfano := fano_iid_uniform_error_lower hcard K T est
  have hdiv : (1 / 2 : ℝ) ≤ ((T : ℝ) * mutualInfo ProbDist.uniform K + Real.log 2) /
      Real.log (Fintype.card Θ : ℝ) := by linarith
  have hmul : Real.log (Fintype.card Θ : ℝ) / 2 ≤
      (T : ℝ) * mutualInfo ProbDist.uniform K + Real.log 2 := by
    have h := (le_div_iff₀ hlog_pos).mp hdiv
    linarith
  exact (div_le_iff₀ hmi).mpr (by linarith)

end Fano

end Rati.Learning
