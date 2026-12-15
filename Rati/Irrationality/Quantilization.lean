/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Bellman

/-!
# Exact `ℝ`-Free Quantilization, Upper-CVaR Duality, and Contractive Quantilized Bellman Backups

Formalizes Jessica Taylor's **Quantilization** over any linearly ordered field `R`
(`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`, including exact executable `ℚ`) using a
sorting-free, tie-symmetric threshold characterization:

## Main definitions & results

* `quantileThreshold`, `quantilizePolicy base q hq0 hq1 f`: exact top-`q` quantile distribution
  with respect to base distribution `base ∈ Δ(A)`.
* `quantilizeValue`: upper-tail expectation `𝔼_{σ_{base, q}(f)}[f]` (= upper-tail `CVaR_q^{base}`).
* **Taylor's Density-Ratio Safety Bound (`quantilizePolicy_le_div_q`)**:
  `∀ a, quantilizePolicy base q hq0 hq1 f a ≤ base a / q`.
* **Variational Upper-CVaR Duality (`expect_le_quantilizeValue`)**:
  for EVERY `p ∈ Δ(A)` with `∀ a, p a ≤ base a / q`, `p.expect f ≤ quantilizeValue base q f`.
* **Automatic Structural Properties** (all 2–5 lines from duality!):
  - `quantilizeValue_mono`, `quantilizeValue_nonExpansive`
  - `withQuantilizer` (sophisticated) & `withNaiveQuantilizer` (execution-only)
  - `withQuantilizer_isMonotone`, `withQuantilizer_isLipschitz` (proving sophisticated Bellman
    quantilization is strictly contractive whenever `L < 1`, unlike Chan et al.'s `Boltz_β`!)
  - **Positive Affine Invariance (`quantilizePolicy_affine_inv`)**:
    `quantilizePolicy (fun a => c * f a + b) = quantilizePolicy f` for all `c > 0`.
  - **Strict Top-`k` Characterization (`quantilizePolicy_topSet`)**: when a set `T` of base mass
    `q` strictly dominates `Tᶜ`, `quantilizePolicy` restricts `base` to `T` scaled by `q⁻¹`.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

section Quantilization

variable {S A R : Type*} [Fintype S] [Fintype A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Upper-tail base mass `base({a | t ≤ f a})`. -/
def upperMass (base : ProbDist A R) (f : A → R) (t : R) : R :=
  ∑ a : A, if t ≤ f a then base a else 0

/-- Strict upper-tail base mass `base({a | t < f a})`. -/
def strictMass (base : ProbDist A R) (f : A → R) (t : R) : R :=
  ∑ a : A, if t < f a then base a else 0

/-- Level-set base mass `base({a | f a = t})`. -/
def eqMass (base : ProbDist A R) (f : A → R) (t : R) : R :=
  ∑ a : A, if f a = t then base a else 0

omit [IsStrictOrderedRing R] in
lemma upperMass_eq_strictMass_add_eqMass (base : ProbDist A R) (f : A → R) (t : R) :
    upperMass base f t = strictMass base f t + eqMass base f t := by
  unfold upperMass strictMass eqMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases lt_trichotomy t (f a) with hlt | heq | hgt
  · have hle : t ≤ f a := le_of_lt hlt
    have hne : f a ≠ t := ne_of_gt hlt
    simp [hlt, hle, hne]
  · subst heq
    simp
  · have hnle : ¬ t ≤ f a := not_le.mpr hgt
    have hnlt : ¬ t < f a := not_lt.mpr (le_of_lt hgt)
    have hne : f a ≠ t := ne_of_lt hgt
    simp [hnle, hnlt, hne]

omit [IsStrictOrderedRing R] in
lemma upperMass_finMin [Nonempty A] (base : ProbDist A R) (f : A → R) :
    upperMass base f (finMin f) = 1 := by
  unfold upperMass
  have h : ∀ a : A, (if finMin f ≤ f a then base a else 0) = base a := fun a => by
    simp [finMin_le f a]
  simp_rw [h]
  exact base.sum_eq_one

/-- Candidate threshold witnesses `{a | q ≤ upperMass base f (f a)}`. -/
def quantileElig (base : ProbDist A R) (q : R) (f : A → R) : Finset A :=
  Finset.univ.filter fun a => q ≤ upperMass base f (f a)

omit [IsStrictOrderedRing R] in
lemma quantileElig_nonempty [Nonempty A] (base : ProbDist A R) {q : R} (hq1 : q ≤ 1) (f : A → R) :
    (quantileElig base q f).Nonempty := by
  rcases finMin_exists f with ⟨a, ha⟩
  refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
  rw [← ha, upperMass_finMin]
  exact hq1

/-- Exact upper-`q` quantile threshold `v* = max { f a | q ≤ base({b | f a ≤ f b}) }`. -/
def quantileThreshold [Nonempty A] (base : ProbDist A R) (q : R) (hq1 : q ≤ 1) (f : A → R) : R :=
  (quantileElig base q f).sup' (quantileElig_nonempty base hq1 f) f

omit [IsStrictOrderedRing R] in
lemma le_upperMass_quantileThreshold [Nonempty A] (base : ProbDist A R) {q : R}
    (hq1 : q ≤ 1) (f : A → R) :
    q ≤ upperMass base f (quantileThreshold base q hq1 f) := by
  rcases Finset.exists_mem_eq_sup' (quantileElig_nonempty base hq1 f) f with ⟨a, ha, heq⟩
  have h := (Finset.mem_filter.mp ha).2
  change q ≤ upperMass base f ((quantileElig base q f).sup' (quantileElig_nonempty base hq1 f) f)
  rw [heq]
  exact h

omit [IsStrictOrderedRing R] in
lemma strictMass_quantileThreshold_lt [Nonempty A] (base : ProbDist A R) {q : R}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → R) :
    strictMass base f (quantileThreshold base q hq1 f) < q := by
  set v := quantileThreshold base q hq1 f
  set S_gt := Finset.univ.filter fun a : A => v < f a
  by_cases hne : S_gt.Nonempty
  · rcases Finset.exists_mem_eq_inf' hne f with ⟨a₁, ha₁, hinf⟩
    have hv_lt : v < f a₁ := (Finset.mem_filter.mp ha₁).2
    have hiff : ∀ a : A, v < f a ↔ f a₁ ≤ f a := by
      intro a
      constructor
      · intro hgt
        have hmem : a ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩
        rw [← hinf]
        exact Finset.inf'_le f hmem
      · intro hle
        exact lt_of_lt_of_le hv_lt hle
    have hmass : strictMass base f v = upperMass base f (f a₁) := by
      unfold strictMass upperMass
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hiff a]
    rw [hmass]
    by_contra hnotlt
    have hqle : q ≤ upperMass base f (f a₁) := not_lt.mp hnotlt
    have helig : a₁ ∈ quantileElig base q f := Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, hqle⟩
    have hle_v : f a₁ ≤ v := Finset.le_sup' f helig
    exact not_lt.mpr hle_v hv_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : strictMass base f v = 0 := by
      unfold strictMass
      refine Finset.sum_eq_zero fun a _ => ?_
      have hnot : ¬ v < f a := by
        intro hgt
        have : a ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt⟩
        rw [hne] at this
        exact Finset.notMem_empty a this
      simp [hnot]
    rw [hzero]
    exact hq0

lemma eqMass_quantileThreshold_pos [Nonempty A] (base : ProbDist A R) {q : R}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → R) :
    0 < eqMass base f (quantileThreshold base q hq1 f) := by
  have h1 := le_upperMass_quantileThreshold base hq1 f
  have h2 := strictMass_quantileThreshold_lt base hq0 hq1 f
  rw [upperMass_eq_strictMass_add_eqMass] at h1
  linarith

/-- Exact `ℝ`-free **Quantilizer** distribution `σ_{base, q}(f)`:
places mass `base a / q` on `{a | v* < f a}`, splits the remaining mass `(q - strictMass) / q`
proportionally to `base` on the boundary level set `{a | f a = v*}`, and `0` below `v*`. -/
def quantilizePolicy [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → R) : ProbDist A R :=
  let v := quantileThreshold base q hq1 f
  let m_gt := strictMass base f v
  let m_eq := eqMass base f v
  { prob := fun a =>
      if v < f a then base a / q
      else if f a = v then ((q - m_gt) / (q * m_eq)) * base a
      else 0
    nonneg := fun a => by
      have hm_lt : m_gt < q := strictMass_quantileThreshold_lt base hq0 hq1 f
      have hm_eq_pos : 0 < m_eq := eqMass_quantileThreshold_pos base hq0 hq1 f
      split_ifs
      · exact div_nonneg (base.nonneg a) (le_of_lt hq0)
      · exact mul_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt hm_lt))
          (le_of_lt (mul_pos hq0 hm_eq_pos))) (base.nonneg a)
      · exact le_rfl
    sum_eq_one := by
      have hm_eq_pos : 0 < m_eq := eqMass_quantileThreshold_pos base hq0 hq1 f
      have hsplit :
          (∑ a : A,
            if v < f a then base a / q
            else if f a = v then ((q - m_gt) / (q * m_eq)) * base a
            else 0) =
          (∑ a : A, if v < f a then base a else 0) / q +
            ((q - m_gt) / (q * m_eq)) * (∑ a : A, if f a = v then base a else 0) := by
        rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases lt_trichotomy v (f a) with hlt | heq | hgt
        · have hne : f a ≠ v := ne_of_gt hlt
          simp [hlt, hne]
        · rw [← heq]
          simp
        · have hnlt : ¬ v < f a := not_lt.mpr (le_of_lt hgt)
          have hne : f a ≠ v := ne_of_lt hgt
          simp [hnlt, hne]
      rw [hsplit]
      change m_gt / q + (q - m_gt) / (q * m_eq) * m_eq = 1
      have hq_ne : q ≠ 0 := ne_of_gt hq0
      have hm_ne : m_eq ≠ 0 := ne_of_gt hm_eq_pos
      field_simp [hq_ne, hm_ne]
      ring }

/-- **Taylor's Density-Ratio Safety Bound**: every action probability under quantilization is
bounded above by `base a / q`. -/
theorem quantilizePolicy_le_div_q [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → R) (a : A) :
    quantilizePolicy base q hq0 hq1 f a ≤ base a / q := by
  dsimp only [quantilizePolicy]
  set v := quantileThreshold base q hq1 f
  have h1 := le_upperMass_quantileThreshold base hq1 f
  have hm_eq_pos : 0 < eqMass base f v := eqMass_quantileThreshold_pos base hq0 hq1 f
  rw [upperMass_eq_strictMass_add_eqMass] at h1
  split_ifs
  · exact le_rfl
  · have hcoef : (q - strictMass base f v) / (q * eqMass base f v) ≤ 1 / q := by
      rw [div_le_div_iff₀ (mul_pos hq0 hm_eq_pos) hq0]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (base.nonneg a)
    have hEq : 1 / q * base a = base a / q := by ring
    linarith
  · exact div_nonneg (base.nonneg a) (le_of_lt hq0)

/-- Upper-tail quantilization backup value `𝔼_{σ_{base, q}(f)}[f]`
(= upper-tail `CVaR_q^{base}`). -/
def quantilizeValue [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → R) : R :=
  (quantilizePolicy base q hq0 hq1 f).expect f

/-- **Variational Upper-CVaR Duality Theorem**:
Among all distributions `p ∈ Δ(A)` satisfying Taylor's density-ratio bound `∀ a, p a ≤ base a / q`,
the quantilizer `quantilizePolicy base q hq0 hq1 f` maximizes expected value `p.expect f`. -/
theorem expect_le_quantilizeValue [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → R) {p : ProbDist A R}
    (hbound : ∀ a, p a ≤ base a / q) :
    p.expect f ≤ quantilizeValue base q hq0 hq1 f := by
  set σ := quantilizePolicy base q hq0 hq1 f
  set v := quantileThreshold base q hq1 f
  have hpoint : ∀ a : A, 0 ≤ (σ a - p a) * (f a - v) := by
    intro a
    rcases lt_trichotomy v (f a) with hlt | heq | hgt
    · have hσ : σ a = base a / q := by
        dsimp only [σ, quantilizePolicy]
        exact ite_eq_left hlt
      exact mul_nonneg (sub_nonneg.mpr (hσ ▸ hbound a)) (sub_nonneg.mpr (le_of_lt hlt))
    · rw [← heq, sub_self, mul_zero]
    · have hσ : σ a = 0 := by
        dsimp only [σ, quantilizePolicy]
        rw [ite_eq_right (not_lt.mpr (le_of_lt hgt)), ite_eq_right (ne_of_lt hgt)]
      rw [hσ, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (p.nonneg a))
        (sub_nonpos.mpr (le_of_lt hgt))
  have hsum : 0 ≤ ∑ a : A, (σ a - p a) * (f a - v) := Finset.sum_nonneg fun a _ => hpoint a
  have hexpand :
      ∑ a : A, (σ a - p a) * (f a - v) =
        σ.expect f - p.expect f - v * (∑ a : A, σ a - ∑ a : A, p a) := by
    unfold ProbDist.expect
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hexpand, σ.sum_eq_one, p.sum_eq_one, sub_self, mul_zero, sub_zero] at hsum
  exact sub_nonneg.mp hsum

/-- Quantilization backup value (`CVaR_q^{base}`) is monotone in `f`. -/
theorem quantilizeValue_mono [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    BellmanSpec.AggMono (quantilizeValue base q hq0 hq1) := by
  intro f₁ f₂ hf
  calc quantilizeValue base q hq0 hq1 f₁
      ≤ (quantilizePolicy base q hq0 hq1 f₁).expect f₂ :=
        (quantilizePolicy base q hq0 hq1 f₁).expect_mono hf
    _ ≤ quantilizeValue base q hq0 hq1 f₂ :=
        expect_le_quantilizeValue base q hq0 hq1 f₂ (quantilizePolicy_le_div_q base q hq0 hq1 f₁)

/-- Quantilization backup value (`CVaR_q^{base}`) is 1-Lipschitz (non-expansive) in `f`. -/
theorem quantilizeValue_nonExpansive [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    BellmanSpec.AggNonExpansive (quantilizeValue base q hq0 hq1) := by
  intro f₁ f₂
  set σ₁ := quantilizePolicy base q hq0 hq1 f₁
  set σ₂ := quantilizePolicy base q hq0 hq1 f₂
  have h12 : quantilizeValue base q hq0 hq1 f₁ - quantilizeValue base q hq0 hq1 f₂ ≤
      finMax (fun a => |f₁ a - f₂ a|) := by
    have hdu : σ₁.expect f₂ ≤ quantilizeValue base q hq0 hq1 f₂ :=
      expect_le_quantilizeValue base q hq0 hq1 f₂ (quantilizePolicy_le_div_q base q hq0 hq1 f₁)
    have hlip : σ₁.expect f₁ - σ₁.expect f₂ ≤ finMax (fun a => |f₁ a - f₂ a|) :=
      le_trans (le_abs_self _) (σ₁.abs_expect_sub_le f₁ f₂)
    change σ₁.expect f₁ - quantilizeValue base q hq0 hq1 f₂ ≤ finMax (fun a => |f₁ a - f₂ a|)
    linarith
  have h21 : quantilizeValue base q hq0 hq1 f₂ - quantilizeValue base q hq0 hq1 f₁ ≤
      finMax (fun a => |f₁ a - f₂ a|) := by
    have hdu : σ₂.expect f₁ ≤ quantilizeValue base q hq0 hq1 f₁ :=
      expect_le_quantilizeValue base q hq0 hq1 f₁ (quantilizePolicy_le_div_q base q hq0 hq1 f₂)
    have hlip : σ₂.expect f₂ - σ₂.expect f₁ ≤ finMax (fun a => |f₂ a - f₁ a|) :=
      le_trans (le_abs_self _) (σ₂.abs_expect_sub_le f₂ f₁)
    have hsym : finMax (fun a => |f₂ a - f₁ a|) = finMax (fun a => |f₁ a - f₂ a|) := by
      congr 1; funext a; exact abs_sub_comm (f₂ a) (f₁ a)
    change σ₂.expect f₂ - quantilizeValue base q hq0 hq1 f₁ ≤ finMax (fun a => |f₁ a - f₂ a|)
    linarith
  rw [abs_le]
  exact ⟨by linarith, h12⟩

/-- **Sophisticated Quantilization** modifier: both Bellman backup (`CVaR_q^{base}`) and policy
extraction use `quantilizePolicy base q`. -/
def withQuantilizer [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : BellmanMod S A R :=
  BellmanSpec.withChoiceRule (quantilizePolicy base q hq0 hq1)

/-- **Naive Quantilization** modifier: plans with underlying `backupAgg` (e.g. `max`), executes
via `quantilizePolicy base q`. -/
def withNaiveQuantilizer [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : BellmanMod S A R :=
  BellmanSpec.withExecutionPolicy (quantilizePolicy base q hq0 hq1)

lemma withQuantilizer_isMonotone [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {spec : BellmanSpec S A R} (hm : spec.IsMonotone) :
    (withQuantilizer base q hq0 hq1 spec).IsMonotone :=
  BellmanSpec.withChoiceRule_isMonotone (quantilizeValue_mono base q hq0 hq1) hm

lemma withQuantilizer_isLipschitz [Nonempty S] [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {L : R} {spec : BellmanSpec S A R} (hl : spec.IsLipschitz L) :
    (withQuantilizer base q hq0 hq1 spec).IsLipschitz L :=
  BellmanSpec.withChoiceRule_isLipschitz (quantilizeValue_nonExpansive base q hq0 hq1) hl

/-! ### Positive Affine Invariance & Exact Top-Set Behavior -/

/-- **Positive Affine Invariance**: unlike Boltzmann, quantilization depends ONLY on the ordinal
ranking of action values (`c * f + b` produces the identical policy for all `c > 0`, `b : R`). -/
theorem quantilizePolicy_affine_inv [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → R) {c : R} (hc : 0 < c) (b : R) :
    quantilizePolicy base q hq0 hq1 (fun a => c * f a + b) =
      quantilizePolicy base q hq0 hq1 f := by
  let g : A → R := fun a => c * f a + b
  have hle_iff : ∀ x y : R, c * x + b ≤ c * y + b ↔ x ≤ y := fun x y => by
    constructor <;> intro h
    · exact le_of_mul_le_mul_left (by linarith : c * x ≤ c * y) hc
    · have := mul_le_mul_of_nonneg_left h (le_of_lt hc); linarith
  have hlt_iff : ∀ x y : R, c * x + b < c * y + b ↔ x < y := fun x y => by
    constructor <;> intro h
    · exact lt_of_mul_lt_mul_left (by linarith : c * x < c * y) (le_of_lt hc)
    · have := mul_lt_mul_of_pos_left h hc; linarith
  have heq_iff : ∀ x y : R, c * x + b = c * y + b ↔ x = y := fun x y => by
    constructor <;> intro h
    · exact mul_left_cancel₀ (ne_of_gt hc) (by linarith : c * x = c * y)
    · rw [h]
  have hupper : ∀ t : R, upperMass base g (c * t + b) = upperMass base f t := fun t => by
    unfold upperMass
    refine Finset.sum_congr rfl fun a _ => by simp [g, hle_iff]
  have hstrict : ∀ t : R, strictMass base g (c * t + b) = strictMass base f t := fun t => by
    unfold strictMass
    refine Finset.sum_congr rfl fun a _ => by simp [g, hlt_iff]
  have hmeq : ∀ t : R, eqMass base g (c * t + b) = eqMass base f t := fun t => by
    unfold eqMass
    refine Finset.sum_congr rfl fun a _ => by simp [g, heq_iff]
  have helig : quantileElig base q g = quantileElig base q f := by
    ext a
    simp only [quantileElig, Finset.mem_filter, Finset.mem_univ, true_and]
    change q ≤ upperMass base g (c * f a + b) ↔ q ≤ upperMass base f (f a)
    rw [hupper]
  have hthresh : quantileThreshold base q hq1 g = c * quantileThreshold base q hq1 f + b := by
    unfold quantileThreshold
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a ha => ?_
      rw [helig] at ha
      exact (hle_iff _ _).mpr (Finset.le_sup' f ha)
    · rcases Finset.exists_mem_eq_sup' (quantileElig_nonempty base hq1 f) f with ⟨a, ha, heq⟩
      rw [heq]
      have ha' : a ∈ quantileElig base q g := helig ▸ ha
      exact Finset.le_sup' g ha'
  ext a
  dsimp only [quantilizePolicy]
  rw [hthresh, hstrict, hmeq]
  simp only [hlt_iff, heq_iff]

/-- **Strict Top-Set Characterization**: If a set `T` of actions has base mass `q`,
every `a ∈ T` has positive base weight, and `T` strictly dominates `Tᶜ`, then
`quantilizePolicy base q f` equals `base a / q` on `T` and `0` outside `T`. -/
theorem quantilizePolicy_topSet [DecidableEq A] [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : A → R) (T : Finset A)
    (hT_mass : ∑ a ∈ T, base a = q)
    (hT_pos : ∀ a ∈ T, 0 < base a)
    (hsep : ∀ a ∈ T, ∀ b ∉ T, f b < f a) :
    ∀ a : A, quantilizePolicy base q hq0 hq1 f a = if a ∈ T then base a / q else 0 := by
  have hT_ne : T.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hT_mass
    linarith
  -- Let `v_min = min_{a ∈ T} f a`. We prove `quantileThreshold = v_min`.
  set v_min := T.inf' hT_ne f
  have hmem_T_ge : ∀ a ∈ T, v_min ≤ f a := fun a ha => Finset.inf'_le f ha
  have hnot_T_lt : ∀ b ∉ T, f b < v_min := by
    intro b hb
    rcases Finset.exists_mem_eq_inf' hT_ne f with ⟨a₀, ha₀, heq⟩
    change f b < T.inf' hT_ne f
    rw [heq]
    exact hsep a₀ ha₀ b hb
  have hupper_vmin : upperMass base f v_min = q := by
    unfold upperMass
    have h : ∀ a : A, (if v_min ≤ f a then base a else 0) = if a ∈ T then base a else 0 := by
      intro a
      by_cases ha : a ∈ T
      · simp [ha, hmem_T_ge a ha]
      · simp [ha, not_le.mpr (hnot_T_lt a ha)]
    simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]
    exact hT_mass
  have hthresh : quantileThreshold base q hq1 f = v_min := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a ha => ?_
      have hqle : q ≤ upperMass base f (f a) := (Finset.mem_filter.mp ha).2
      by_contra hgt
      have hv_lt : v_min < f a := not_le.mp hgt
      rcases Finset.exists_mem_eq_inf' hT_ne f with ⟨a₀, ha₀, heq⟩
      have hfa0_lt : f a₀ < f a := heq ▸ hv_lt
      -- Every `x` with `f a ≤ f x` is in `T \ {a₀}`, so `upperMass (f a) ≤ q - base a₀ < q`.
      have hsub : upperMass base f (f a) + base a₀ ≤ upperMass base f v_min := by
        unfold upperMass
        have hterm : ∀ x : A,
            (if f a ≤ f x then base x else 0) + (if x = a₀ then base x else 0) ≤
              if v_min ≤ f x then base x else 0 := by
          intro x
          by_cases hxa : x = a₀
          · subst hxa
            have hnle : ¬ f a ≤ f x := not_le.mpr hfa0_lt
            simp [hnle, hmem_T_ge x ha₀]
          · by_cases hle : f a ≤ f x
            · have hvle : v_min ≤ f x := le_of_lt (lt_of_lt_of_le hv_lt hle)
              simp [hxa, hle, hvle]
            · by_cases hvle : v_min ≤ f x
              · simp [hxa, hle, hvle, base.nonneg x]
              · simp [hxa, hle, hvle]
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hterm x
        rw [Finset.sum_add_distrib] at hsum
        simpa using hsum
      have ha0_pos : 0 < base a₀ := hT_pos a₀ ha₀
      linarith
    · rcases Finset.exists_mem_eq_inf' hT_ne f with ⟨a₀, ha₀, heq⟩
      have helig : a₀ ∈ quantileElig base q f := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ?_⟩
        rw [← heq, hupper_vmin]
      change T.inf' hT_ne f ≤ quantileThreshold base q hq1 f
      rw [heq]
      exact Finset.le_sup' f helig
  -- Now evaluate `quantilizePolicy` at `v = v_min`, where `strictMass + eqMass = q`!
  intro a
  dsimp only [quantilizePolicy]
  rw [hthresh]
  have hsum_q : strictMass base f v_min + eqMass base f v_min = q := by
    rw [← upperMass_eq_strictMass_add_eqMass, hupper_vmin]
  have hmeq_ne : eqMass base f v_min ≠ 0 := by
    have hpos := eqMass_quantileThreshold_pos base hq0 hq1 f
    rw [hthresh] at hpos
    exact ne_of_gt hpos
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hcoef : (q - strictMass base f v_min) / (q * eqMass base f v_min) * base a = base a / q := by
    have hdiff : q - strictMass base f v_min = eqMass base f v_min := by linarith
    rw [hdiff]
    field_simp [hq_ne, hmeq_ne]
  by_cases ha : a ∈ T
  · simp only [ha, ↓reduceIte]
    rcases lt_or_eq_of_le (hmem_T_ge a ha) with hlt | heq
    · simp [hlt]
    · simp [← heq, hcoef]
  · simp only [ha, ↓reduceIte]
    have hlt := hnot_T_lt a ha
    simp [not_lt.mpr (le_of_lt hlt), ne_of_lt hlt]

end Quantilization

end Rati.Irrationality
