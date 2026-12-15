/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Omniprediction
import Rati.LogicalInduction.UnconditionalSuite
import Rati.LogicalInduction.ComputableAumann
import Rati.LogicalInduction.ExtensiveCFR

/-!
# Logical-Inductor Omniprediction & Extensive-Form Correlated Equilibrium

This module connects our 100% `ℝ`-free rational Logical Induction, Online Multicalibration /
Omniprediction, Computable Aumann CE, and Extensive-Form CFR frameworks into two main bridges:

## Main Results

1. **§1 Calibrated Logical Inductors ⟹ Asymptotic Omniprediction**:
   * `bayesAct`, `bayesAct_isBayesAct`, `liaEmpLoss`, `hypEmpLoss`, `gridEmpLoss`, and
     `liaDecisionRegret` over arbitrary finite action spaces `[Fintype A] [Nonempty A]` and
     `[0, L]`-bounded decision losses `ℓ : A → Bool → ℚ`.
   * **`lia_multical_is_asymptotic_omnipredictor`** &
     **`lia_calibrated_is_asymptotic_omnipredictor`**: if a Logical Inductor market
     `P : Market Φ ℚ` satisfies `Omniprediction.IsEpsMultiCalibrated` on each prefix `T ≥ T₀`,
     then simultaneously for EVERY `[0, L]`-bounded loss `ℓ` and EVERY hypothesis `h` in the
     context class, the per-round empirical decision regret against `h` is `≤ 2 * L * |A| * ε`!
   * **`lia_band_calibrated_is_asymptotic_omnipredictor`**: handles arbitrary rational prices
     `P t (φ t) ∈ [0, 1]` snapped to `r`-radius grid buckets with regret `≤ 2 * L * |A| * (ε + r)`.
   * **`unconditional_lia_calibration_omniprediction_bridge`**: wires directly into
     `UnconditionalSuite.unconditional_full_section4_lia_exists_boolean` and
     `SatisfiesFullSection4LIA.calibration` to show that calibrated rational LIA frequencies over
     `(m + 1)`-bucket smooth partitions unconditionally bound downstream expected decision loss
     against EVERY swap rule `ψ : A → A` simultaneously for ALL `[0, L]`-bounded losses `ℓ`!

2. **§2 Extensive-Form Correlated Equilibrium (EFCE) Bridge** (`ExtensiveCFR` + `ComputableAumann`):
   * `EFTree.neg`, `EFTree.swapPlayers`, `pureToBehav`, `prodDist`, `prodJoint`, and exact
     von Stengel–Forges trigger deviation evaluation `efEvalTrig₁` (when recommended `a*` at
     infoset `I*`, switch to any behavioral continuation strategy `σ₁'`).
   * **`IsEpsEFCE`**: 2-player Extensive-Form Correlated Equilibrium over joint distributions `μ`
     on pure strategy profiles `(π₁, π₂)`.
   * **`efce_of_general_ef_nash`** & **`efce_of_ef_nash`**: every product `ε`-EF-Nash
     equilibrium of a perfect-recall extensive-form game is an `ε`-EFCE!
   * **`efce_of_cfr`**: wires `ExtensiveCFR.cfr_converges_to_eps_nash_rat` directly to computable
     `ε`-EFCEs, and **`efce_of_aumannCE`** lifts `ComputableAumann.IsEpsAumannCE` into `IsEpsEFCE`.
   * **`efce_strictly_beats_ef_nash_benchmark`**: kernel-verified rational `0`-EFCE in an
     imperfect-information extensive-form Chicken tree achieving payoffs `(5, 5)` (welfare `10`),
     provably strictly beating EVERY `0`-EF-Nash equilibrium (all of which have welfare `≤ 28 / 3`)!
-/

namespace Rati.LogicalInduction.LogicalOmniprediction

open scoped BigOperators
open Rati.Math Rati.LogicalInduction Rati.LogicalInduction.Existence
  Rati.LogicalInduction.Omniprediction Rati.LogicalInduction.UnconditionalSuite
  Rati.LogicalInduction.ReflectiveOracle Rati.LogicalInduction.EquilibriumDynamics
  Rati.LogicalInduction.ComputableAumann Rati.LogicalInduction.ExtensiveCFR

/-! ## §1 Calibrated Logical Inductors ⟹ Asymptotic Omniprediction -/

section LogicalInductorOmniprediction

/-- Canonical Bayes-optimal action at probability forecast `p : ℚ` for loss `ℓ : A → Bool → ℚ`,
extracted from `Omniprediction.exists_bayesAct`. -/
noncomputable def bayesAct {A : Type*} [Fintype A] [Nonempty A]
    (ℓ : A → Bool → ℚ) (p : ℚ) : A :=
  Classical.choose (exists_bayesAct ℓ p)

/-- `bayesAct ℓ p` satisfies `Omniprediction.IsBayesAct ℓ p`. -/
theorem bayesAct_isBayesAct {A : Type*} [Fintype A] [Nonempty A]
    (ℓ : A → Bool → ℚ) (p : ℚ) :
    IsBayesAct ℓ p (bayesAct ℓ p) :=
  Classical.choose_spec (exists_bayesAct ℓ p)

/-- Cumulative empirical decision loss over `T` rounds of following decision rule `br` on a
Logical Inductor market `P : Market Φ ℚ` along sentence stream `φ : ℕ → Φ` in world `w`. -/
def liaEmpLoss {Φ World A : Type*} (P : Market Φ ℚ) (eval : World → Φ → ℚ)
    (φ : ℕ → Φ) (w : World) (ℓ : A → Bool → ℚ) (br : ℚ → A) (T : ℕ) : ℚ :=
  ∑ t ∈ Finset.range T, affLoss ℓ (br (P t (φ t))) (eval w (φ t))

/-- Cumulative empirical decision loss over `T` rounds of a benchmark hypothesis `h : ℕ → A`
along sentence stream `φ : ℕ → Φ` in world `w`. -/
def hypEmpLoss {Φ World A : Type*} (eval : World → Φ → ℚ)
    (φ : ℕ → Φ) (w : World) (ℓ : A → Bool → ℚ) (h : ℕ → A) (T : ℕ) : ℚ :=
  ∑ t ∈ Finset.range T, affLoss ℓ (h t) (eval w (φ t))

/-- Finite-prefix per-round empirical decision regret of a Logical Inductor market `P` against
benchmark hypothesis `h : ℕ → A`. -/
def liaDecisionRegret {Φ World A : Type*} (P : Market Φ ℚ) (eval : World → Φ → ℚ)
    (φ : ℕ → Φ) (w : World) (ℓ : A → Bool → ℚ) (br : ℚ → A) (h : ℕ → A) (T : ℕ) : ℚ :=
  (liaEmpLoss P eval φ w ℓ br T - hypEmpLoss eval φ w ℓ h T) / (T : ℚ)

/-- Cumulative expected empirical loss under bucketed grid weights `μ : ℕ → Fin K → ℚ` on
finite grid `grid : Fin K → ℚ`. -/
def gridEmpLoss {Φ World A : Type*} {K : ℕ} (eval : World → Φ → ℚ)
    (φ : ℕ → Φ) (w : World) (grid : Fin K → ℚ) (μ : ℕ → Fin K → ℚ)
    (ℓ : A → Bool → ℚ) (br : ℚ → A) (T : ℕ) : ℚ :=
  ∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (eval w (φ t))

/-- Point-bucket indicator distribution `μ t j = 1[j = bucket t]`. -/
def pointBucketDist {K : ℕ} (bucket : ℕ → Fin K) (t : ℕ) (j : Fin K) : ℚ :=
  if j = bucket t then 1 else 0

theorem pointBucketDist_nonneg {K : ℕ} (bucket : ℕ → Fin K) (t : ℕ) (j : Fin K) :
    0 ≤ pointBucketDist bucket t j := by
  unfold pointBucketDist
  split_ifs <;> norm_num

theorem pointBucketDist_sum_one {K : ℕ} (bucket : ℕ → Fin K) (t : ℕ) :
    ∑ j : Fin K, pointBucketDist bucket t j = 1 := by
  unfold pointBucketDist
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem gridEmpLoss_pointBucketDist_eq_liaEmpLoss {Φ World A : Type*} {K : ℕ}
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (φ : ℕ → Φ) (w : World)
    (grid : Fin K → ℚ) (bucket : ℕ → Fin K) (hsnap : ∀ t, P t (φ t) = grid (bucket t))
    (ℓ : A → Bool → ℚ) (br : ℚ → A) (T : ℕ) :
    gridEmpLoss eval φ w grid (pointBucketDist bucket) ℓ br T =
      liaEmpLoss P eval φ w ℓ br T := by
  unfold gridEmpLoss liaEmpLoss pointBucketDist
  refine Finset.sum_congr rfl fun t _ => ?_
  have hterm :
      ∑ j : Fin K, (if j = bucket t then (1 : ℚ) else 0) *
          affLoss ℓ (br (grid j)) (eval w (φ t)) =
      ∑ j : Fin K, if j = bucket t then affLoss ℓ (br (grid j)) (eval w (φ t)) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hterm, Finset.sum_ite_eq' Finset.univ (bucket t)]
  simp [hsnap t]

/-- **Multicalibrated Logical Inductor ⟹ Asymptotic Omniprediction (Bucket-Weight Form)**:
If a bucketed forecast distribution `(grid, μ)` is `ε`-multicalibrated with respect to a context
class `C : ι → ℕ → ℚ` on every prefix `T ≥ T₀` (`0 < T₀`), then simultaneously for EVERY finite
action space `A`, EVERY `[0, L]`-bounded loss `ℓ : A → Bool → ℚ`, EVERY hypothesis `h : ℕ → A`
represented in `C`, and EVERY Bayes-optimal decision rule `br`, the per-round decision regret
against `h` is at most `2 * L * |A| * ε` for all `T ≥ T₀`! -/
theorem lia_multical_is_asymptotic_omnipredictor {ι Φ World : Type*} {K : ℕ}
    (eval : World → Φ → ℚ) (φ : ℕ → Φ) (w : World)
    (C : ι → ℕ → ℚ) (grid : Fin K → ℚ)
    (μ : ℕ → Fin K → ℚ) (hμ0 : ∀ t j, 0 ≤ μ t j) (hμ1 : ∀ t, ∑ j : Fin K, μ t j = 1)
    {ε : ℚ} {T₀ : ℕ} (hT₀ : 0 < T₀)
    (hmc : ∀ T ≥ T₀, IsEpsMultiCalibrated C grid μ id (fun t => eval w (φ t)) T ε) :
    ∀ {A : Type*} [Fintype A] [DecidableEq A]
      (h : ℕ → A) (idx : A → ι), (∀ a t, C (idx a) t = hypIndicator h a t) →
      ∀ (ℓ : A → Bool → ℚ) (L : ℚ), (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
      ∀ (br : ℚ → A), (∀ j : Fin K, IsBayesAct ℓ (grid j) (br (grid j))) →
      ∀ T ≥ T₀,
        (gridEmpLoss eval φ w grid μ ℓ br T - hypEmpLoss eval φ w ℓ h T) / (T : ℚ) ≤
          2 * L * (Fintype.card A : ℚ) * ε := by
  intro A _ _ h idx hidx ℓ L hL br hbr T hT
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le hT₀ hT)
  have homni := multicalibration_implies_omniprediction_rat C grid μ hμ0 hμ1 id
    (fun t => eval w (φ t)) T (hmc T hT) h idx hidx ℓ hL br hbr
  rw [div_le_iff₀ hTpos]
  exact homni

/-- **Calibrated Logical Inductor ⟹ Asymptotic Omniprediction**
(`lia_calibrated_is_asymptotic_omnipredictor`):
If a Logical Inductor market `P : Market Φ ℚ` takes values on a finite rational grid
`P t (φ t) = grid (bucket t)` and satisfies `IsEpsMultiCalibrated` on the level-set indicator
slices `pointBucketDist bucket` for every prefix `T ≥ T₀` (`0 < T₀`), then simultaneously for
EVERY `[Fintype A] [Nonempty A] [DecidableEq A]`, EVERY `[0, L]`-bounded loss `ℓ : A → Bool → ℚ`,
EVERY benchmark hypothesis `h : ℕ → A` in the context class `C`, and EVERY Bayes-optimal rule `br`
(in particular `bayesAct ℓ`), the per-round empirical decision regret `liaDecisionRegret` against
`h` is `≤ 2 * L * |A| * ε` for all `T ≥ T₀`! -/
theorem lia_calibrated_is_asymptotic_omnipredictor {ι Φ World : Type*} {K : ℕ}
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (φ : ℕ → Φ) (w : World)
    (C : ι → ℕ → ℚ) (grid : Fin K → ℚ) (bucket : ℕ → Fin K)
    (hsnap : ∀ t, P t (φ t) = grid (bucket t))
    {ε : ℚ} {T₀ : ℕ} (hT₀ : 0 < T₀)
    (hmc : ∀ T ≥ T₀,
      IsEpsMultiCalibrated C grid (pointBucketDist bucket) id (fun t => eval w (φ t)) T ε) :
    ∀ {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
      (h : ℕ → A) (idx : A → ι), (∀ a t, C (idx a) t = hypIndicator h a t) →
      ∀ (ℓ : A → Bool → ℚ) (L : ℚ), (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
      ∀ (br : ℚ → A), (∀ p, IsBayesAct ℓ p (br p)) →
      ∀ T ≥ T₀,
        liaDecisionRegret P eval φ w ℓ br h T ≤ 2 * L * (Fintype.card A : ℚ) * ε := by
  intro A _ _ _ h idx hidx ℓ L hL br hbr T hT
  unfold liaDecisionRegret
  rw [← gridEmpLoss_pointBucketDist_eq_liaEmpLoss P eval φ w grid bucket hsnap ℓ br T]
  exact lia_multical_is_asymptotic_omnipredictor eval φ w C grid (pointBucketDist bucket)
    (pointBucketDist_nonneg bucket) (pointBucketDist_sum_one bucket) hT₀ hmc
    h idx hidx ℓ L hL br (fun j => hbr (grid j)) T hT

/-- **Grid-Snapped Continuous-Price LIA Omniprediction**
(`lia_band_calibrated_is_asymptotic_omnipredictor`):
Even when `P t (φ t)` takes arbitrary rational values in `[0, 1]` (not restricted to a finite grid),
if `|P t (φ t) - grid (bucket t)| ≤ r` and `P` is `ε`-multicalibrated with respect to its own
exact prices on each `(c, j)` slice for all `T ≥ T₀`, then playing `br (grid (bucket t))` achieves
per-round decision regret `≤ 2 * L * |A| * (ε + r)` simultaneously for EVERY `[0, L]`-bounded
loss `ℓ` and EVERY represented hypothesis `h`! -/
theorem lia_band_calibrated_is_asymptotic_omnipredictor {ι Φ World : Type*} {K : ℕ}
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (φ : ℕ → Φ) (w : World)
    (C : ι → ℕ → ℚ) (hC : ∀ c t, 0 ≤ C c t ∧ C c t ≤ 1)
    (grid : Fin K → ℚ) (bucket : ℕ → Fin K) {r ε : ℚ}
    (hnear : ∀ t, |P t (φ t) - grid (bucket t)| ≤ r)
    {T₀ : ℕ} (hT₀ : 0 < T₀)
    (hmc : ∀ T ≥ T₀, ∀ c : ι,
      ∑ j : Fin K,
        |∑ t ∈ Finset.range T,
          C c t * pointBucketDist bucket t j * (eval w (φ t) - P t (φ t))| ≤ ε * (T : ℚ)) :
    ∀ {A : Type*} [Fintype A] [DecidableEq A]
      (h : ℕ → A) (idx : A → ι), (∀ a t, C (idx a) t = hypIndicator h a t) →
      ∀ (ℓ : A → Bool → ℚ) (L : ℚ), (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
      ∀ (br : ℚ → A), (∀ j : Fin K, IsBayesAct ℓ (grid j) (br (grid j))) →
      ∀ T ≥ T₀,
        (gridEmpLoss eval φ w grid (pointBucketDist bucket) ℓ br T -
          hypEmpLoss eval φ w ℓ h T) / (T : ℚ) ≤
          2 * L * (Fintype.card A : ℚ) * (ε + r) := by
  have hmc_grid : ∀ T ≥ T₀,
      IsEpsMultiCalibrated C grid (pointBucketDist bucket) id
        (fun t => eval w (φ t)) T (ε + r) := by
    intro T hT c
    have htri : ∀ j : Fin K,
        |∑ t ∈ Finset.range T,
            C c t * pointBucketDist bucket t j * (eval w (φ t) - grid j)| ≤
        |∑ t ∈ Finset.range T,
            C c t * pointBucketDist bucket t j * (eval w (φ t) - P t (φ t))| +
        ∑ t ∈ Finset.range T,
            C c t * pointBucketDist bucket t j * r := by
      intro j
      have hsplit :
          (∑ t ∈ Finset.range T,
              C c t * pointBucketDist bucket t j * (eval w (φ t) - grid j)) =
          (∑ t ∈ Finset.range T,
              C c t * pointBucketDist bucket t j * (eval w (φ t) - P t (φ t))) +
          (∑ t ∈ Finset.range T,
              C c t * pointBucketDist bucket t j * (P t (φ t) - grid j)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hsplit]
      refine le_trans (abs_add_le _ _) (add_le_add le_rfl ?_)
      calc |∑ t ∈ Finset.range T,
              C c t * pointBucketDist bucket t j * (P t (φ t) - grid j)|
          ≤ ∑ t ∈ Finset.range T,
              |C c t * pointBucketDist bucket t j * (P t (φ t) - grid j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.range T, C c t * pointBucketDist bucket t j * r := by
            refine Finset.sum_le_sum fun t _ => ?_
            unfold pointBucketDist
            by_cases hj : j = bucket t
            · subst hj
              simp only [↓reduceIte, mul_one]
              rw [abs_mul, abs_of_nonneg (hC c t).1]
              exact mul_le_mul_of_nonneg_left (hnear t) (hC c t).1
            · simp [hj]
    calc ∑ j : Fin K,
            |∑ t ∈ Finset.range T,
              C c t * pointBucketDist bucket t j * (eval w (φ t) - grid j)|
        ≤ ∑ j : Fin K,
            (|∑ t ∈ Finset.range T,
                C c t * pointBucketDist bucket t j * (eval w (φ t) - P t (φ t))| +
             ∑ t ∈ Finset.range T, C c t * pointBucketDist bucket t j * r) :=
          Finset.sum_le_sum fun j _ => htri j
      _ = (∑ j : Fin K,
            |∑ t ∈ Finset.range T,
                C c t * pointBucketDist bucket t j * (eval w (φ t) - P t (φ t))|) +
          (∑ j : Fin K, ∑ t ∈ Finset.range T, C c t * pointBucketDist bucket t j * r) :=
          Finset.sum_add_distrib
      _ ≤ ε * (T : ℚ) + r * (T : ℚ) := by
          refine add_le_add (hmc T hT c) ?_
          rw [Finset.sum_comm]
          have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (hnear 0)
          calc ∑ t ∈ Finset.range T, ∑ j : Fin K, C c t * pointBucketDist bucket t j * r
              = ∑ t ∈ Finset.range T, (C c t * r) * ∑ j : Fin K, pointBucketDist bucket t j := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ t ∈ Finset.range T, C c t * r := by
                refine Finset.sum_congr rfl fun t _ => by rw [pointBucketDist_sum_one, mul_one]
            _ ≤ ∑ _t ∈ Finset.range T, (1 : ℚ) * r :=
                Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hC c t).2 hr0
            _ = r * (T : ℚ) := by simp [mul_comm]
      _ = (ε + r) * (T : ℚ) := by ring
  intro A _ _ h idx hidx ℓ L hL br hbr T hT
  exact lia_multical_is_asymptotic_omnipredictor eval φ w C grid (pointBucketDist bucket)
    (pointBucketDist_nonneg bucket) (pointBucketDist_sum_one bucket) hT₀ hmc_grid
    h idx hidx ℓ L hL br hbr T hT

/-! ### Direct Bridge to `UnconditionalSuite` Rational LIA Calibration -/

section UnconditionalLIABridge

/-- Lower endpoint `j / (m + 1)` of bucket `j : Fin (m + 1)`. -/
def bucketLo (m : ℕ) (j : Fin (m + 1)) : ℚ :=
  (j.val : ℚ) / (m + 1 : ℚ)

/-- Upper endpoint `(j + 1) / (m + 1)` of bucket `j : Fin (m + 1)`. -/
def bucketHi (m : ℕ) (j : Fin (m + 1)) : ℚ :=
  ((j.val : ℚ) + 1) / (m + 1 : ℚ)

/-- Midpoint `(2 * j + 1) / (2 * (m + 1))` of bucket `j : Fin (m + 1)`. -/
def bucketCenter (m : ℕ) (j : Fin (m + 1)) : ℚ :=
  (2 * (j.val : ℚ) + 1) / (2 * (m + 1 : ℚ))

/-- Smooth transition margin `1 / (2 * (m + 1))` for continuous band indicators. -/
def bucketMargin (m : ℕ) : ℚ :=
  1 / (2 * (m + 1 : ℚ))

/-- Evaluated continuous band indicator weight of market price `P (f t) (φ (f t))` in bucket `j`. -/
def bucketWeight {Φ : Type*} (P : Market Φ ℚ) (φ : ℕ → Φ) (f : ℕ → ℕ)
    (m : ℕ) (j : Fin (m + 1)) (t : ℕ) : ℚ :=
  (ctsIndBandFeat (bucketLo m j) (bucketHi m j) (bucketMargin m)
    (.price (f t) (φ (f t)))).eval P

theorem bucketMargin_pos (m : ℕ) : 0 < bucketMargin m := by
  unfold bucketMargin; positivity

theorem bucketWeight_bounds {Φ : Type*} (P : Market Φ ℚ) (φ : ℕ → Φ) (f : ℕ → ℕ)
    (m : ℕ) (j : Fin (m + 1)) (t : ℕ) :
    0 ≤ bucketWeight P φ f m j t ∧ bucketWeight P φ f m j t ≤ 1 :=
  ctsIndBandFeat_bounds P (bucketLo m j) (bucketHi m j) (bucketMargin m) _

/-- Whenever `bucketWeight P φ f m j t > 0`, the market price `P (f t) (φ (f t))` lies within
`1 / (m + 1)` of the bucket midpoint `bucketCenter m j`! -/
theorem abs_sub_bucketCenter_le_of_bucketWeight_pos {Φ : Type*} (P : Market Φ ℚ)
    (φ : ℕ → Φ) (f : ℕ → ℕ) (m : ℕ) (j : Fin (m + 1)) (t : ℕ)
    (hpos : 0 < bucketWeight P φ f m j t) :
    |P (f t) (φ (f t)) - bucketCenter m j| ≤ 1 / (m + 1 : ℚ) := by
  have hm : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  have hr : 0 < bucketMargin m := bucketMargin_pos m
  have hgt : bucketLo m j - bucketMargin m < P (f t) (φ (f t)) := by
    by_contra hle
    push Not at hle
    have h0 : bucketWeight P φ f m j t = 0 := by
      unfold bucketWeight
      rw [ctsIndBandFeat_eval]
      simp only [ExpressibleFeature.eval]
      rw [ctsIndGt_eq_zero_of_le hr hle, zero_mul]
    linarith
  have hlt : P (f t) (φ (f t)) < bucketHi m j + bucketMargin m := by
    by_contra hge
    push Not at hge
    have h0 : bucketWeight P φ f m j t = 0 := by
      unfold bucketWeight
      rw [ctsIndBandFeat_eval]
      simp only [ExpressibleFeature.eval]
      rw [ctsIndLt_eq_zero_of_ge hr hge, mul_zero]
    linarith
  have hlo_eq : bucketCenter m j - 1 / (m + 1 : ℚ) = bucketLo m j - bucketMargin m := by
    unfold bucketCenter bucketLo bucketMargin
    field_simp [ne_of_gt hm]
    ring
  have hhi_eq : bucketCenter m j + 1 / (m + 1 : ℚ) = bucketHi m j + bucketMargin m := by
    unfold bucketCenter bucketHi bucketMargin
    field_simp [ne_of_gt hm]
    ring
  rw [abs_le]
  constructor <;> linarith

/-- At every round `t` with `P (f t) (φ (f t)) ∈ [0, 1]`, the smooth bucket weights satisfy
`1 ≤ ∑ j, bucketWeight P φ f m j t ≤ 2`! -/
theorem bucketWeight_sum_bounds {Φ : Type*} (P : Market Φ ℚ) (φ : ℕ → Φ) (f : ℕ → ℕ)
    (m : ℕ) (t : ℕ) (hP0 : 0 ≤ P (f t) (φ (f t))) (hP1 : P (f t) (φ (f t)) ≤ 1) :
    1 ≤ ∑ j : Fin (m + 1), bucketWeight P φ f m j t ∧
      ∑ j : Fin (m + 1), bucketWeight P φ f m j t ≤ 2 := by
  have hm : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  have hr : 0 < bucketMargin m := bucketMargin_pos m
  set p := P (f t) (φ (f t))
  constructor
  · -- Lower bound `≥ 1`: `k = min m ⌊p * (m + 1)⌋₊` has `bucketLo ≤ p ≤ bucketHi`, so weight `1`!
    let k : ℕ := min m ⌊p * (m + 1 : ℚ)⌋₊
    let jk : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le (min_le_left _ _)⟩
    have hlo : bucketLo m jk ≤ p := by
      unfold bucketLo
      rw [div_le_iff₀ hm]
      have hk_le : (k : ℚ) ≤ (⌊p * (m + 1 : ℚ)⌋₊ : ℚ) :=
        Nat.cast_le.mpr (min_le_right m ⌊p * (m + 1 : ℚ)⌋₊)
      exact le_trans hk_le (Nat.floor_le (mul_nonneg hP0 hm.le))
    have hhi : p ≤ bucketHi m jk := by
      unfold bucketHi
      rw [le_div_iff₀ hm]
      by_cases hfl : ⌊p * (m + 1 : ℚ)⌋₊ ≤ m
      · have hk_eq : k = ⌊p * (m + 1 : ℚ)⌋₊ := min_eq_right hfl
        have hlt := Nat.lt_floor_add_one (p * (m + 1 : ℚ))
        have hcast : ((jk.val : ℚ) + 1) = (⌊p * (m + 1 : ℚ)⌋₊ : ℚ) + 1 := by
          dsimp [jk]; rw [hk_eq]
        linarith
      · have hk_eq : k = m := min_eq_left (by omega)
        have hcast : ((jk.val : ℚ) + 1) = (m + 1 : ℚ) := by
          dsimp [jk]; rw [hk_eq]
        rw [hcast]
        nlinarith
    have hone : bucketWeight P φ f m jk t = 1 :=
      ctsIndBandFeat_eq_one_of_mem P hr (x := .price (f t) (φ (f t))) hlo hhi
    calc (1 : ℚ) = bucketWeight P φ f m jk t := hone.symm
      _ ≤ ∑ j : Fin (m + 1), bucketWeight P φ f m j t :=
          Finset.single_le_sum (fun j _ => (bucketWeight_bounds P φ f m j t).1) (Finset.mem_univ jk)
  · -- Upper bound `≤ 2`: at most 2 buckets can have positive weight!
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j => 0 < bucketWeight P φ f m j t
    have hcard_le : S.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      -- Extract 3 distinct indices `j₁ < j₂ < j₃` in `S`, contradicting `j₃ - j₁ ≥ 2`!
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let jMin := S.min' hne
      let jMax := S.max' hne
      have hmin_mem : jMin ∈ S := Finset.min'_mem S hne
      have hmax_mem : jMax ∈ S := Finset.max'_mem S hne
      have hgap : jMin.val + 2 ≤ jMax.val := by
        by_contra hsmall
        push Not at hsmall
        have hpair : S ⊆ ({jMin, jMax} : Finset (Fin (m + 1))) := by
          intro j hj
          have h1 : jMin.val ≤ j.val := Finset.min'_le S j hj
          have h2 : j.val ≤ jMax.val := Finset.le_max' S j hj
          have hor : j.val = jMin.val ∨ j.val = jMax.val := by omega
          rcases hor with heq | heq
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext heq)))
        have hc := le_trans (Finset.card_le_card hpair) Finset.card_le_two
        omega
      have hmin_pos : 0 < bucketWeight P φ f m jMin t := (Finset.mem_filter.mp hmin_mem).2
      have hmax_pos : 0 < bucketWeight P φ f m jMax t := (Finset.mem_filter.mp hmax_mem).2
      have h1 := abs_sub_bucketCenter_le_of_bucketWeight_pos P φ f m jMin t hmin_pos
      have h2 := abs_sub_bucketCenter_le_of_bucketWeight_pos P φ f m jMax t hmax_pos
      have hlt_hi : p < bucketHi m jMin + bucketMargin m := by
        by_contra hge; push Not at hge
        have h0 : bucketWeight P φ f m jMin t = 0 := by
          unfold bucketWeight
          rw [ctsIndBandFeat_eval]; simp only [ExpressibleFeature.eval]
          rw [ctsIndLt_eq_zero_of_ge hr hge, mul_zero]
        linarith
      have hgt_lo : bucketLo m jMax - bucketMargin m < p := by
        by_contra hle; push Not at hle
        have h0 : bucketWeight P φ f m jMax t = 0 := by
          unfold bucketWeight
          rw [ctsIndBandFeat_eval]; simp only [ExpressibleFeature.eval]
          rw [ctsIndGt_eq_zero_of_le hr hle, zero_mul]
        linarith
      have hdiff : bucketHi m jMin + bucketMargin m ≤ bucketLo m jMax - bucketMargin m := by
        unfold bucketHi bucketLo bucketMargin
        have hgapQ : (jMin.val : ℚ) + 2 ≤ (jMax.val : ℚ) := by exact_mod_cast hgap
        rw [← sub_nonneg]
        have heq :
            ((jMax.val : ℚ) / (m + 1 : ℚ) - 1 / (2 * (m + 1 : ℚ))) -
            (((jMin.val : ℚ) + 1) / (m + 1 : ℚ) + 1 / (2 * (m + 1 : ℚ))) =
            ((jMax.val : ℚ) - (jMin.val : ℚ) - 2) / (m + 1 : ℚ) := by
          field_simp [ne_of_gt hm]; ring
        rw [heq]
        exact div_nonneg (by linarith) hm.le
      linarith
    have hsum_eq :
        ∑ j : Fin (m + 1), bucketWeight P φ f m j t = ∑ j ∈ S, bucketWeight P φ f m j t := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j => 0 < bucketWeight P φ f m j t)]
      have hrest :
          ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 < bucketWeight P φ f m j t),
            bucketWeight P φ f m j t = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hle : bucketWeight P φ f m j t ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
        exact le_antisymm hle (bucketWeight_bounds P φ f m j t).1
      rw [hrest, add_zero]
    rw [hsum_eq]
    calc ∑ j ∈ S, bucketWeight P φ f m j t
        ≤ ∑ _j ∈ S, (1 : ℚ) := Finset.sum_le_sum fun j _ => (bucketWeight_bounds P φ f m j t).2
      _ = (S.card : ℚ) := by simp
      _ ≤ 2 := by exact_mod_cast hcard_le

/-- Unconditional per-bucket eventual calibration bound from `SatisfiesFullSection4LIA.calibration`
(automatically handling both divergent-weight and bounded-weight buckets!). -/
theorem lia_bucket_eventual_calibration {Φ World : Type*}
    {W : WorldStream World} {eval : World → Φ → ℚ}
    {pool : CountableSection4Pool Φ} {P : Market Φ ℚ}
    (hLIA : SatisfiesFullSection4LIA W eval pool P)
    (hP01 : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (idx : ℕ) (truth : ℕ → ℚ) (htruth : ∀ n, 0 ≤ truth n ∧ truth n ≤ 1)
    (m : ℕ) {δ η : ℚ} (hδ : 0 < δ) (hη : 0 < η)
    (hfb : let ⟨φ, f, _⟩ := pool.kellySeqs idx
      ∃ J : ℕ, ∀ j ≥ J, |P (f (j + 1)) (φ (f j)) - truth (f j)| ≤ min (δ / 4) (1 / 4))
    (j : Fin (m + 1)) :
    let ⟨φ, f, _⟩ := pool.kellySeqs idx
    ∃ K : ℕ, ∀ k ≥ K,
      |∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (P (f t) (φ (f t)) - truth (f t))| ≤
        δ * (∑ t ∈ Finset.range k, bucketWeight P φ f m j t) + η * (k : ℚ) := by
  rcases hk : pool.kellySeqs idx with ⟨φ, f, hf⟩
  simp only [hk] at hfb ⊢
  by_cases hdiv : ∀ M : ℚ, ∃ K : ℕ, M < ∑ t ∈ Finset.range K, bucketWeight P φ f m j t
  · have hcal := hLIA.calibration idx truth (bucketLo m j) (bucketHi m j) (bucketMargin m) δ hδ
    simp only [hk] at hcal
    obtain ⟨K, hK⟩ := hcal htruth hfb hdiv
    refine ⟨K, fun k hk' => ?_⟩
    have hlt :
        |∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (P (f t) (φ (f t)) - truth (f t))| <
        δ * ∑ t ∈ Finset.range k, bucketWeight P φ f m j t := hK k hk'
    have hηk : 0 ≤ η * (k : ℚ) := mul_nonneg hη.le (Nat.cast_nonneg k)
    linarith
  · push Not at hdiv
    rcases hdiv with ⟨M, hM⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (max M 0 / η)
    refine ⟨K, fun k hk' => ?_⟩
    have habs_le :
        |∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (P (f t) (φ (f t)) - truth (f t))| ≤
          ∑ t ∈ Finset.range k, bucketWeight P φ f m j t := by
      calc |∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (P (f t) (φ (f t)) - truth (f t))|
          ≤ ∑ t ∈ Finset.range k,
              |bucketWeight P φ f m j t * (P (f t) (φ (f t)) - truth (f t))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.range k, bucketWeight P φ f m j t := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hw := (bucketWeight_bounds P φ f m j t).1
            rw [abs_mul, abs_of_nonneg hw]
            have hdiff1 : |P (f t) (φ (f t)) - truth (f t)| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [(hP01 (f t) (φ (f t))).1, (hP01 (f t) (φ (f t))).2,
                (htruth (f t)).1, (htruth (f t)).2]
            calc bucketWeight P φ f m j t * |P (f t) (φ (f t)) - truth (f t)|
                ≤ bucketWeight P φ f m j t * 1 := mul_le_mul_of_nonneg_left hdiff1 hw
              _ = bucketWeight P φ f m j t := mul_one _
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range k, bucketWeight P φ f m j t :=
      Finset.sum_nonneg fun t _ => (bucketWeight_bounds P φ f m j t).1
    have hM_le : M ≤ η * (k : ℚ) := by
      have hkQ : max M 0 / η < (k : ℚ) :=
        lt_of_lt_of_le hK (by exact_mod_cast hk')
      have h1 : max M 0 < (k : ℚ) * η := (div_lt_iff₀ hη).mp hkQ
      linarith [le_max_left M 0]
    have hδ_nn : 0 ≤ δ * ∑ t ∈ Finset.range k, bucketWeight P φ f m j t :=
      mul_nonneg hδ.le hsum_nn
    linarith [hM k]

/-- **FLAGSHIP UNCONDITIONAL LIA CALIBRATION ⟹ OMNIPREDICTION BRIDGE
(`unconditional_lia_calibration_omniprediction_bridge`)**:
Directly wires `UnconditionalSuite.unconditional_full_section4_lia_exists_boolean` into finite-grid
decision-theoretic omniprediction! Produces a SINGLE rational Logical Inductor `P : Market Φ ℚ`
satisfying ALL 15 properties of `SatisfiesFullSection4LIA`, such that for EVERY feedback-calibrated
schedule `(φ, f)` in `pool.kellySeqs` and EVERY `ε > 0`, there exist an explicit finite grid size
`m + 1` and horizon `K₀ > 0` such that for ALL `k ≥ K₀`, simultaneously for:
* EVERY action space `A`,
* EVERY `[0, L]`-bounded loss `ℓ : A → Bool → ℚ` (`0 ≤ L`),
* EVERY Bayes-optimal decision rule `br : ℚ → A` on the bucket centers `bucketCenter m`, and
* EVERY action swap map `ψ : A → A` (in particular every constant benchmark action `a₀`),
the average bucket-weighted expected decision regret is at most `2 * L * ε` — ZERO `ℝ`, ZERO
trader-membership boilerplate! -/
theorem unconditional_lia_calibration_omniprediction_bridge {Φ World : Type*} [Countable Φ]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → ℚ}
    (hbool : ∀ w ∈ W.atDay 0, ∀ φ, eval w φ = 0 ∨ eval w φ = 1)
    (pool : CountableSection4Pool Φ) :
    ∃ P : Market Φ ℚ,
      IsLogicalInductorStream W eval ((fullSection4EfficiencyClass pool).toTraderClass P) P ∧
      SatisfiesFullSection4LIA W eval pool P ∧
      ∀ (idx : ℕ) (truth : ℕ → ℚ), (∀ n, 0 ≤ truth n ∧ truth n ≤ 1) →
      ∀ {ε : ℚ}, 0 < ε →
        let ⟨φ, f, _⟩ := pool.kellySeqs idx
        (∃ J : ℕ, ∀ j ≥ J, |P (f (j + 1)) (φ (f j)) - truth (f j)| ≤ min (ε / 32) (1 / 4)) →
        ∃ (m K₀ : ℕ), 0 < K₀ ∧
          ∀ k ≥ K₀,
            ∀ {A : Type*} (ℓ : A → Bool → ℚ) (L : ℚ),
              0 ≤ L → (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
              ∀ (br : ℚ → A),
                (∀ j : Fin (m + 1), IsBayesAct ℓ (bucketCenter m j) (br (bucketCenter m j))) →
              ∀ (ψ : A → A),
                ((∑ t ∈ Finset.range k, ∑ j : Fin (m + 1),
                    bucketWeight P φ f m j t *
                      affLoss ℓ (br (bucketCenter m j)) (truth (f t))) -
                  (∑ t ∈ Finset.range k, ∑ j : Fin (m + 1),
                    bucketWeight P φ f m j t *
                      affLoss ℓ (ψ (br (bucketCenter m j))) (truth (f t)))) / (k : ℚ) ≤
                  2 * L * ε := by
  obtain ⟨P, hLI, hLIA⟩ := unconditional_full_section4_lia_exists_boolean hW hbool pool
  have hP01 : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1 := hLIA.core.unit
  refine ⟨P, hLI, hLIA, fun idx truth htruth ε hε => ?_⟩
  rcases hk : pool.kellySeqs idx with ⟨φ, f, hf⟩
  intro hfb
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / ε)
  have hm_pos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  have hm_inv : 1 / (m + 1 : ℚ) ≤ ε / 8 := by
    have h1 : 8 < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hm
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    nlinarith
  let δ : ℚ := ε / 8
  let η : ℚ := ε / (2 * (m + 1 : ℚ))
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hfb' : ∃ J : ℕ, ∀ j ≥ J, |P (f (j + 1)) (φ (f j)) - truth (f j)| ≤ min (δ / 4) (1 / 4) := by
    have hδ4 : δ / 4 = ε / 32 := by dsimp [δ]; ring
    simpa [hδ4] using hfb
  have hper : ∀ j : Fin (m + 1), ∃ K : ℕ, ∀ k ≥ K,
      |∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (P (f t) (φ (f t)) - truth (f t))| ≤
        δ * (∑ t ∈ Finset.range k, bucketWeight P φ f m j t) + η * (k : ℚ) := by
    intro j
    have h := lia_bucket_eventual_calibration hLIA hP01 idx truth htruth m hδ hη
      (by simpa [hk] using hfb') j
    simpa [hk] using h
  choose K_of hK_of using hper
  let K₀ : ℕ := max 1 (Finset.univ.sup K_of)
  refine ⟨m, K₀, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _),
    fun k hk' A ℓ L hL0 hL br hbr ψ => ?_⟩
  have hk_pos : (0 : ℚ) < (k : ℚ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hk')
  -- Aggregate calibration error across all `(m + 1)` buckets relative to `bucketCenter m j`
  have hcal_all :
      ∑ j : Fin (m + 1),
        |∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (truth (f t) - bucketCenter m j)| ≤
      ε * (k : ℚ) := by
    have htri : ∀ j : Fin (m + 1),
        |∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (truth (f t) - bucketCenter m j)| ≤
        |∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (P (f t) (φ (f t)) - truth (f t))| +
        (1 / (m + 1 : ℚ)) * ∑ t ∈ Finset.range k, bucketWeight P φ f m j t := by
      intro j
      have hsplit :
          (∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (truth (f t) - bucketCenter m j)) =
          -(∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (P (f t) (φ (f t)) - truth (f t))) +
          (∑ t ∈ Finset.range k,
              bucketWeight P φ f m j t * (P (f t) (φ (f t)) - bucketCenter m j)) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hsplit]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_neg]
      refine add_le_add le_rfl ?_
      calc |∑ t ∈ Finset.range k,
              bucketWeight P φ f m j t * (P (f t) (φ (f t)) - bucketCenter m j)|
          ≤ ∑ t ∈ Finset.range k,
              |bucketWeight P φ f m j t * (P (f t) (φ (f t)) - bucketCenter m j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (1 / (m + 1 : ℚ)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hw0 := (bucketWeight_bounds P φ f m j t).1
            rcases eq_or_lt_of_le hw0 with h0 | hpos
            · rw [← h0]; simp
            · rw [abs_mul, abs_of_nonneg hw0]
              exact mul_le_mul_of_nonneg_left
                (abs_sub_bucketCenter_le_of_bucketWeight_pos P φ f m j t hpos) hw0
        _ = (1 / (m + 1 : ℚ)) * ∑ t ∈ Finset.range k, bucketWeight P φ f m j t := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    have hsum_wt :
        ∑ j : Fin (m + 1), ∑ t ∈ Finset.range k, bucketWeight P φ f m j t ≤ 2 * (k : ℚ) := by
      rw [Finset.sum_comm]
      calc ∑ t ∈ Finset.range k, ∑ j : Fin (m + 1), bucketWeight P φ f m j t
          ≤ ∑ _t ∈ Finset.range k, (2 : ℚ) :=
            Finset.sum_le_sum fun t _ =>
              (bucketWeight_sum_bounds P φ f m t (hP01 (f t) (φ (f t))).1
                (hP01 (f t) (φ (f t))).2).2
        _ = 2 * (k : ℚ) := by simp [mul_comm]
    calc ∑ j : Fin (m + 1),
            |∑ t ∈ Finset.range k, bucketWeight P φ f m j t * (truth (f t) - bucketCenter m j)|
        ≤ ∑ j : Fin (m + 1),
            ((δ + 1 / (m + 1 : ℚ)) * (∑ t ∈ Finset.range k, bucketWeight P φ f m j t) +
              η * (k : ℚ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hkj : K_of j ≤ k :=
            le_trans (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right 1 _)) hk'
          have h1 := htri j
          have h2 := hK_of j k hkj
          linarith
      _ = (δ + 1 / (m + 1 : ℚ)) *
            (∑ j : Fin (m + 1), ∑ t ∈ Finset.range k, bucketWeight P φ f m j t) +
          ((m + 1 : ℚ) * η) * (k : ℚ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ (δ + 1 / (m + 1 : ℚ)) * (2 * (k : ℚ)) + ((m + 1 : ℚ) * η) * (k : ℚ) := by
          refine add_le_add ?_ le_rfl
          exact mul_le_mul_of_nonneg_left hsum_wt (add_nonneg hδ.le (by positivity))
      _ ≤ ε * (k : ℚ) := by
          have hηm : (m + 1 : ℚ) * η = ε / 2 := by
            dsimp [η]; field_simp [ne_of_gt hm_pos]
          have hδ_le : δ + 1 / (m + 1 : ℚ) ≤ ε / 4 := by dsimp [δ]; linarith
          rw [hηm]
          nlinarith
  have hswap := calibrated_implies_no_action_swap_regret (bucketCenter m)
    (fun t j => bucketWeight P φ f m j t)
    (fun t j => (bucketWeight_bounds P φ f m j t).1)
    (fun t => truth (f t)) k hcal_all ℓ hL0 hL br hbr ψ
  rw [div_le_iff₀ hk_pos]
  exact hswap

end UnconditionalLIABridge

end LogicalInductorOmniprediction

/-! ## §2 Extensive-Form Correlated Equilibrium (EFCE) Bridge -/

section ExtensiveFormCorrelatedEquilibrium

/-- Negate terminal payoffs of an `EFTree` without swapping players. -/
def efTreeNeg {I₁ I₂ A₁ A₂ : Type} : EFTree I₁ I₂ A₁ A₂ → EFTree I₁ I₂ A₁ A₂
  | .leaf u => .leaf (-u)
  | .chance n p hp next => .chance n p hp (fun ω => efTreeNeg (next ω))
  | .p1 info next => .p1 info (fun a => efTreeNeg (next a))
  | .p2 info next => .p2 info (fun b => efTreeNeg (next b))

/-- Swap Players 1 and 2 in an `EFTree` WITHOUT negating terminal payoffs (for general-sum EFCE). -/
def efTreeSwap {I₁ I₂ A₁ A₂ : Type} : EFTree I₁ I₂ A₁ A₂ → EFTree I₂ I₁ A₂ A₁
  | .leaf u => .leaf u
  | .chance n p hp next => .chance n p hp (fun ω => efTreeSwap (next ω))
  | .p1 info next => .p2 info (fun a => efTreeSwap (next a))
  | .p2 info next => .p1 info (fun b => efTreeSwap (next b))

theorem efEval_efTreeNeg {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (T : EFTree I₁ I₂ A₁ A₂) :
    efEval σ₁ σ₂ (efTreeNeg T) = -efEval σ₁ σ₂ T := by
  induction T with
  | leaf u => rfl
  | chance _ _ _ _ ih => simp only [efTreeNeg, efEval, ih, mul_neg, Finset.sum_neg_distrib]
  | p1 _ _ ih => simp only [efTreeNeg, efEval, ih, mul_neg, Finset.sum_neg_distrib]
  | p2 _ _ ih => simp only [efTreeNeg, efEval, ih, mul_neg, Finset.sum_neg_distrib]

theorem efEval_efTreeSwap {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (T : EFTree I₁ I₂ A₁ A₂) :
    efEval σ₂ σ₁ (efTreeSwap T) = efEval σ₁ σ₂ T := by
  induction T with
  | leaf u => rfl
  | chance _ _ _ _ ih => simp only [efTreeSwap, efEval, ih]
  | p1 _ _ ih => simp only [efTreeSwap, efEval, ih]
  | p2 _ _ ih => simp only [efTreeSwap, efEval, ih]

theorem efTreeSwap_swap {I₁ I₂ A₁ A₂ : Type} (T : EFTree I₁ I₂ A₁ A₂) :
    efTreeSwap (efTreeSwap T) = T := by
  induction T with
  | leaf _ => rfl
  | chance _ _ _ _ ih => simp only [efTreeSwap]; congr 1; funext ω; exact ih ω
  | p1 _ _ ih => simp only [efTreeSwap]; congr 1; funext a; exact ih a
  | p2 _ _ ih => simp only [efTreeSwap]; congr 1; funext b; exact ih b

theorem efTreeSwap_efTreeNeg_eq_flip {I₁ I₂ A₁ A₂ : Type} (T : EFTree I₁ I₂ A₁ A₂) :
    efTreeSwap (efTreeNeg T) = T.flip := by
  induction T with
  | leaf u => rfl
  | chance _ _ _ _ ih =>
    simp only [efTreeNeg, efTreeSwap, EFTree.flip]; congr 1; funext ω; exact ih ω
  | p1 _ _ ih =>
    simp only [efTreeNeg, efTreeSwap, EFTree.flip]; congr 1; funext a; exact ih a
  | p2 _ _ ih =>
    simp only [efTreeNeg, efTreeSwap, EFTree.flip]; congr 1; funext b; exact ih b

theorem hasPerfectRecall₁_efTreeSwap_iff_flip {I₁ I₂ A₁ A₂ : Type}
    (hist₂ : I₂ → List (I₂ × A₂)) (h : List (I₂ × A₂)) (T : EFTree I₁ I₂ A₁ A₂) :
    HasPerfectRecall₁ hist₂ h (efTreeSwap T) ↔ HasPerfectRecall₁ hist₂ h T.flip := by
  induction T generalizing h with
  | leaf _ => simp [efTreeSwap, EFTree.flip, HasPerfectRecall₁]
  | chance _ _ _ _ ih =>
    simp only [efTreeSwap, EFTree.flip, HasPerfectRecall₁]
    exact forall_congr' fun ω => ih ω h
  | p1 _ _ ih =>
    simp only [efTreeSwap, EFTree.flip, HasPerfectRecall₁]
    exact forall_congr' fun a => ih a h
  | p2 info _ ih =>
    simp only [efTreeSwap, EFTree.flip, HasPerfectRecall₁]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun b => ih b ((info, b) :: h)

theorem perfectRecall₁_efTreeSwap_iff {I₁ I₂ A₁ A₂ : Type} (T : EFTree I₁ I₂ A₁ A₂) :
    PerfectRecall₁ (efTreeSwap T) ↔ PerfectRecall₂ T := by
  unfold PerfectRecall₁ PerfectRecall₂
  exact exists_congr fun hist₂ => hasPerfectRecall₁_efTreeSwap_iff_flip hist₂ [] T

/-- Lift a pure strategy `π : I → A` to a degenerate behavioral strategy `I → A → ℚ`. -/
def pureToBehav {I A : Type} [DecidableEq A] (π : I → A) (info : I) (a : A) : ℚ :=
  if π info = a then 1 else 0

theorem pureToBehav_isBehavStrat {I A : Type} [Fintype A] [DecidableEq A] (π : I → A) :
    IsBehavStrat (pureToBehav π) := by
  intro info
  refine ⟨fun a => by unfold pureToBehav; split_ifs <;> norm_num, ?_⟩
  unfold pureToBehav
  have hrew : (∑ a : A, if π info = a then (1 : ℚ) else 0) =
      ∑ a : A, if a = π info then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun a _ => by by_cases h : a = π info <;> simp [h, eq_comm]
  rw [hrew, Finset.sum_ite_eq' Finset.univ (π info)]
  simp

/-- Product distribution over pure strategies `π : I → A` induced by a behavioral strategy
`σ : I → A → ℚ`: `prodDist σ π = ∏ I, σ I (π I)`. -/
def prodDist {I A : Type} [Fintype I] (σ : I → A → ℚ) (π : I → A) : ℚ :=
  ∏ info : I, σ info (π info)

theorem prodDist_isMixed {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {σ : I → A → ℚ} (hσ : IsBehavStrat σ) :
    IsMixed (prodDist σ) := by
  refine ⟨fun π => Finset.prod_nonneg fun info _ => (hσ info).1 (π info), ?_⟩
  unfold prodDist
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun info _ => (hσ info).2

/-- Product joint distribution over pure strategy profiles `(π₁, π₂)` induced by `(σ₁, σ₂)`. -/
def prodJoint {I₁ I₂ A₁ A₂ : Type} [Fintype I₁] [Fintype I₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (p : (I₁ → A₁) × (I₂ → A₂)) : ℚ :=
  prodDist σ₁ p.1 * prodDist σ₂ p.2

theorem prodJoint_isMixed {I₁ I₂ A₁ A₂ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype A₁] [Fintype A₂]
    {σ₁ : I₁ → A₁ → ℚ} {σ₂ : I₂ → A₂ → ℚ} (hσ₁ : IsBehavStrat σ₁) (hσ₂ : IsBehavStrat σ₂) :
    IsMixed (prodJoint σ₁ σ₂) := by
  have h1 := prodDist_isMixed hσ₁
  have h2 := prodDist_isMixed hσ₂
  refine ⟨fun p => mul_nonneg (h1.1 p.1) (h2.1 p.2), ?_⟩
  unfold prodJoint
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, h2.2, mul_one, h1.2]

/-- **von Stengel–Forges Trigger Deviation Evaluation (`efEvalTrig₁`)**:
Given recommended pure strategy `π₁ : I₁ → A₁` and opponent behavioral strategy `σ₂`:
Player 1 obeys `π₁` until reaching infoset `I*` with recommended action `π₁ I* = a*`, at which
point she triggers and switches to an arbitrary behavioral continuation strategy `σ₁'` for the
entire subtree rooted at `I*`! -/
def efEvalTrig₁ {I₁ I₂ A₁ A₂ : Type} [DecidableEq I₁] [DecidableEq A₁] [Fintype A₁] [Fintype A₂]
    (IStar : I₁) (aStar : A₁) (σ₁' : I₁ → A₁ → ℚ)
    (π₁ : I₁ → A₁) (σ₂ : I₂ → A₂ → ℚ) : EFTree I₁ I₂ A₁ A₂ → ℚ
  | .leaf u => u
  | .chance _ p _ next => ∑ ω, p ω * efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (next ω)
  | .p2 info next => ∑ b : A₂, σ₂ info b * efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (next b)
  | .p1 info next =>
      if info = IStar ∧ π₁ IStar = aStar then
        efEval σ₁' σ₂ (.p1 info next)
      else
        efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (next (π₁ info))

/-- General-sum 2-player Extensive-Form `ε`-Nash Equilibrium for payoff trees `(T₁, T₂)`. -/
def IsEpsGeneralEFNash {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (T₁ T₂ : EFTree I₁ I₂ A₁ A₂) (ε : ℚ) (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) : Prop :=
  IsBehavStrat σ₁ ∧ IsBehavStrat σ₂ ∧
  (∀ σ₁' : I₁ → A₁ → ℚ, IsBehavStrat σ₁' → efEval σ₁' σ₂ T₁ ≤ efEval σ₁ σ₂ T₁ + ε) ∧
  (∀ σ₂' : I₂ → A₂ → ℚ, IsBehavStrat σ₂' → efEval σ₁ σ₂' T₂ ≤ efEval σ₁ σ₂ T₂ + ε)

theorem isEpsEFNash_iff_general {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (T : EFTree I₁ I₂ A₁ A₂) (ε : ℚ) (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) :
    IsEpsEFNash T ε σ₁ σ₂ ↔ IsEpsGeneralEFNash T (efTreeNeg T) ε σ₁ σ₂ := by
  unfold IsEpsEFNash IsEpsGeneralEFNash
  simp only [efEval_efTreeNeg]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun _ => imp_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- **2-Player Extensive-Form Correlated Equilibrium (`IsEpsEFCE`)** (von Stengel–Forges 2008):
A joint rational distribution `μ` over pure strategy profiles `(π₁, π₂)` such that:
1. For EVERY Player-1 trigger `(I*, a*)` and EVERY behavioral continuation deviation `σ₁'`,
   triggering upon receiving recommendation `a*` at infoset `I*` increases Player 1's expected
   payoff by at most `ε`;
2. Symmetrically, for EVERY Player-2 trigger `(J*, b*)` and EVERY behavioral continuation
   deviation `σ₂'`, triggering increases Player 2's expected payoff by at most `ε`! -/
def IsEpsEFCE {I₁ I₂ A₁ A₂ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    (T₁ T₂ : EFTree I₁ I₂ A₁ A₂) (ε : ℚ)
    (μ : (I₁ → A₁) × (I₂ → A₂) → ℚ) : Prop :=
  IsMixed μ ∧
  (∀ (IStar : I₁) (aStar : A₁) (σ₁' : I₁ → A₁ → ℚ), IsBehavStrat σ₁' →
    ∑ p : (I₁ → A₁) × (I₂ → A₂),
        μ p * efEvalTrig₁ IStar aStar σ₁' p.1 (pureToBehav p.2) T₁ ≤
      (∑ p : (I₁ → A₁) × (I₂ → A₂),
        μ p * efEval (pureToBehav p.1) (pureToBehav p.2) T₁) + ε) ∧
  (∀ (JStar : I₂) (bStar : A₂) (σ₂' : I₂ → A₂ → ℚ), IsBehavStrat σ₂' →
    ∑ p : (I₁ → A₁) × (I₂ → A₂),
        μ p * efEvalTrig₁ JStar bStar σ₂' p.2 (pureToBehav p.1) (efTreeSwap T₂) ≤
      (∑ p : (I₁ → A₁) × (I₂ → A₂),
        μ p * efEval (pureToBehav p.1) (pureToBehav p.2) T₂) + ε)

/-- Splitting a sum over `π : I → A` at a single coordinate `info : I` via `Equiv.piSplitAt`. -/
private theorem sum_prodDist_at_coord {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {σ : I → A → ℚ} (hσ : IsBehavStrat σ) (info : I) (F : A → (I → A) → ℚ)
    (hind : ∀ (π : I → A) (a b : A), F a (Function.update π info b) = F a π) :
    ∑ π : I → A, prodDist σ π * F (π info) π =
      ∑ a : A, σ info a * ∑ π : I → A, prodDist σ π * F a π := by
  let e := Equiv.piSplitAt info (fun _ : I => A)
  have hprod_split : ∀ (a : A) (rest : {j : I // j ≠ info} → A),
      prodDist σ (e.symm (a, rest)) =
        σ info a * ∏ j : {j : I // j ≠ info}, σ j.1 (rest j) := by
    intro a rest
    unfold prodDist
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => σ j (e.symm (a, rest) j)) (Finset.mem_univ info)]
    have h1 : e.symm (a, rest) info = a := by simp [e]
    rw [h1]
    congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase info)]
    let eSub : {j // j ∈ Finset.univ.erase info} ≃ {j : I // j ≠ info} :=
      Equiv.subtypeEquivRight (by simp)
    rw [← Equiv.prod_comp eSub (fun j : {j : I // j ≠ info} => σ j.1 (rest j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hne : j.1 ≠ info := (Finset.mem_erase.mp j.2).1
    have h2 : e.symm (a, rest) j.1 = rest (eSub j) := by
      simp only [e, eSub, Equiv.piSplitAt, Equiv.symm_mk, Equiv.coe_fn_mk, hne, ↓reduceDIte]
      rfl
    rw [h2]
    rfl
  have hF_ind : ∀ (a b : A) (rest : {j : I // j ≠ info} → A),
      F a (e.symm (b, rest)) = F a (e.symm (a, rest)) := by
    intro a b rest
    have hupd : e.symm (b, rest) = Function.update (e.symm (a, rest)) info b := by
      funext j
      by_cases hj : j = info
      · subst hj; simp [e]
      · simp [e, Equiv.piSplitAt, Function.update, hj]
    rw [hupd, hind]
  -- Rewrite LHS via `e.symm`
  have hlhs :
      ∑ π : I → A, prodDist σ π * F (π info) π =
      ∑ a : A, σ info a *
        ∑ rest : {j : I // j ≠ info} → A,
          (∏ j : {j : I // j ≠ info}, σ j.1 (rest j)) * F a (e.symm (a, rest)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rest _ => ?_
    have h1 : e.symm (a, rest) info = a := by simp [e]
    rw [h1, hprod_split]; ring
  -- Rewrite RHS inner sum via `e.symm`
  have hrhs : ∀ a : A,
      ∑ π : I → A, prodDist σ π * F a π =
      ∑ rest : {j : I // j ≠ info} → A,
        (∏ j : {j : I // j ≠ info}, σ j.1 (rest j)) * F a (e.symm (a, rest)) := by
    intro a
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun rest _ => ?_
    calc ∑ b : A, prodDist σ (e.symm (b, rest)) * F a (e.symm (b, rest))
        = ∑ b : A, σ info b *
            ((∏ j : {j : I // j ≠ info}, σ j.1 (rest j)) * F a (e.symm (a, rest))) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hprod_split, hF_ind a b rest]; ring
      _ = (∑ b : A, σ info b) *
            ((∏ j : {j : I // j ≠ info}, σ j.1 (rest j)) * F a (e.symm (a, rest))) :=
          (Finset.sum_mul ..).symm
      _ = (∏ j : {j : I // j ≠ info}, σ j.1 (rest j)) * F a (e.symm (a, rest)) := by
          rw [(hσ info).2, one_mul]
  rw [hlhs]
  exact Finset.sum_congr rfl fun a _ => by rw [hrhs a]

/-- `efEval (pureToBehav π₁) σ₂ T` does not depend on `π₁ info` if `info` never appears in `T`. -/
private theorem efEval_pure_update_eq {I₁ I₂ A₁ A₂ : Type} [DecidableEq I₁] [DecidableEq A₁]
    [Fintype A₁] [Fintype A₂]
    {hist₁ : I₁ → List (I₁ × A₁)} {h : List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ h T)
    (π₁ : I₁ → A₁) (σ₂ : I₂ → A₂ → ℚ) {info : I₁} (hmem : ∃ a, (info, a) ∈ h) (b : A₁) :
    efEval (pureToBehav (Function.update π₁ info b)) σ₂ T =
      efEval (pureToBehav π₁) σ₂ T := by
  induction T generalizing h with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [efEval]
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω (hpr ω) hmem]
  | p2 _ _ ih =>
    simp only [efEval]
    exact Finset.sum_congr rfl fun b' _ => by rw [ih b' (hpr b') hmem]
  | p1 info' next ih =>
    rcases hpr with ⟨_, hno, hnext⟩
    rcases hmem with ⟨a₀, ha₀⟩
    have hne : info' ≠ info := fun heq => hno (info, a₀) ha₀ heq.symm
    simp only [efEval]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hupd : pureToBehav (Function.update π₁ info b) info' a = pureToBehav π₁ info' a := by
      unfold pureToBehav
      rw [Function.update_of_ne hne]
    rw [hupd, ih a (hnext a) ⟨a₀, List.mem_cons_of_mem _ ha₀⟩]

/-- `efEvalTrig₁` coincides with `efEval (pureToBehav π₁)` whenever `I*` is already in `h`
(cannot be visited again under Perfect Recall!). -/
private theorem efEvalTrig₁_eq_efEval_of_visited {I₁ I₂ A₁ A₂ : Type}
    [DecidableEq I₁] [DecidableEq A₁] [Fintype A₁] [Fintype A₂]
    {hist₁ : I₁ → List (I₁ × A₁)} {h : List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ h T)
    (IStar : I₁) (aStar : A₁) (σ₁' : I₁ → A₁ → ℚ) (π₁ : I₁ → A₁) (σ₂ : I₂ → A₂ → ℚ)
    (hvis : ∃ a, (IStar, a) ∈ h) :
    efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ T = efEval (pureToBehav π₁) σ₂ T := by
  induction T generalizing h with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [efEvalTrig₁, efEval]
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω (hpr ω) hvis]
  | p2 _ _ ih =>
    simp only [efEvalTrig₁, efEval]
    exact Finset.sum_congr rfl fun b _ => by rw [ih b (hpr b) hvis]
  | p1 info next ih =>
    rcases hpr with ⟨_, hno, hnext⟩
    rcases hvis with ⟨a₀, ha₀⟩
    have hne : info ≠ IStar := fun heq => hno (IStar, a₀) ha₀ heq.symm
    simp only [efEvalTrig₁, hne, false_and, ↓reduceIte, efEval]
    rw [ih (π₁ info) (hnext (π₁ info)) ⟨a₀, List.mem_cons_of_mem _ ha₀⟩]
    have hsum :
        ∑ a : A₁, pureToBehav π₁ info a * efEval (pureToBehav π₁) σ₂ (next a) =
        ∑ a : A₁, if a = π₁ info then efEval (pureToBehav π₁) σ₂ (next a) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold pureToBehav
      by_cases ha : a = π₁ info <;> simp [ha, eq_comm]
    rw [hsum, Finset.sum_ite_eq' Finset.univ (π₁ info)]
    simp

/-- `efEvalTrig₁` does not depend on `π₁ info` if `info` is already in `h`. -/
private theorem efEvalTrig₁_update_eq {I₁ I₂ A₁ A₂ : Type}
    [DecidableEq I₁] [DecidableEq A₁] [Fintype A₁] [Fintype A₂]
    {hist₁ : I₁ → List (I₁ × A₁)} {h : List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ h T)
    (IStar : I₁) (aStar : A₁) (σ₁' : I₁ → A₁ → ℚ) (π₁ : I₁ → A₁) (σ₂ : I₂ → A₂ → ℚ)
    {info : I₁} (hmem : ∃ a, (info, a) ∈ h) (b : A₁) :
    efEvalTrig₁ IStar aStar σ₁' (Function.update π₁ info b) σ₂ T =
      efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ T := by
  induction T generalizing h with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [efEvalTrig₁]
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω (hpr ω) hmem]
  | p2 _ _ ih =>
    simp only [efEvalTrig₁]
    exact Finset.sum_congr rfl fun b' _ => by rw [ih b' (hpr b') hmem]
  | p1 info' next ih =>
    rcases hpr with ⟨_, hno, hnext⟩
    rcases hmem with ⟨a₀, ha₀⟩
    have hne : info' ≠ info := fun heq => hno (info, a₀) ha₀ heq.symm
    simp only [efEvalTrig₁]
    by_cases hI : info' = IStar
    · subst hI
      rw [Function.update_of_ne hne]
      split_ifs
      · rfl
      · exact ih (π₁ info') (hnext (π₁ info')) ⟨a₀, List.mem_cons_of_mem _ ha₀⟩
    · simp only [hI, false_and, ↓reduceIte, Function.update_of_ne hne]
      exact ih (π₁ info') (hnext (π₁ info')) ⟨a₀, List.mem_cons_of_mem _ ha₀⟩

/-- Exact Kuhn's Theorem (Behavioral → Pure Mixture Equivalence): under Player-1 Perfect Recall,
sampling pure `π₁ ~ prodDist σ₁` yields the exact same expected payoff as behavioral `σ₁`! -/
theorem sum_prodDist_efEval_eq {I₁ I₂ A₁ A₂ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype A₁] [DecidableEq A₁] [Fintype A₂]
    {hist₁ : I₁ → List (I₁ × A₁)} {h : List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ h T)
    {σ₁ : I₁ → A₁ → ℚ} (hσ₁ : IsBehavStrat σ₁) (σ₂ : I₂ → A₂ → ℚ) :
    ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ * efEval (pureToBehav π₁) σ₂ T = efEval σ₁ σ₂ T := by
  induction T generalizing h with
  | leaf u =>
    simp only [efEval, ← Finset.sum_mul, (prodDist_isMixed hσ₁).2, one_mul]
  | chance _ p _ next ih =>
    simp only [efEval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← ih ω (hpr ω), Finset.mul_sum]
    exact Finset.sum_congr rfl fun π₁ _ => by ring
  | p2 info next ih =>
    simp only [efEval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← ih b (hpr b), Finset.mul_sum]
    exact Finset.sum_congr rfl fun π₁ _ => by ring
  | p1 info next ih =>
    rcases hpr with ⟨_, _, hnext⟩
    have hstep : ∀ π₁ : I₁ → A₁,
        efEval (pureToBehav π₁) σ₂ (.p1 info next) =
          efEval (pureToBehav π₁) σ₂ (next (π₁ info)) := by
      intro π₁
      simp only [efEval, pureToBehav]
      have hsum :
          ∑ a : A₁, (if π₁ info = a then (1 : ℚ) else 0) * efEval (pureToBehav π₁) σ₂ (next a) =
          ∑ a : A₁, if a = π₁ info then efEval (pureToBehav π₁) σ₂ (next a) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = π₁ info <;> simp [ha, eq_comm]
      rw [hsum, Finset.sum_ite_eq' Finset.univ (π₁ info)]
      simp
    simp_rw [hstep]
    rw [sum_prodDist_at_coord hσ₁ info (fun a π₁ => efEval (pureToBehav π₁) σ₂ (next a))
      (fun π₁ a b => efEval_pure_update_eq (hnext a) π₁ σ₂ ⟨a, List.mem_cons_self⟩ b)]
    simp only [efEval]
    exact Finset.sum_congr rfl fun a _ => by rw [ih a (hnext a)]

/-- Behavioral strategy coinciding with `σ₁'` at `I*` and every infoset strictly below `I*`,
and coinciding with `σ₁` everywhere else! -/
private def trigStratA {I₁ A₁ : Type} [DecidableEq I₁]
    (hist₁ : I₁ → List (I₁ × A₁)) (IStar : I₁) (σ₁ σ₁' : I₁ → A₁ → ℚ) : I₁ → A₁ → ℚ :=
  fun info =>
    if info = IStar ∨ (hist₁ info).any (fun p => decide (p.1 = IStar)) then σ₁' info else σ₁ info

/-- Behavioral strategy coinciding with `σ₁` conditioned on `a ≠ a*` at `I*` (when `σ₁ I* a* < 1`),
and coinciding with `σ₁` everywhere else! -/
private def trigStratB {I₁ A₁ : Type} [DecidableEq I₁] [DecidableEq A₁]
    (IStar : I₁) (aStar : A₁) (σ₁ : I₁ → A₁ → ℚ) : I₁ → A₁ → ℚ :=
  fun info a =>
    if info = IStar then
      if σ₁ IStar aStar < 1 then
        if a = aStar then 0 else σ₁ IStar a / (1 - σ₁ IStar aStar)
      else σ₁ IStar a
    else σ₁ info a

private theorem trigStratA_isBehavStrat {I₁ A₁ : Type} [DecidableEq I₁] [Fintype A₁]
    (hist₁ : I₁ → List (I₁ × A₁)) (IStar : I₁) {σ₁ σ₁' : I₁ → A₁ → ℚ}
    (hσ₁ : IsBehavStrat σ₁) (hσ₁' : IsBehavStrat σ₁') :
    IsBehavStrat (trigStratA hist₁ IStar σ₁ σ₁') := by
  intro info
  unfold trigStratA
  split_ifs
  · exact hσ₁' info
  · exact hσ₁ info

private theorem trigStratB_isBehavStrat {I₁ A₁ : Type}
    [DecidableEq I₁] [DecidableEq A₁] [Fintype A₁]
    (IStar : I₁) (aStar : A₁) {σ₁ : I₁ → A₁ → ℚ} (hσ₁ : IsBehavStrat σ₁) :
    IsBehavStrat (trigStratB IStar aStar σ₁) := by
  intro info
  unfold trigStratB
  by_cases hI : info = IStar
  · subst hI
    by_cases hlt : σ₁ info aStar < 1
    · have hden : 0 < 1 - σ₁ info aStar := by linarith
      refine ⟨fun a => ?_, ?_⟩
      · simp only [↓reduceIte, hlt]
        split_ifs
        · exact le_rfl
        · exact div_nonneg ((hσ₁ info).1 a) hden.le
      · simp only [↓reduceIte, hlt]
        have hsum :
            ∑ a : A₁, (if a = aStar then (0 : ℚ) else σ₁ info a / (1 - σ₁ info aStar)) =
            (∑ a : A₁, if a = aStar then 0 else σ₁ info a) / (1 - σ₁ info aStar) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
        rw [hsum]
        have hcomp : (∑ a : A₁, if a = aStar then (0 : ℚ) else σ₁ info a) = 1 - σ₁ info aStar := by
          have h1 : (∑ a : A₁, σ₁ info a) =
              (∑ a : A₁, if a = aStar then σ₁ info a else 0) +
              (∑ a : A₁, if a = aStar then 0 else σ₁ info a) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          rw [(hσ₁ info).2, Finset.sum_ite_eq' Finset.univ aStar] at h1
          simp only [Finset.mem_univ, ↓reduceIte] at h1
          linarith
        rw [hcomp, div_self (ne_of_gt hden)]
    · simp only [↓reduceIte, hlt]
      exact hσ₁ info
  · simp only [hI, ↓reduceIte]
    exact hσ₁ info

/-- On any subtree where `I*` is already in `h`, `trigStratA` agrees identically with `σ₁'`. -/
private theorem efEval_trigStratA_below {I₁ I₂ A₁ A₂ : Type} [DecidableEq I₁]
    [Fintype A₁] [Fintype A₂]
    {hist₁ : I₁ → List (I₁ × A₁)} {h : List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ h T) (IStar : I₁) (σ₁ σ₁' : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (hvis : ∃ a, (IStar, a) ∈ h) :
    efEval (trigStratA hist₁ IStar σ₁ σ₁') σ₂ T = efEval σ₁' σ₂ T := by
  induction T generalizing h with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [efEval]; exact Finset.sum_congr rfl fun ω _ => by rw [ih ω (hpr ω) hvis]
  | p2 _ _ ih =>
    simp only [efEval]; exact Finset.sum_congr rfl fun b _ => by rw [ih b (hpr b) hvis]
  | p1 info next ih =>
    rcases hpr with ⟨hinfo, _, hnext⟩
    rcases hvis with ⟨a₀, ha₀⟩
    have hany : (hist₁ info).any (fun p => decide (p.1 = IStar)) = true := by
      rw [hinfo, List.any_eq_true]
      exact ⟨(IStar, a₀), ha₀, by simp⟩
    simp only [efEval, trigStratA, hany, or_true, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => by rw [ih a (hnext a) ⟨a₀, List.mem_cons_of_mem _ ha₀⟩]

/-- On any subtree where `I*` is already in `h`, `trigStratB` agrees identically with `σ₁`. -/
private theorem efEval_trigStratB_below {I₁ I₂ A₁ A₂ : Type} [DecidableEq I₁] [DecidableEq A₁]
    [Fintype A₁] [Fintype A₂]
    {hist₁ : I₁ → List (I₁ × A₁)} {h : List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ h T) (IStar : I₁) (aStar : A₁)
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (hvis : ∃ a, (IStar, a) ∈ h) :
    efEval (trigStratB IStar aStar σ₁) σ₂ T = efEval σ₁ σ₂ T := by
  induction T generalizing h with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [efEval]; exact Finset.sum_congr rfl fun ω _ => by rw [ih ω (hpr ω) hvis]
  | p2 _ _ ih =>
    simp only [efEval]; exact Finset.sum_congr rfl fun b _ => by rw [ih b (hpr b) hvis]
  | p1 info next ih =>
    rcases hpr with ⟨_, hno, hnext⟩
    rcases hvis with ⟨a₀, ha₀⟩
    have hne : info ≠ IStar := fun heq => hno (IStar, a₀) ha₀ heq.symm
    simp only [efEval, trigStratB, hne, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => by rw [ih a (hnext a) ⟨a₀, List.mem_cons_of_mem _ ha₀⟩]

/-- **Exact Trigger Convex Decomposition**: under Player-1 Perfect Recall, the expected payoff of
ANY von Stengel–Forges trigger deviation `(I*, a*, σ₁')` against a product distribution
`prodDist σ₁` equals the exact convex combination
`(σ₁ I* a*) * efEval (trigStratA ...) σ₂ T + (1 - σ₁ I* a*) * efEval (trigStratB ...) σ₂ T`! -/
private theorem sum_prodDist_efEvalTrig₁_eq {I₁ I₂ A₁ A₂ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype A₁] [DecidableEq A₁] [Fintype A₂]
    {hist₁ : I₁ → List (I₁ × A₁)} {h : List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ h T) (IStar : I₁)
    (hnot : ∀ p ∈ h, p.1 ≠ IStar)
    {σ₁ σ₁' : I₁ → A₁ → ℚ} (hσ₁ : IsBehavStrat σ₁) (σ₂ : I₂ → A₂ → ℚ) (aStar : A₁) :
    ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ * efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ T =
      σ₁ IStar aStar * efEval (trigStratA hist₁ IStar σ₁ σ₁') σ₂ T +
      (1 - σ₁ IStar aStar) * efEval (trigStratB IStar aStar σ₁) σ₂ T := by
  induction T generalizing h with
  | leaf u =>
    simp only [efEvalTrig₁, efEval, ← Finset.sum_mul, (prodDist_isMixed hσ₁).2, one_mul]
    ring
  | chance _ p _ next ih =>
    simp only [efEvalTrig₁, efEval, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hrec := ih ω (hpr ω) hnot
    calc ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ * (p ω * efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (next ω))
        = p ω * ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ * efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (next ω) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hrec]; ring
  | p2 info next ih =>
    simp only [efEvalTrig₁, efEval, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hrec := ih b (hpr b) hnot
    calc ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ *
            (σ₂ info b * efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (next b))
        = σ₂ info b *
            ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ * efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (next b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hrec]; ring
  | p1 info next ih =>
    rcases hpr with ⟨hinfo, _, hnext⟩
    by_cases hI : info = IStar
    · subst hI
      -- Split `∑ π₁` at coordinate `info = IStar`!
      let F : A₁ → (I₁ → A₁) → ℚ := fun a π₁ =>
        if a = aStar then efEval σ₁' σ₂ (.p1 info next)
        else efEval (pureToBehav π₁) σ₂ (next a)
      have hrew : ∀ π₁ : I₁ → A₁,
          efEvalTrig₁ info aStar σ₁' π₁ σ₂ (.p1 info next) = F (π₁ info) π₁ := by
        intro π₁
        simp only [efEvalTrig₁, true_and, F]
        split_ifs
        · rfl
        · exact efEvalTrig₁_eq_efEval_of_visited (hnext (π₁ info)) info aStar σ₁' π₁ σ₂
            ⟨π₁ info, List.mem_cons_self⟩
      simp_rw [hrew]
      have hind : ∀ (π₁ : I₁ → A₁) (a b : A₁), F a (Function.update π₁ info b) = F a π₁ := by
        intro π₁ a b
        dsimp only [F]
        split_ifs
        · rfl
        · exact efEval_pure_update_eq (hnext a) π₁ σ₂ ⟨a, List.mem_cons_self⟩ b
      rw [sum_prodDist_at_coord hσ₁ info F hind]
      have hevalA :
          efEval (trigStratA hist₁ info σ₁ σ₁') σ₂ (.p1 info next) =
            efEval σ₁' σ₂ (.p1 info next) := by
        simp only [efEval, trigStratA, true_or, ↓reduceIte]
        exact Finset.sum_congr rfl fun a _ => by
          rw [efEval_trigStratA_below (hnext a) info σ₁ σ₁' σ₂ ⟨a, List.mem_cons_self⟩]
      have hevalB :
          (1 - σ₁ info aStar) * efEval (trigStratB info aStar σ₁) σ₂ (.p1 info next) =
            ∑ a : A₁, if a = aStar then 0 else σ₁ info a * efEval σ₁ σ₂ (next a) := by
        simp only [efEval]
        have hbelow : ∀ a, efEval (trigStratB info aStar σ₁) σ₂ (next a) = efEval σ₁ σ₂ (next a) :=
          fun a => efEval_trigStratB_below (hnext a) info aStar σ₁ σ₂ ⟨a, List.mem_cons_self⟩
        simp_rw [hbelow]
        by_cases hlt : σ₁ info aStar < 1
        · have hden : 1 - σ₁ info aStar ≠ 0 := ne_of_gt (by linarith)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold trigStratB
          simp only [↓reduceIte, hlt]
          split_ifs
          · ring
          · field_simp [hden]
        · have h1 : σ₁ info aStar = 1 := le_antisymm ((hσ₁ info).le_one aStar) (not_lt.mp hlt)
          rw [h1, sub_self, zero_mul]
          symm
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with ha
          · rfl
          · have hzero : σ₁ info a = 0 := by
              have hsum := (hσ₁ info).2
              have hsplit : ∑ x : A₁, σ₁ info x =
                  σ₁ info aStar + ∑ x ∈ Finset.univ.erase aStar, σ₁ info x :=
                (Finset.add_sum_erase Finset.univ (σ₁ info) (Finset.mem_univ aStar)).symm
              rw [h1] at hsplit
              have herase0 : ∑ x ∈ Finset.univ.erase aStar, σ₁ info x = 0 := by linarith
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => (hσ₁ info).1 x)).mp herase0 a
                (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
            rw [hzero, zero_mul]
      rw [hevalA, hevalB]
      -- Match `∑ a, σ₁ info a * ∑ π₁, prodDist σ₁ π₁ * F a π₁` to the RHS!
      have hterm : ∀ a : A₁,
          σ₁ info a * ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ * F a π₁ =
          (if a = aStar then σ₁ info aStar * efEval σ₁' σ₂ (.p1 info next) else 0) +
          (if a = aStar then 0 else σ₁ info a * efEval σ₁ σ₂ (next a)) := by
        intro a
        dsimp only [F]
        split_ifs with ha
        · subst ha
          rw [← Finset.sum_mul, (prodDist_isMixed hσ₁).2, one_mul, add_zero]
        · rw [sum_prodDist_efEval_eq (hnext a) hσ₁ σ₂, zero_add]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq' Finset.univ aStar]
      simp
    · -- `info ≠ IStar`: both `trigStratA` and `trigStratB` agree with `σ₁` at `info`!
      have hrew : ∀ π₁ : I₁ → A₁,
          efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (.p1 info next) =
            efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (next (π₁ info)) := by
        intro π₁
        simp only [efEvalTrig₁, hI, false_and, ↓reduceIte]
      simp_rw [hrew]
      rw [sum_prodDist_at_coord hσ₁ info
        (fun a π₁ => efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ (next a))
        (fun π₁ a b => efEvalTrig₁_update_eq (hnext a) IStar aStar σ₁' π₁ σ₂
          ⟨a, List.mem_cons_self⟩ b)]
      have hany_false : (hist₁ info).any (fun p => decide (p.1 = IStar)) = false := by
        rw [hinfo, List.any_eq_false]
        intro p hp
        simp [hnot p hp]
      have hA : trigStratA hist₁ IStar σ₁ σ₁' info = σ₁ info := by
        unfold trigStratA; simp [hI, hany_false]
      have hB : trigStratB IStar aStar σ₁ info = σ₁ info := by
        funext a; unfold trigStratB; simp [hI]
      simp only [efEval, hA, hB, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hnot' : ∀ p ∈ (info, a) :: h, p.1 ≠ IStar := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hI
        · exact hnot p hp'
      rw [← Finset.mul_sum, ih a (hnext a) hnot']
      ring

/-- Marginalizing out the opponent's product distribution inside `efEvalTrig₁`. -/
private theorem sum_prodDist_efEvalTrig₁_opp_eq {I₁ I₂ A₁ A₂ : Type}
    [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    (IStar : I₁) (aStar : A₁) (σ₁' : I₁ → A₁ → ℚ) (π₁ : I₁ → A₁)
    {σ₂ : I₂ → A₂ → ℚ} (hσ₂ : IsBehavStrat σ₂)
    (T : EFTree I₁ I₂ A₁ A₂) (h : List (I₂ × A₂)) (hist : I₂ → List (I₂ × A₂))
    (hpr : HasPerfectRecall₁ hist h (efTreeSwap T)) :
    ∑ π₂ : I₂ → A₂, prodDist σ₂ π₂ * efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) T =
      efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ T := by
  induction T generalizing h with
  | leaf u =>
    simp only [efEvalTrig₁, ← Finset.sum_mul, (prodDist_isMixed hσ₂).2, one_mul]
  | chance _ p _ next ih =>
    simp only [efEvalTrig₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← ih ω h (hpr ω), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | p1 info next ih =>
    simp only [efEvalTrig₁]
    split_ifs
    · have heq : ∀ π₂, efEval σ₁' (pureToBehav π₂) (.p1 info next) =
          efEval (pureToBehav π₂) σ₁' (efTreeSwap (.p1 info next)) := fun π₂ =>
        (efEval_efTreeSwap σ₁' (pureToBehav π₂) (.p1 info next)).symm
      simp_rw [heq]
      rw [sum_prodDist_efEval_eq hpr hσ₂ σ₁', efEval_efTreeSwap]
    · exact ih (π₁ info) h (hpr (π₁ info))
  | p2 info next ih =>
    rcases hpr with ⟨_, _, hnext⟩
    have hstep : ∀ π₂ : I₂ → A₂,
        efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) (.p2 info next) =
          efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) (next (π₂ info)) := by
      intro π₂
      simp only [efEvalTrig₁]
      have hsum :
          ∑ b : A₂, pureToBehav π₂ info b *
              efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) (next b) =
          ∑ b : A₂, if b = π₂ info then
              efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) (next b) else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold pureToBehav
        by_cases hb : b = π₂ info <;> simp [hb, eq_comm]
      rw [hsum, Finset.sum_ite_eq' Finset.univ (π₂ info)]
      simp
    have hind : ∀ (π₂ : I₂ → A₂) (b b' : A₂),
        efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav (Function.update π₂ info b')) (next b) =
          efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) (next b) := by
      intro π₂ b b'
      have haux : ∀ (sub : EFTree I₁ I₂ A₁ A₂) (h' : List (I₂ × A₂)),
          HasPerfectRecall₁ hist h' (efTreeSwap sub) → (∃ x, (info, x) ∈ h') →
          efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav (Function.update π₂ info b')) sub =
            efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) sub := by
        intro sub
        induction sub with
        | leaf _ => intro _ _ _; rfl
        | chance _ _ _ _ ihs =>
          intro h' hprs hm
          simp only [efEvalTrig₁]
          exact Finset.sum_congr rfl fun ω _ => by rw [ihs ω h' (hprs ω) hm]
        | p1 info' next' ihs =>
          intro h' hprs hm
          simp only [efEvalTrig₁]
          split_ifs
          · rw [← efEval_efTreeSwap σ₁' (pureToBehav (Function.update π₂ info b')),
              ← efEval_efTreeSwap σ₁' (pureToBehav π₂)]
            exact efEval_pure_update_eq hprs π₂ σ₁' hm b'
          · exact ihs (π₁ info') h' (hprs (π₁ info')) hm
        | p2 info' next' ihs =>
          intro h' hprs hm
          rcases hprs with ⟨_, hno, hnext'⟩
          rcases hm with ⟨x₀, hx₀⟩
          have hne : info' ≠ info := fun heq => hno (info, x₀) hx₀ heq.symm
          simp only [efEvalTrig₁]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hupd :
              pureToBehav (Function.update π₂ info b') info' x = pureToBehav π₂ info' x := by
            unfold pureToBehav; rw [Function.update_of_ne hne]
          rw [hupd, ihs x ((info', x) :: h') (hnext' x) ⟨x₀, List.mem_cons_of_mem _ hx₀⟩]
      exact haux (next b) ((info, b) :: h) (hnext b) ⟨b, List.mem_cons_self⟩
    simp_rw [hstep]
    rw [sum_prodDist_at_coord hσ₂ info
      (fun b π₂ => efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) (next b)) hind]
    simp only [efEvalTrig₁]
    exact Finset.sum_congr rfl fun b _ => by rw [ih b ((info, b) :: h) (hnext b)]

/-- **Every General-Sum Product `ε`-EF-Nash Equilibrium is an `ε`-EFCE
(`efce_of_general_ef_nash`)** under Perfect Recall! -/
theorem efce_of_general_ef_nash {I₁ I₂ A₁ A₂ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {T₁ T₂ : EFTree I₁ I₂ A₁ A₂}
    (hpr₁₁ : PerfectRecall₁ T₁) (hpr₁₂ : PerfectRecall₂ T₁)
    (hpr₂₁ : PerfectRecall₁ T₂) (hpr₂₂ : PerfectRecall₂ T₂)
    {ε : ℚ} {σ₁ : I₁ → A₁ → ℚ} {σ₂ : I₂ → A₂ → ℚ}
    (hnash : IsEpsGeneralEFNash T₁ T₂ ε σ₁ σ₂) :
    IsEpsEFCE T₁ T₂ ε (prodJoint σ₁ σ₂) := by
  rcases hnash with ⟨hσ₁, hσ₂, hdev₁, hdev₂⟩
  obtain ⟨hist₁, hhist₁⟩ := hpr₁₁
  obtain ⟨hist₂, hhist₂⟩ := (perfectRecall₁_efTreeSwap_iff T₂).mpr hpr₂₂
  have hbase : ∀ (T : EFTree I₁ I₂ A₁ A₂), PerfectRecall₁ T → PerfectRecall₂ T →
      ∑ p : (I₁ → A₁) × (I₂ → A₂),
          prodJoint σ₁ σ₂ p * efEval (pureToBehav p.1) (pureToBehav p.2) T =
        efEval σ₁ σ₂ T := by
    intro T ⟨h1, hh1⟩ h2
    obtain ⟨h2', hh2'⟩ := (perfectRecall₁_efTreeSwap_iff T).mpr h2
    rw [Fintype.sum_prod_type]
    calc ∑ π₁ : I₁ → A₁, ∑ π₂ : I₂ → A₂,
            (prodDist σ₁ π₁ * prodDist σ₂ π₂) * efEval (pureToBehav π₁) (pureToBehav π₂) T
        = ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ *
            ∑ π₂ : I₂ → A₂, prodDist σ₂ π₂ *
              efEval (pureToBehav π₂) (pureToBehav π₁) (efTreeSwap T) := by
          refine Finset.sum_congr rfl fun π₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun π₂ _ => ?_
          rw [efEval_efTreeSwap]; ring
      _ = ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ * efEval (pureToBehav π₁) σ₂ T := by
          refine Finset.sum_congr rfl fun π₁ _ => ?_
          rw [sum_prodDist_efEval_eq hh2' hσ₂ (pureToBehav π₁), efEval_efTreeSwap]
      _ = efEval σ₁ σ₂ T := sum_prodDist_efEval_eq hh1 hσ₁ σ₂
  refine ⟨prodJoint_isMixed hσ₁ hσ₂, fun IStar aStar σ₁' hσ₁' => ?_,
    fun JStar bStar σ₂' hσ₂' => ?_⟩
  · rw [hbase T₁ ⟨hist₁, hhist₁⟩ hpr₁₂, Fintype.sum_prod_type]
    obtain ⟨hist₁₂, hhist₁₂⟩ := (perfectRecall₁_efTreeSwap_iff T₁).mpr hpr₁₂
    have hsum_eq :
        ∑ π₁ : I₁ → A₁, ∑ π₂ : I₂ → A₂,
            prodJoint σ₁ σ₂ (π₁, π₂) * efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) T₁ =
        σ₁ IStar aStar * efEval (trigStratA hist₁ IStar σ₁ σ₁') σ₂ T₁ +
        (1 - σ₁ IStar aStar) * efEval (trigStratB IStar aStar σ₁) σ₂ T₁ := by
      calc ∑ π₁ : I₁ → A₁, ∑ π₂ : I₂ → A₂,
              prodJoint σ₁ σ₂ (π₁, π₂) * efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) T₁
          = ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ *
              ∑ π₂ : I₂ → A₂, prodDist σ₂ π₂ *
                efEvalTrig₁ IStar aStar σ₁' π₁ (pureToBehav π₂) T₁ := by
            refine Finset.sum_congr rfl fun π₁ _ => ?_
            unfold prodJoint; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun π₂ _ => by ring
        _ = ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ * efEvalTrig₁ IStar aStar σ₁' π₁ σ₂ T₁ := by
            refine Finset.sum_congr rfl fun π₁ _ => ?_
            rw [sum_prodDist_efEvalTrig₁_opp_eq IStar aStar σ₁' π₁ hσ₂ T₁ [] hist₁₂ hhist₁₂]
        _ = _ := sum_prodDist_efEvalTrig₁_eq hhist₁ IStar (by simp) hσ₁ σ₂ aStar
    rw [hsum_eq]
    have hA := hdev₁ (trigStratA hist₁ IStar σ₁ σ₁') (trigStratA_isBehavStrat hist₁ IStar hσ₁ hσ₁')
    have hB := hdev₁ (trigStratB IStar aStar σ₁) (trigStratB_isBehavStrat IStar aStar hσ₁)
    have hp0 := (hσ₁ IStar).1 aStar
    have hp1 := (hσ₁ IStar).le_one aStar
    nlinarith
  · rw [hbase T₂ hpr₂₁ ((perfectRecall₁_efTreeSwap_iff T₂).mp ⟨hist₂, hhist₂⟩),
      Fintype.sum_prod_type, Finset.sum_comm]
    obtain ⟨hist₂₁, hhist₂₁⟩ := hpr₂₁
    have hpr_sw : HasPerfectRecall₁ hist₂₁ [] (efTreeSwap (efTreeSwap T₂)) := by
      rw [efTreeSwap_swap]; exact hhist₂₁
    have hsum_eq :
        ∑ π₂ : I₂ → A₂, ∑ π₁ : I₁ → A₁,
            prodJoint σ₁ σ₂ (π₁, π₂) *
              efEvalTrig₁ JStar bStar σ₂' π₂ (pureToBehav π₁) (efTreeSwap T₂) =
        σ₂ JStar bStar * efEval σ₁ (trigStratA hist₂ JStar σ₂ σ₂') T₂ +
        (1 - σ₂ JStar bStar) * efEval σ₁ (trigStratB JStar bStar σ₂) T₂ := by
      calc ∑ π₂ : I₂ → A₂, ∑ π₁ : I₁ → A₁,
              prodJoint σ₁ σ₂ (π₁, π₂) *
                efEvalTrig₁ JStar bStar σ₂' π₂ (pureToBehav π₁) (efTreeSwap T₂)
          = ∑ π₂ : I₂ → A₂, prodDist σ₂ π₂ *
              ∑ π₁ : I₁ → A₁, prodDist σ₁ π₁ *
                efEvalTrig₁ JStar bStar σ₂' π₂ (pureToBehav π₁) (efTreeSwap T₂) := by
            refine Finset.sum_congr rfl fun π₂ _ => ?_
            unfold prodJoint; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun π₁ _ => by ring
        _ = ∑ π₂ : I₂ → A₂, prodDist σ₂ π₂ *
              efEvalTrig₁ JStar bStar σ₂' π₂ σ₁ (efTreeSwap T₂) := by
            refine Finset.sum_congr rfl fun π₂ _ => ?_
            rw [sum_prodDist_efEvalTrig₁_opp_eq JStar bStar σ₂' π₂ hσ₁
              (efTreeSwap T₂) [] hist₂₁ hpr_sw]
        _ = σ₂ JStar bStar * efEval (trigStratA hist₂ JStar σ₂ σ₂') σ₁ (efTreeSwap T₂) +
            (1 - σ₂ JStar bStar) * efEval (trigStratB JStar bStar σ₂) σ₁ (efTreeSwap T₂) :=
            sum_prodDist_efEvalTrig₁_eq hhist₂ JStar (by simp) hσ₂ σ₁ bStar
        _ = _ := by rw [efEval_efTreeSwap, efEval_efTreeSwap]
    rw [hsum_eq]
    have hA := hdev₂ (trigStratA hist₂ JStar σ₂ σ₂') (trigStratA_isBehavStrat hist₂ JStar hσ₂ hσ₂')
    have hB := hdev₂ (trigStratB JStar bStar σ₂) (trigStratB_isBehavStrat JStar bStar hσ₂)
    have hp0 := (hσ₂ JStar).1 bStar
    have hp1 := (hσ₂ JStar).le_one bStar
    nlinarith

/-- **Every Zero-Sum Product `ε`-EF-Nash Equilibrium is an `ε`-EFCE (`efce_of_ef_nash`)**! -/
theorem efce_of_ef_nash {I₁ I₂ A₁ A₂ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    {T : EFTree I₁ I₂ A₁ A₂} (hpr₁ : PerfectRecall₁ T) (hpr₂ : PerfectRecall₂ T)
    {ε : ℚ} {σ₁ : I₁ → A₁ → ℚ} {σ₂ : I₂ → A₂ → ℚ}
    (hnash : IsEpsEFNash T ε σ₁ σ₂) :
    IsEpsEFCE T (efTreeNeg T) ε (prodJoint σ₁ σ₂) := by
  have hpr₁_neg : PerfectRecall₁ (efTreeNeg T) := by
    obtain ⟨hist₁, hh⟩ := hpr₁
    refine ⟨hist₁, ?_⟩
    have haux : ∀ (sub : EFTree I₁ I₂ A₁ A₂) (h : List (I₁ × A₁)),
        HasPerfectRecall₁ hist₁ h sub → HasPerfectRecall₁ hist₁ h (efTreeNeg sub) := by
      intro sub
      induction sub with
      | leaf _ => intro _ _; trivial
      | chance _ _ _ _ ih => intro h hp ω; exact ih ω h (hp ω)
      | p2 _ _ ih => intro h hp b; exact ih b h (hp b)
      | p1 info _ ih =>
        intro h ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun a => ih a ((info, a) :: h) (h3 a)⟩
    exact haux T [] hh
  have hpr₂_neg : PerfectRecall₂ (efTreeNeg T) := by
    rw [← perfectRecall₁_efTreeSwap_iff, efTreeSwap_efTreeNeg_eq_flip]
    exact hpr₂
  exact efce_of_general_ef_nash hpr₁ hpr₂ hpr₁_neg hpr₂_neg
    ((isEpsEFNash_iff_general T ε σ₁ σ₂).mp hnash)

/-- **Computable CFR ⟹ Rational `ε`-EFCE (`efce_of_cfr`)**:
Directly composes `ExtensiveCFR.cfr_converges_to_eps_nash_rat` with `efce_of_ef_nash`! -/
theorem efce_of_cfr {I₁ I₂ A₁ A₂ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype A₁] [Nonempty A₁] [DecidableEq A₁] [Fintype A₂] [Nonempty A₂] [DecidableEq A₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (hpr₁ : PerfectRecall₁ tree) (hpr₂ : PerfectRecall₂ tree)
    {ε : ℚ} (hε : 0 < ε) {T : ℕ} (hT : cfrHorizon tree ε ≤ T) :
    IsEpsEFCE tree (efTreeNeg tree) ε (prodJoint (cfrAvgStrat₁ tree T) (cfrAvgStrat₂ tree T)) :=
  efce_of_ef_nash hpr₁ hpr₂ (cfr_converges_to_eps_nash_rat tree hpr₁ hpr₂ hε hT)

/-- Embed a normal-form bimatrix game `G : BimatrixGame A B` as a 2-player imperfect-information
extensive-form game `(bimatrixEFTree₁ G, bimatrixEFTree₂ G)` (`I₁ = Unit, I₂ = Unit`). -/
def bimatrixEFTree₁ {A B : Type} (G : BimatrixGame A B) : EFTree Unit Unit A B :=
  .p1 () fun a => .p2 () fun b => .leaf (G.u₁ a b)

def bimatrixEFTree₂ {A B : Type} (G : BimatrixGame A B) : EFTree Unit Unit A B :=
  .p1 () fun a => .p2 () fun b => .leaf (G.u₂ a b)

/-- **Bridge from `ComputableAumann.IsEpsAumannCE` to `IsEpsEFCE` (`efce_of_aumannCE`)**:
Every Aumann swap-map `ε`-Correlated Equilibrium `μ` of a finite bimatrix game `G` (including
those computed by `ComputableAumann.bmSelfPlay_exists_eps_aumannCE`!) lifts directly to an
`ε`-EFCE of the imperfect-information extensive-form tree
`(bimatrixEFTree₁ G, bimatrixEFTree₂ G)`! -/
theorem efce_of_aumannCE {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : BimatrixGame A B) {μ : A × B → ℚ} {ε : ℚ} (hce : IsEpsAumannCE G μ ε) :
    IsEpsEFCE (bimatrixEFTree₁ G) (bimatrixEFTree₂ G) ε
      (fun p : (Unit → A) × (Unit → B) => μ (p.1 (), p.2 ())) := by
  let e : ((Unit → A) × (Unit → B)) ≃ (A × B) :=
    { toFun := fun p => (p.1 (), p.2 ())
      invFun := fun q => (fun _ => q.1, fun _ => q.2)
      left_inv := fun p => by cases p; ext <;> rfl
      right_inv := fun q => by cases q; rfl }
  have hmix : IsMixed (fun p : (Unit → A) × (Unit → B) => μ (p.1 (), p.2 ())) := by
    refine ⟨fun p => hce.1.1 (p.1 (), p.2 ()), ?_⟩
    have hsum := Equiv.sum_comp e μ
    simpa [e] using hsum.trans hce.1.2
  have hpure₁ : ∀ (π₁ : Unit → A) (π₂ : Unit → B),
      efEval (pureToBehav π₁) (pureToBehav π₂) (bimatrixEFTree₁ G) = G.u₁ (π₁ ()) (π₂ ()) := by
    intro π₁ π₂
    simp only [bimatrixEFTree₁, efEval, pureToBehav]
    have h1 : ∀ a : A,
        ∑ b : B, (if π₂ () = b then (1 : ℚ) else 0) * G.u₁ a b = G.u₁ a (π₂ ()) := by
      intro a
      have hr : (∑ b : B, (if π₂ () = b then (1 : ℚ) else 0) * G.u₁ a b) =
          ∑ b : B, if b = π₂ () then G.u₁ a b else 0 :=
        Finset.sum_congr rfl fun b _ => by by_cases hb : b = π₂ () <;> simp [hb, eq_comm]
      rw [hr, Finset.sum_ite_eq' Finset.univ (π₂ ())]; simp
    simp_rw [h1]
    have hr : (∑ a : A, (if π₁ () = a then (1 : ℚ) else 0) * G.u₁ a (π₂ ())) =
        ∑ a : A, if a = π₁ () then G.u₁ a (π₂ ()) else 0 :=
      Finset.sum_congr rfl fun a _ => by by_cases ha : a = π₁ () <;> simp [ha, eq_comm]
    rw [hr, Finset.sum_ite_eq' Finset.univ (π₁ ())]; simp
  have hpure₂ : ∀ (π₁ : Unit → A) (π₂ : Unit → B),
      efEval (pureToBehav π₁) (pureToBehav π₂) (bimatrixEFTree₂ G) = G.u₂ (π₁ ()) (π₂ ()) := by
    intro π₁ π₂
    simp only [bimatrixEFTree₂, efEval, pureToBehav]
    have h1 : ∀ a : A,
        ∑ b : B, (if π₂ () = b then (1 : ℚ) else 0) * G.u₂ a b = G.u₂ a (π₂ ()) := by
      intro a
      have hr : (∑ b : B, (if π₂ () = b then (1 : ℚ) else 0) * G.u₂ a b) =
          ∑ b : B, if b = π₂ () then G.u₂ a b else 0 :=
        Finset.sum_congr rfl fun b _ => by by_cases hb : b = π₂ () <;> simp [hb, eq_comm]
      rw [hr, Finset.sum_ite_eq' Finset.univ (π₂ ())]; simp
    simp_rw [h1]
    have hr : (∑ a : A, (if π₁ () = a then (1 : ℚ) else 0) * G.u₂ a (π₂ ())) =
        ∑ a : A, if a = π₁ () then G.u₂ a (π₂ ()) else 0 :=
      Finset.sum_congr rfl fun a _ => by by_cases ha : a = π₁ () <;> simp [ha, eq_comm]
    rw [hr, Finset.sum_ite_eq' Finset.univ (π₁ ())]; simp
  refine ⟨hmix, fun IStar aStar σ₁' hσ₁' => ?_, fun JStar bStar σ₂' hσ₂' => ?_⟩
  · cases IStar
    have htrig : ∀ (π₁ : Unit → A) (π₂ : Unit → B),
        efEvalTrig₁ () aStar σ₁' π₁ (pureToBehav π₂) (bimatrixEFTree₁ G) =
          if π₁ () = aStar then ∑ a' : A, σ₁' () a' * G.u₁ a' (π₂ ())
          else G.u₁ (π₁ ()) (π₂ ()) := by
      intro π₁ π₂
      simp only [bimatrixEFTree₁, efEvalTrig₁, true_and]
      have hinner : ∀ a : A,
          ∑ b : B, pureToBehav π₂ () b * G.u₁ a b = G.u₁ a (π₂ ()) := by
        intro a
        unfold pureToBehav
        have hr : (∑ b : B, (if π₂ () = b then (1 : ℚ) else 0) * G.u₁ a b) =
            ∑ b : B, if b = π₂ () then G.u₁ a b else 0 :=
          Finset.sum_congr rfl fun b _ => by by_cases hb : b = π₂ () <;> simp [hb, eq_comm]
        rw [hr, Finset.sum_ite_eq' Finset.univ (π₂ ())]; simp
      split_ifs
      · simp only [efEval]; exact Finset.sum_congr rfl fun a' _ => by rw [hinner a']
      · exact hinner (π₁ ())
    simp_rw [htrig, hpure₁]
    have hlhs := Equiv.sum_comp e (fun q : A × B =>
      μ q * (if q.1 = aStar then ∑ a' : A, σ₁' () a' * G.u₁ a' q.2 else G.u₁ q.1 q.2))
    have hrhs := Equiv.sum_comp e (fun q : A × B => μ q * G.u₁ q.1 q.2)
    have hgoal :
        (∑ p : (Unit → A) × (Unit → B),
          μ (e p) * (if (e p).1 = aStar then ∑ a' : A, σ₁' () a' * G.u₁ a' (e p).2
            else G.u₁ (e p).1 (e p).2)) ≤
        (∑ p : (Unit → A) × (Unit → B), μ (e p) * G.u₁ (e p).1 (e p).2) + ε ↔
        (∑ p : (Unit → A) × (Unit → B),
          μ (p.1 (), p.2 ()) * (if p.1 () = aStar then ∑ a' : A, σ₁' () a' * G.u₁ a' (p.2 ())
            else G.u₁ (p.1 ()) (p.2 ()))) ≤
        (∑ p : (Unit → A) × (Unit → B), μ (p.1 (), p.2 ()) * G.u₁ (p.1 ()) (p.2 ())) + ε :=
      Iff.rfl
    rw [← hgoal, hlhs, hrhs]
    -- Convex combination over `a' : A` of single-action swap deviations
    have hconvex :
        ∑ q : A × B,
          μ q * (if q.1 = aStar then ∑ a' : A, σ₁' () a' * G.u₁ a' q.2 else G.u₁ q.1 q.2) =
        ∑ a' : A, σ₁' () a' * ∑ q : A × B, μ q * G.u₁ (if q.1 = aStar then a' else q.1) q.2 := by
      have h1 : ∀ q : A × B,
          μ q * (if q.1 = aStar then ∑ a' : A, σ₁' () a' * G.u₁ a' q.2 else G.u₁ q.1 q.2) =
          ∑ a' : A, σ₁' () a' * (μ q * G.u₁ (if q.1 = aStar then a' else q.1) q.2) := by
        intro q
        split_ifs with hq
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a' _ => by ring
        · rw [← Finset.sum_mul, (hσ₁' ()).2, one_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' _ => (Finset.mul_sum ..).symm
    rw [hconvex]
    calc ∑ a' : A, σ₁' () a' * ∑ q : A × B, μ q * G.u₁ (if q.1 = aStar then a' else q.1) q.2
        ≤ ∑ a' : A, σ₁' () a' * ((∑ q : A × B, μ q * G.u₁ q.1 q.2) + ε) := by
          refine Finset.sum_le_sum fun a' _ => mul_le_mul_of_nonneg_left ?_ ((hσ₁' ()).1 a')
          have hdev := hce.2.1 (fun a => if a = aStar then a' else a)
          simpa [Fintype.sum_prod_type] using hdev
      _ = (∑ a' : A, σ₁' () a') * ((∑ q : A × B, μ q * G.u₁ q.1 q.2) + ε) :=
          (Finset.sum_mul ..).symm
      _ = (∑ q : A × B, μ q * G.u₁ q.1 q.2) + ε := by rw [(hσ₁' ()).2, one_mul]
  · cases JStar
    have htrig : ∀ (π₁ : Unit → A) (π₂ : Unit → B),
        efEvalTrig₁ () bStar σ₂' π₂ (pureToBehav π₁) (efTreeSwap (bimatrixEFTree₂ G)) =
          if π₂ () = bStar then ∑ b' : B, σ₂' () b' * G.u₂ (π₁ ()) b'
          else G.u₂ (π₁ ()) (π₂ ()) := by
      intro π₁ π₂
      simp only [bimatrixEFTree₂, efTreeSwap, efEvalTrig₁, pureToBehav]
      have houter :
          ∑ a : A, (if π₁ () = a then (1 : ℚ) else 0) *
              (if π₂ () = bStar then efEval σ₂' (pureToBehav π₁) (.p1 () fun b => .leaf (G.u₂ a b))
               else G.u₂ a (π₂ ())) =
          if π₂ () = bStar then
            efEval σ₂' (pureToBehav π₁) (.p1 () fun b => .leaf (G.u₂ (π₁ ()) b))
          else G.u₂ (π₁ ()) (π₂ ()) := by
        have hr :
            (∑ a : A, (if π₁ () = a then (1 : ℚ) else 0) *
              (if π₂ () = bStar then efEval σ₂' (pureToBehav π₁) (.p1 () fun b => .leaf (G.u₂ a b))
               else G.u₂ a (π₂ ()))) =
            ∑ a : A, if a = π₁ () then
              (if π₂ () = bStar then efEval σ₂' (pureToBehav π₁) (.p1 () fun b => .leaf (G.u₂ a b))
               else G.u₂ a (π₂ ())) else 0 :=
          Finset.sum_congr rfl fun a _ => by by_cases ha : a = π₁ () <;> simp [ha, eq_comm]
        rw [hr, Finset.sum_ite_eq' Finset.univ (π₁ ())]; simp
      simp only [true_and] at houter ⊢
      rw [houter]
      split_ifs <;> simp [efEval]
    simp_rw [htrig, hpure₂]
    have hlhs := Equiv.sum_comp e (fun q : A × B =>
      μ q * (if q.2 = bStar then ∑ b' : B, σ₂' () b' * G.u₂ q.1 b' else G.u₂ q.1 q.2))
    have hrhs := Equiv.sum_comp e (fun q : A × B => μ q * G.u₂ q.1 q.2)
    have hgoal :
        (∑ p : (Unit → A) × (Unit → B),
          μ (e p) * (if (e p).2 = bStar then ∑ b' : B, σ₂' () b' * G.u₂ (e p).1 b'
            else G.u₂ (e p).1 (e p).2)) ≤
        (∑ p : (Unit → A) × (Unit → B), μ (e p) * G.u₂ (e p).1 (e p).2) + ε ↔
        (∑ p : (Unit → A) × (Unit → B),
          μ (p.1 (), p.2 ()) * (if p.2 () = bStar then ∑ b' : B, σ₂' () b' * G.u₂ (p.1 ()) b'
            else G.u₂ (p.1 ()) (p.2 ()))) ≤
        (∑ p : (Unit → A) × (Unit → B), μ (p.1 (), p.2 ()) * G.u₂ (p.1 ()) (p.2 ())) + ε :=
      Iff.rfl
    rw [← hgoal, hlhs, hrhs]
    have hconvex :
        ∑ q : A × B,
          μ q * (if q.2 = bStar then ∑ b' : B, σ₂' () b' * G.u₂ q.1 b' else G.u₂ q.1 q.2) =
        ∑ b' : B, σ₂' () b' * ∑ q : A × B, μ q * G.u₂ q.1 (if q.2 = bStar then b' else q.2) := by
      have h1 : ∀ q : A × B,
          μ q * (if q.2 = bStar then ∑ b' : B, σ₂' () b' * G.u₂ q.1 b' else G.u₂ q.1 q.2) =
          ∑ b' : B, σ₂' () b' * (μ q * G.u₂ q.1 (if q.2 = bStar then b' else q.2)) := by
        intro q
        split_ifs with hq
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b' _ => by ring
        · rw [← Finset.sum_mul, (hσ₂' ()).2, one_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b' _ => (Finset.mul_sum ..).symm
    rw [hconvex]
    calc ∑ b' : B, σ₂' () b' * ∑ q : A × B, μ q * G.u₂ q.1 (if q.2 = bStar then b' else q.2)
        ≤ ∑ b' : B, σ₂' () b' * ((∑ q : A × B, μ q * G.u₂ q.1 q.2) + ε) := by
          refine Finset.sum_le_sum fun b' _ => mul_le_mul_of_nonneg_left ?_ ((hσ₂' ()).1 b')
          have hdev := hce.2.2 (fun b => if b = bStar then b' else b)
          simpa [Fintype.sum_prod_type] using hdev
      _ = (∑ b' : B, σ₂' () b') * ((∑ q : A × B, μ q * G.u₂ q.1 q.2) + ε) :=
          (Finset.sum_mul ..).symm
      _ = (∑ q : A × B, μ q * G.u₂ q.1 q.2) + ε := by rw [(hσ₂' ()).2, one_mul]

/-! ### Kernel-Verified Benchmark: `0`-EFCE Strictly Beats Every `0`-EF-Nash! -/

section ChickenEFCEBenchmark

/-- Classic 2×2 Chicken / Hawk-Dove bimatrix game (`true = Dare`, `false = Swerve`):
`(Swerve, Swerve) = (6, 6)`, `(Dare, Swerve) = (7, 2)`, `(Swerve, Dare) = (2, 7)`,
`(Dare, Dare) = (0, 0)`. -/
def chickenGame : BimatrixGame Bool Bool where
  u₁ a b := if a then (if b then 0 else 7) else (if b then 2 else 6)
  u₂ a b := if a then (if b then 0 else 2) else (if b then 7 else 6)

/-- Imperfect-information extensive-form Chicken payoff trees (Player 1 moves at `I₁ = Unit`,
then Player 2 moves at `I₂ = Unit` without observing Player 1's action). -/
def chickenT₁ : EFTree Unit Unit Bool Bool := bimatrixEFTree₁ chickenGame
def chickenT₂ : EFTree Unit Unit Bool Bool := bimatrixEFTree₂ chickenGame

/-- Exact rational `0`-Aumann CE on Chicken: `1/3` each on `(Swerve, Swerve)`, `(Dare, Swerve)`,
`(Swerve, Dare)`, and `0` on `(Dare, Dare)`. -/
def chickenCE : Bool × Bool → ℚ
  | (true, true) => 0
  | (true, false) => 1 / 3
  | (false, true) => 1 / 3
  | (false, false) => 1 / 3

/-- Lifted `0`-EFCE distribution on pure strategy profiles `(Unit → Bool) × (Unit → Bool)`. -/
def chickenEFCE (p : (Unit → Bool) × (Unit → Bool)) : ℚ :=
  chickenCE (p.1 (), p.2 ())

theorem chickenCE_isZeroAumannCE : IsEpsAumannCE chickenGame chickenCE 0 := by
  have hmix : IsMixed chickenCE := by
    refine ⟨fun p => by rcases p with ⟨a, b⟩; cases a <;> cases b <;> norm_num [chickenCE], ?_⟩
    simp [Fintype.sum_prod_type, chickenCE]
    norm_num
  refine ⟨hmix, fun φ => ?_, fun ψ => ?_⟩
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hbase : ∑ a : Bool, ∑ b : Bool, chickenCE (a, b) * chickenGame.u₁ a b = 5 := by
      simp [chickenCE, chickenGame]; norm_num
    rw [hbase, add_zero]
    cases hT : φ true <;> cases hF : φ false <;>
      simp [chickenCE, chickenGame, hT, hF] <;> norm_num
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hbase : ∑ a : Bool, ∑ b : Bool, chickenCE (a, b) * chickenGame.u₂ a b = 5 := by
      simp [chickenCE, chickenGame]; norm_num
    rw [hbase, add_zero]
    cases hT : ψ true <;> cases hF : ψ false <;>
      simp [chickenCE, chickenGame, hT, hF] <;> norm_num

/-- **FLAGSHIP EFCE SEPARATION BENCHMARK (`efce_strictly_beats_ef_nash_benchmark`)**:
In the imperfect-information extensive-form Chicken game `(chickenT₁, chickenT₂)`:
1. `chickenEFCE` is a kernel-verified exact **`0`-EFCE**
   (`IsEpsEFCE chickenT₁ chickenT₂ 0 chickenEFCE`);
2. Under `chickenEFCE`, BOTH players achieve expected payoff `5`, for total social welfare **`10`**;
3. **EVERY** `0`-EF-Nash equilibrium `(σ₁, σ₂)` of `(chickenT₁, chickenT₂)` has total social
   welfare `efEval σ₁ σ₂ chickenT₁ + efEval σ₁ σ₂ chickenT₂ ≤ 28 / 3 < 10`! -/
theorem efce_strictly_beats_ef_nash_benchmark :
    IsEpsEFCE chickenT₁ chickenT₂ 0 chickenEFCE ∧
    (∑ p : (Unit → Bool) × (Unit → Bool),
      chickenEFCE p * efEval (pureToBehav p.1) (pureToBehav p.2) chickenT₁) = 5 ∧
    (∑ p : (Unit → Bool) × (Unit → Bool),
      chickenEFCE p * efEval (pureToBehav p.1) (pureToBehav p.2) chickenT₂) = 5 ∧
    (∀ σ₁ σ₂ : Unit → Bool → ℚ,
      IsEpsGeneralEFNash chickenT₁ chickenT₂ 0 σ₁ σ₂ →
      efEval σ₁ σ₂ chickenT₁ + efEval σ₁ σ₂ chickenT₂ ≤ 28 / 3) ∧
    (28 / 3 : ℚ) < 10 := by
  have hef : IsEpsEFCE chickenT₁ chickenT₂ 0 chickenEFCE :=
    efce_of_aumannCE chickenGame chickenCE_isZeroAumannCE
  let e : ((Unit → Bool) × (Unit → Bool)) ≃ (Bool × Bool) :=
    { toFun := fun p => (p.1 (), p.2 ())
      invFun := fun q => (fun _ => q.1, fun _ => q.2)
      left_inv := fun p => by cases p; ext <;> rfl
      right_inv := fun q => by cases q; rfl }
  have hu₁ :
      (∑ p : (Unit → Bool) × (Unit → Bool),
        chickenEFCE p * efEval (pureToBehav p.1) (pureToBehav p.2) chickenT₁) = 5 := by
    have heq : ∀ p : (Unit → Bool) × (Unit → Bool),
        chickenEFCE p * efEval (pureToBehav p.1) (pureToBehav p.2) chickenT₁ =
          chickenCE (e p) * chickenGame.u₁ (e p).1 (e p).2 := by
      intro p
      rcases p with ⟨π₁, π₂⟩
      cases h1 : π₁ () <;> cases h2 : π₂ () <;>
        simp [e, chickenEFCE, chickenCE, chickenT₁, bimatrixEFTree₁, chickenGame, efEval,
          pureToBehav, h1, h2]
    simp_rw [heq]
    rw [Equiv.sum_comp e (fun q : Bool × Bool => chickenCE q * chickenGame.u₁ q.1 q.2)]
    simp [Fintype.sum_prod_type, chickenCE, chickenGame]
    norm_num
  have hu₂ :
      (∑ p : (Unit → Bool) × (Unit → Bool),
        chickenEFCE p * efEval (pureToBehav p.1) (pureToBehav p.2) chickenT₂) = 5 := by
    have heq : ∀ p : (Unit → Bool) × (Unit → Bool),
        chickenEFCE p * efEval (pureToBehav p.1) (pureToBehav p.2) chickenT₂ =
          chickenCE (e p) * chickenGame.u₂ (e p).1 (e p).2 := by
      intro p
      rcases p with ⟨π₁, π₂⟩
      cases h1 : π₁ () <;> cases h2 : π₂ () <;>
        simp [e, chickenEFCE, chickenCE, chickenT₂, bimatrixEFTree₂, chickenGame, efEval,
          pureToBehav, h1, h2]
    simp_rw [heq]
    rw [Equiv.sum_comp e (fun q : Bool × Bool => chickenCE q * chickenGame.u₂ q.1 q.2)]
    simp [Fintype.sum_prod_type, chickenCE, chickenGame]
    norm_num
  refine ⟨hef, hu₁, hu₂, fun σ₁ σ₂ hnash => ?_, by norm_num⟩
  rcases hnash with ⟨hσ₁, hσ₂, hdev₁, hdev₂⟩
  set p := σ₁ () true
  set q := σ₂ () true
  have hp0 : 0 ≤ p := (hσ₁ ()).1 true
  have hp1 : p ≤ 1 := (hσ₁ ()).le_one true
  have hpf : σ₁ () false = 1 - p := by
    have hs := (hσ₁ ()).2; simp only [Fintype.sum_bool] at hs; linarith
  have hq0 : 0 ≤ q := (hσ₂ ()).1 true
  have hq1 : q ≤ 1 := (hσ₂ ()).le_one true
  have hqf : σ₂ () false = 1 - q := by
    have hs := (hσ₂ ()).2; simp only [Fintype.sum_bool] at hs; linarith
  have he1 : efEval σ₁ σ₂ chickenT₁ = 6 + p - 4 * q - 3 * p * q := by
    simp [chickenT₁, bimatrixEFTree₁, chickenGame, efEval, hpf, hqf, p, q]
    ring
  have he2 : efEval σ₁ σ₂ chickenT₂ = 6 + q - 4 * p - 3 * p * q := by
    simp [chickenT₂, bimatrixEFTree₂, chickenGame, efEval, hpf, hqf, p, q]
    ring
  -- Check deviations to pure Dare and pure Swerve
  let pureT : Unit → Bool → ℚ := fun _ b => if b then 1 else 0
  let pureF : Unit → Bool → ℚ := fun _ b => if b then 0 else 1
  have hpT : IsBehavStrat pureT :=
    fun _ => ⟨fun b => by cases b <;> norm_num [pureT], by simp [pureT]⟩
  have hpF : IsBehavStrat pureF :=
    fun _ => ⟨fun b => by cases b <;> norm_num [pureF], by simp [pureF]⟩
  have h1T : 7 * (1 - q) ≤ 6 + p - 4 * q - 3 * p * q := by
    have h := hdev₁ pureT hpT
    rw [he1, add_zero] at h
    have hv : efEval pureT σ₂ chickenT₁ = 7 * (1 - q) := by
      simp [chickenT₁, bimatrixEFTree₁, chickenGame, efEval, pureT, hqf]; ring
    linarith
  have h1F : 2 * q + 6 * (1 - q) ≤ 6 + p - 4 * q - 3 * p * q := by
    have h := hdev₁ pureF hpF
    rw [he1, add_zero] at h
    have hv : efEval pureF σ₂ chickenT₁ = 2 * q + 6 * (1 - q) := by
      simp [chickenT₁, bimatrixEFTree₁, chickenGame, efEval, pureF, hqf, q]; ring
    linarith
  have h2T : 7 * (1 - p) ≤ 6 + q - 4 * p - 3 * p * q := by
    have h := hdev₂ pureT hpT
    rw [he2, add_zero] at h
    have hv : efEval σ₁ pureT chickenT₂ = 7 * (1 - p) := by
      simp [chickenT₂, bimatrixEFTree₂, chickenGame, efEval, pureT, hpf]; ring
    linarith
  have h2F : 2 * p + 6 * (1 - p) ≤ 6 + q - 4 * p - 3 * p * q := by
    have h := hdev₂ pureF hpF
    rw [he2, add_zero] at h
    have hv : efEval σ₁ pureF chickenT₂ = 2 * p + 6 * (1 - p) := by
      simp [chickenT₂, bimatrixEFTree₂, chickenGame, efEval, pureF, hpf, p]; ring
    linarith
  rw [he1, he2]
  rcases lt_trichotomy q (1 / 3) with hqlt | hqeq | hqgt
  · have hp_eq : p = 1 := by nlinarith
    have hq_eq : q = 0 := by rw [hp_eq] at h2F; nlinarith
    rw [hp_eq, hq_eq]; norm_num
  · have hp_eq : p = 1 / 3 := by rw [hqeq] at h2T h2F; nlinarith
    rw [hp_eq, hqeq]; norm_num
  · have hp_eq : p = 0 := by nlinarith
    have hq_eq : q = 1 := by rw [hp_eq] at h2T; nlinarith
    rw [hp_eq, hq_eq]; norm_num

end ChickenEFCEBenchmark

end ExtensiveFormCorrelatedEquilibrium

end Rati.LogicalInduction.LogicalOmniprediction
