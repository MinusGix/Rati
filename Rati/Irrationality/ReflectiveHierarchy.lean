/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Noticing
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Arbitrary-Depth Reflective Hierarchies, Stabilization and Cycles, and Post-Hoc Rationalization

Extends the two-level (System-1 / System-2) self-noticing model of `Rati.Irrationality.Noticing`
along three axes:

## Main definitions & results

1. **§1 Arbitrary-Depth Contractive Reflective Tower (`ℝ`-free finite bounds + `ℝ` Cauchy limit)**:
   * `IsReflectivelyContractive`: eventual geometric contraction `|L (k + 2) a - L (k + 1) a| ≤
     ρ * |L (k + 1) a - L k a|` for `k ≥ k₀`, allowing an arbitrarily large initial akrasia jump
     `|L 1 a - L 0 a|` whenever `k₀ ≥ 1` (`isReflectivelyContractive_of_eq_ge`).
   * `reflective_step_bound` (`ℝ`-free): geometric step decay
     `|L (k + 1) a - L k a| ≤ ρ ^ (k - k₀) * |L (k₀ + 1) a - L k₀ a|` for all `k ≥ k₀`.
   * `reflective_telescoping_bound` (`ℝ`-free): finite-horizon telescoping bound
     `|L m a - L k a| ≤ (ρ ^ (k - k₀) / (1 - ρ)) * |L (k₀ + 1) a - L k₀ a|` for `k₀ ≤ k ≤ m`.
   * `reflective_limit_exists` (`R := ℝ`): completeness of `ℝ` + `cauchySeq_of_le_geometric`
     yields a unique limiting reflective valuation `L_inf : A → ℝ` with explicit geometric tail
     bound for all `k ≥ k₀`.
   * `reflective_argmax_stabilizes` (`R := ℝ`, plus `ℝ`-free `reflective_argmax_of_tail_bound`):
     if `L_inf` has a unique strict optimum `a_star` with gap `Δ > 0`, there is a finite reflective
     depth `K` beyond which EVERY higher layer `k ≥ K` strictly ranks `a_star` above every `a ≠
     a_star` (and achieves `finMax (L k) = L k a_star`).
2. **§2 Structural Stabilization (Finite-Rule / Idempotent Reflection, `ℝ`-free)**:
   * `StabilizesAt`: `∀ x, R_op^[K + 1] x = R_op^[K] x`.
   * `stabilizesAt_eq_of_ge`: stabilization at `K` implies `R_op^[k] x = R_op^[K] x` for all
     `k ≥ K` (and `stabilizesAt_isReflectivelyContractive_zero` connects §2 to §1 at `ρ = 0`).
   * `idempotent_stabilizes_at_one`: every idempotent reflection operator stabilizes at `K = 1`.
   * A finite rule set alone can cycle (`one_rule_cycles`). The next example assumes clean values.
   * `DecoyFrameState`, `decoyReflectOp`, `decoyInitState`, and
     `decoy_hierarchy_stabilizes_at_two`: concrete 3-layer finite-rule witness where `L 0` suffers
     decoy-induced preference reversal (`≠ L 1`), `L 1` prunes the decoy and partially de-anchors
     (`≠ L 2`), and `L 2` enforces framing invariance so `L k = L 2` identically for all `k ≥ 2`
     (with `StabilizesAt decoyReflectOp 2` and `¬ StabilizesAt decoyReflectOp 1`).
3. **§3 Noisy / Post-Hoc Rationalizing `L₁` vs. De-Anchored / `L₂` Mirroring (`ℝ`-free)**:
   * The two distributions use the same noisy endorsement model. A smaller error rate
     requires information beyond the first answer (`cleaner_channel_requires_information`).
     `repeat_endorsement` supplies a second conditionally independent answer.
   * `rationalizing_L1_degrades_single_mirroring`: for `0 < r < 1`, confronted `L₁` mirroring
     achieves `10 - 6 * r < 10` on `θ = false` (still strictly beating silent inaction `4`),
     `10` on `θ = true`, and uniform-prior welfare `10 - 3 * r` (strictly decreasing in `r`).
   * `meta_L2_strictly_beats_rationalizing_L1`: whenever `0 ≤ r₂ < r₁ ≤ 1`, `L₂` / de-anchored
     mirroring strictly beats rationalizing `L₁` on `θ = false` (`10 - 6 * r₁ < 10 - 6 * r₂`),
     ties at `10` on `θ = true` (non-paternalistic safe improvement across all `θ ∈ Bool`),
     strictly raises uniform welfare, and recovers exact `10` for both `θ` at `r₂ = 0`.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ## §1 Arbitrary-Depth Contractive Reflective Tower -/

section ContractiveTower

/-- Eventual geometric contractivity of an arbitrary-depth reflective preference hierarchy
`L : ℕ → A → R` from depth `k₀` onward with contraction factor `ρ`:
`|L (k + 2) a - L (k + 1) a| ≤ ρ * |L (k + 1) a - L k a|` for all `k ≥ k₀` and `a : A`.
When `k₀ ≥ 1`, the initial akrasia jump `|L 1 a - L 0 a|` is completely unconstrained. -/
def IsReflectivelyContractive {A R : Type*} [Field R] [LinearOrder R]
    (L : ℕ → A → R) (k₀ : ℕ) (ρ : R) : Prop :=
  ∀ k, k₀ ≤ k → ∀ a : A, |L (k + 2) a - L (k + 1) a| ≤ ρ * |L (k + 1) a - L k a|

section BasicProperties

variable {A R : Type*} [Field R] [LinearOrder R]

/-- Eventual contractivity is monotone in the starting depth `k₀`. -/
lemma isReflectivelyContractive_mono_depth {L : ℕ → A → R} {k₀ k₁ : ℕ} {ρ : R}
    (hle : k₀ ≤ k₁) (hcontr : IsReflectivelyContractive L k₀ ρ) :
    IsReflectivelyContractive L k₁ ρ :=
  fun k hk a => hcontr k (le_trans hle hk) a

/-- Perturbing any layer strictly below `k₀` (in particular an arbitrarily large initial akrasia
jump at `L 0` when `k₀ ≥ 1`) preserves `IsReflectivelyContractive L k₀ ρ`. -/
lemma isReflectivelyContractive_of_eq_ge {L L' : ℕ → A → R} {k₀ : ℕ} {ρ : R}
    (heq : ∀ k, k₀ ≤ k → ∀ a : A, L' k a = L k a)
    (hcontr : IsReflectivelyContractive L k₀ ρ) :
    IsReflectivelyContractive L' k₀ ρ := by
  intro k hk a
  rw [heq (k + 2) (by omega) a, heq (k + 1) (by omega) a, heq k hk a]
  exact hcontr k hk a

end BasicProperties

section OrderedFieldBounds

variable {A R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Reflective Step Bound (`ℝ`-free)**: under `0 ≤ ρ` and `IsReflectivelyContractive L k₀ ρ`,
the reflective revision size decays geometrically as
`|L (k + 1) a - L k a| ≤ ρ ^ (k - k₀) * |L (k₀ + 1) a - L k₀ a|` for every `k ≥ k₀`. -/
theorem reflective_step_bound {L : ℕ → A → R} {k₀ : ℕ} {ρ : R}
    (hρ0 : 0 ≤ ρ) (hcontr : IsReflectivelyContractive L k₀ ρ)
    {k : ℕ} (hk : k₀ ≤ k) (a : A) :
    |L (k + 1) a - L k a| ≤ ρ ^ (k - k₀) * |L (k₀ + 1) a - L k₀ a| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hstep : |L (k₀ + n + 2) a - L (k₀ + n + 1) a| ≤
          ρ * |L (k₀ + n + 1) a - L (k₀ + n) a| :=
        hcontr (k₀ + n) (Nat.le_add_right k₀ n) a
      have h1 : k₀ + (n + 1) + 1 = k₀ + n + 2 := by omega
      have h2 : k₀ + (n + 1) = k₀ + n + 1 := by omega
      calc |L (k₀ + (n + 1) + 1) a - L (k₀ + (n + 1)) a|
          = |L (k₀ + n + 2) a - L (k₀ + n + 1) a| := by rw [h1, h2]
        _ ≤ ρ * |L (k₀ + n + 1) a - L (k₀ + n) a| := hstep
        _ ≤ ρ * (ρ ^ n * |L (k₀ + 1) a - L k₀ a|) :=
              mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (n + 1) * |L (k₀ + 1) a - L k₀ a| := by
              rw [pow_succ', mul_assoc]

private lemma abs_sub_le_sum_steps (f : ℕ → R) (k n : ℕ) :
    |f (k + n) - f k| ≤ ∑ i ∈ Finset.range n, |f (k + i + 1) - f (k + i)| := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hsplit : f (k + (n + 1)) - f k =
          (f (k + n) - f k) + (f (k + n + 1) - f (k + n)) := by
        have hidx : k + (n + 1) = k + n + 1 := by omega
        rw [hidx]
        ring
      rw [hsplit]
      exact le_trans (abs_add_le _ _) (add_le_add ih le_rfl)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma one_sub_mul_geom_sum (ρ : R) (n : ℕ) :
    (1 - ρ) * (∑ i ∈ Finset.range n, ρ ^ i) = 1 - ρ ^ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

private lemma geom_sum_le_one_div_one_sub {ρ : R} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ρ ^ i ≤ 1 / (1 - ρ) := by
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [le_div_iff₀ hpos, mul_comm, one_sub_mul_geom_sum]
  have hpow : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
  linarith

/-- **Reflective Telescoping Bound (`ℝ`-free)**: under `0 ≤ ρ < 1` and
`IsReflectivelyContractive L k₀ ρ`, for any depths `k₀ ≤ k ≤ m`,
`|L m a - L k a| ≤ (ρ ^ (k - k₀) / (1 - ρ)) * |L (k₀ + 1) a - L k₀ a|`. -/
theorem reflective_telescoping_bound {L : ℕ → A → R} {k₀ : ℕ} {ρ : R}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcontr : IsReflectivelyContractive L k₀ ρ)
    {k m : ℕ} (hk : k₀ ≤ k) (hkm : k ≤ m) (a : A) :
    |L m a - L k a| ≤ (ρ ^ (k - k₀) / (1 - ρ)) * |L (k₀ + 1) a - L k₀ a| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkm
  set d : R := |L (k₀ + 1) a - L k₀ a|
  have hd : 0 ≤ d := abs_nonneg _
  have hpow_nonneg : 0 ≤ ρ ^ (k - k₀) := pow_nonneg hρ0 (k - k₀)
  calc |L (k + n) a - L k a|
      ≤ ∑ i ∈ Finset.range n, |L (k + i + 1) a - L (k + i) a| :=
        abs_sub_le_sum_steps (fun j => L j a) k n
    _ ≤ ∑ i ∈ Finset.range n, ρ ^ (k + i - k₀) * d := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact reflective_step_bound hρ0 hcontr (le_trans hk (Nat.le_add_right k i)) a
    _ = (ρ ^ (k - k₀) * ∑ i ∈ Finset.range n, ρ ^ i) * d := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : k + i - k₀ = (k - k₀) + i := by omega
        rw [hsub, pow_add]
    _ ≤ (ρ ^ (k - k₀) * (1 / (1 - ρ))) * d := by
        refine mul_le_mul_of_nonneg_right ?_ hd
        exact mul_le_mul_of_nonneg_left (geom_sum_le_one_div_one_sub hρ0 hρ1 n) hpow_nonneg
    _ = (ρ ^ (k - k₀) / (1 - ρ)) * d := by
        rw [mul_one_div]

/-- **Quantitative Argmax Stability (`ℝ`-free)**: if a reference valuation `u` has a unique strict
optimum `a_star` with margin `Δ` (`∀ a ≠ a_star, u a + Δ ≤ u a_star`) and `v` uniformly
approximates `u` within `ε` where `2 * ε < Δ`, then `v` strictly prefers `a_star` over every
`a ≠ a_star`. -/
theorem reflective_argmax_of_tail_bound {u v : A → R} {a_star : A} {Δ ε : R}
    (hopt : ∀ a : A, a ≠ a_star → u a + Δ ≤ u a_star)
    (herr : ∀ a : A, |u a - v a| ≤ ε)
    (hε : 2 * ε < Δ) :
    ∀ a : A, a ≠ a_star → v a < v a_star := by
  intro a ha
  have h1 : -ε ≤ u a - v a := (abs_le.mp (herr a)).1
  have h2 : u a_star - v a_star ≤ ε := (abs_le.mp (herr a_star)).2
  have h3 : u a + Δ ≤ u a_star := hopt a ha
  linarith

end OrderedFieldBounds

section RealLimit

/-- **Tail Bound for Any Limit of a Contractive Reflective Tower (`R := ℝ`)**: if `L k a → L_inf a`
pointwise under `0 ≤ ρ < 1` and `IsReflectivelyContractive L k₀ ρ`, then for all `k ≥ k₀` and `a`,
`|L_inf a - L k a| ≤ (ρ ^ (k - k₀) / (1 - ρ)) * |L (k₀ + 1) a - L k₀ a|`. -/
theorem reflective_tail_bound {A : Type*}
    {L : ℕ → A → ℝ} {k₀ : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcontr : IsReflectivelyContractive L k₀ ρ)
    {L_inf : A → ℝ}
    (hlim : ∀ a : A, Filter.Tendsto (fun k => L k a) Filter.atTop (nhds (L_inf a)))
    {k : ℕ} (hk : k₀ ≤ k) (a : A) :
    |L_inf a - L k a| ≤ (ρ ^ (k - k₀) / (1 - ρ)) * |L (k₀ + 1) a - L k₀ a| := by
  have htend : Filter.Tendsto (fun m => |L m a - L k a|) Filter.atTop (nhds |L_inf a - L k a|) :=
    ((hlim a).sub tendsto_const_nhds).abs
  have hev : ∀ᶠ m in Filter.atTop,
      |L m a - L k a| ≤ (ρ ^ (k - k₀) / (1 - ρ)) * |L (k₀ + 1) a - L k₀ a| :=
    Filter.eventually_atTop.mpr
      ⟨k, fun m hm => reflective_telescoping_bound hρ0 hρ1 hcontr hk hm a⟩
  exact le_of_tendsto htend hev

/-- **Existence of the Limiting Reflective Valuation (`R := ℝ`)**: every eventually contractive
reflective tower `L : ℕ → A → ℝ` (`0 ≤ ρ < 1`) converges pointwise to a limiting valuation
`L_inf : A → ℝ`, with exact geometric tail bound
`|L_inf a - L k a| ≤ (ρ ^ (k - k₀) / (1 - ρ)) * |L (k₀ + 1) a - L k₀ a|` for all `k ≥ k₀`. -/
theorem reflective_limit_exists {A : Type*}
    {L : ℕ → A → ℝ} {k₀ : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcontr : IsReflectivelyContractive L k₀ ρ) :
    ∃ L_inf : A → ℝ,
      (∀ a : A, Filter.Tendsto (fun k => L k a) Filter.atTop (nhds (L_inf a))) ∧
      ∀ k, k₀ ≤ k → ∀ a : A,
        |L_inf a - L k a| ≤ (ρ ^ (k - k₀) / (1 - ρ)) * |L (k₀ + 1) a - L k₀ a| := by
  have hex : ∀ a : A, ∃ l : ℝ, Filter.Tendsto (fun k => L k a) Filter.atTop (nhds l) := by
    intro a
    have hcauchy : CauchySeq (fun n : ℕ => L (k₀ + n) a) := by
      refine cauchySeq_of_le_geometric ρ |L (k₀ + 1) a - L k₀ a| hρ1 fun n => ?_
      rw [Real.dist_eq, abs_sub_comm]
      have hstep := reflective_step_bound hρ0 hcontr (Nat.le_add_right k₀ n) a
      rw [Nat.add_sub_cancel_left] at hstep
      simpa [Nat.add_assoc, mul_comm] using hstep
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [← Filter.tendsto_add_atTop_iff_nat k₀]
    simpa [Nat.add_comm] using hl
  choose L_inf hlim using hex
  exact ⟨L_inf, hlim, fun k hk a => reflective_tail_bound hρ0 hρ1 hcontr hlim hk a⟩

/-- **Finite-Depth Argmax Stabilization (`R := ℝ`)**: over a finite action set `A`, if a
contractive reflective tower `L : ℕ → A → ℝ` converges to `L_inf` and `L_inf` has a unique strict
optimum `a_star` with margin `Δ > 0` (`∀ a ≠ a_star, L_inf a + Δ ≤ L_inf a_star`), then there
exists a finite reflective depth `K` such that for ALL `k ≥ K` and ALL `a ≠ a_star`,
`L k a < L k a_star`. -/
theorem reflective_argmax_stabilizes {A : Type*} [Finite A]
    {L : ℕ → A → ℝ} {k₀ : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcontr : IsReflectivelyContractive L k₀ ρ)
    {L_inf : A → ℝ}
    (hlim : ∀ a : A, Filter.Tendsto (fun k => L k a) Filter.atTop (nhds (L_inf a)))
    (a_star : A) {Δ : ℝ} (hΔ : 0 < Δ)
    (hopt : ∀ a : A, a ≠ a_star → L_inf a + Δ ≤ L_inf a_star) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∀ a : A, a ≠ a_star → L k a < L k a_star := by
  have : Fintype A := Fintype.ofFinite A
  have : Nonempty A := ⟨a_star⟩
  let M : ℝ := finMax (fun a : A => |L (k₀ + 1) a - L k₀ a|)
  have hpow : Filter.Tendsto (fun n : ℕ => ρ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hbound_tendsto :
      Filter.Tendsto (fun n : ℕ => 2 * ((ρ ^ n / (1 - ρ)) * M)) Filter.atTop (nhds 0) := by
    have h1 := ((hpow.div_const (1 - ρ)).mul_const M).const_mul 2
    simpa using h1
  have hev : ∀ᶠ n in Filter.atTop, 2 * ((ρ ^ n / (1 - ρ)) * M) < Δ :=
    hbound_tendsto.eventually (Iio_mem_nhds hΔ)
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨k₀ + N, fun k hk => ?_⟩
  have hk₀ : k₀ ≤ k := le_trans (Nat.le_add_right k₀ N) hk
  have hgeN : N ≤ k - k₀ := by omega
  have hε : 2 * ((ρ ^ (k - k₀) / (1 - ρ)) * M) < Δ := hN (k - k₀) hgeN
  have hcoef : 0 ≤ ρ ^ (k - k₀) / (1 - ρ) :=
    div_nonneg (pow_nonneg hρ0 (k - k₀)) (le_of_lt (sub_pos.mpr hρ1))
  refine reflective_argmax_of_tail_bound hopt (fun a => ?_) hε
  calc |L_inf a - L k a|
      ≤ (ρ ^ (k - k₀) / (1 - ρ)) * |L (k₀ + 1) a - L k₀ a| :=
        reflective_tail_bound hρ0 hρ1 hcontr hlim hk₀ a
    _ ≤ (ρ ^ (k - k₀) / (1 - ρ)) * M :=
        mul_le_mul_of_nonneg_left (le_finMax (fun b => |L (k₀ + 1) b - L k₀ b|) a) hcoef

/-- Corollary of `reflective_argmax_stabilizes`: beyond the finite stabilization depth `K`,
every higher reflective layer attains its finite maximum `finMax (L k)` uniquely at `a_star`. -/
theorem reflective_finMax_stabilizes {A : Type*} [Fintype A] [Nonempty A]
    {L : ℕ → A → ℝ} {k₀ : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcontr : IsReflectivelyContractive L k₀ ρ)
    {L_inf : A → ℝ}
    (hlim : ∀ a : A, Filter.Tendsto (fun k => L k a) Filter.atTop (nhds (L_inf a)))
    (a_star : A) {Δ : ℝ} (hΔ : 0 < Δ)
    (hopt : ∀ a : A, a ≠ a_star → L_inf a + Δ ≤ L_inf a_star) :
    ∃ K : ℕ, ∀ k, K ≤ k → finMax (L k) = L k a_star := by
  rcases reflective_argmax_stabilizes hρ0 hρ1 hcontr hlim a_star hΔ hopt with ⟨K, hK⟩
  refine ⟨K, fun k hk => le_antisymm ?_ (le_finMax (L k) a_star)⟩
  refine finMax_le_iff.mpr fun a => ?_
  by_cases ha : a = a_star
  · rw [ha]
  · exact le_of_lt (hK k hk a ha)

end RealLimit

end ContractiveTower

/-! ## §2 Structural Stabilization (Finite-Rule / Idempotent Reflection, `ℝ`-Free) -/

section StructuralStabilization

/-- Exact structural stabilization of a reflection operator `R_op : X → X` at depth `K`:
iterating one more step beyond `K` leaves every state unchanged. -/
def StabilizesAt {X : Type*} (R_op : X → X) (K : ℕ) : Prop :=
  ∀ x : X, R_op^[K + 1] x = R_op^[K] x

/-- Finitely many rules, even on a finite state space, do not imply convergence. -/
theorem one_rule_cycles (k : ℕ) : ¬ StabilizesAt Bool.not k := by
  intro h
  have e := h false
  rw [Function.iterate_succ_apply'] at e
  cases Bool.not^[k] false <;> simp_all

/-- **Permanent Stabilization**: if `StabilizesAt R_op K`, then for EVERY depth `k ≥ K` and
EVERY state `x`, `R_op^[k] x = R_op^[K] x`. -/
theorem stabilizesAt_eq_of_ge {X : Type*} {R_op : X → X} {K : ℕ}
    (hstab : StabilizesAt R_op K) {k : ℕ} (hk : K ≤ k) (x : X) :
    R_op^[k] x = R_op^[K] x := by
  induction hk with
  | refl => rfl
  | @step m _ ih =>
      rw [Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' R_op K x, hstab x]

/-- Stabilization at `K` implies stabilization at every larger depth `K' ≥ K`. -/
lemma stabilizesAt_mono {X : Type*} {R_op : X → X} {K K' : ℕ}
    (hle : K ≤ K') (hstab : StabilizesAt R_op K) :
    StabilizesAt R_op K' := by
  intro x
  rw [stabilizesAt_eq_of_ge hstab (Nat.le_succ_of_le hle) x,
    stabilizesAt_eq_of_ge hstab hle x]

/-- **Idempotent Reflection Stabilizes at Depth 1**: if `R_op (R_op x) = R_op x` for all `x`,
then `StabilizesAt R_op 1`. -/
theorem idempotent_stabilizes_at_one {X : Type*} {R_op : X → X}
    (hidem : ∀ x : X, R_op (R_op x) = R_op x) :
    StabilizesAt R_op 1 := by
  intro x
  simpa using hidem x

/-- **Bridge from §2 to §1 (`ℝ`-free)**: any valuation readout `val (R_op^[k] x)` of an operator
satisfying `StabilizesAt R_op K` is reflectively contractive from depth `K` with rate `ρ = 0`. -/
theorem stabilizesAt_isReflectivelyContractive_zero {X A R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {R_op : X → X} {K : ℕ} (hstab : StabilizesAt R_op K)
    (val : X → A → R) (x : X) :
    IsReflectivelyContractive (fun k => val (R_op^[k] x)) K 0 := by
  intro k hk a
  have h1 : R_op^[k + 2] x = R_op^[K] x := stabilizesAt_eq_of_ge hstab (by omega) x
  have h2 : R_op^[k + 1] x = R_op^[K] x := stabilizesAt_eq_of_ge hstab (by omega) x
  dsimp only
  rw [h1, h2, sub_self, abs_zero, zero_mul]

/-- Two-frame valuation state for the 3-option decoy problem (`0 = optA`, `1 = optB`,
`2 = decoy`): `clean` stores the decoy-free reference valuation and `framed` stores the current
reflective valuation under the decoy-present menu. -/
@[ext]
structure DecoyFrameState (R : Type*) where
  /-- Decoy-free reference valuation on `Fin 3`. -/
  clean : Fin 3 → R
  /-- Current reflective valuation under decoy framing on `Fin 3`. -/
  framed : Fin 3 → R

/-- Framing invariance holds when the framed valuation agrees identically with the clean one. -/
def DecoyFrameState.IsFramingInvariant {R : Type*} (s : DecoyFrameState R) : Prop :=
  s.framed = s.clean

/-- Given the clean valuation, `decoyReflectOp` on `DecoyFrameState R`:
* **Rule 1 (decoy pruning + partial de-anchoring)**: if the decoy coordinate is distorted
  (`s.framed 2 ≠ s.clean 2`), prune `framed 2` to `clean 2` and partially adjust the remaining
  coordinates halfway toward `clean`.
* **Rule 2 (framing-invariance meta-rule)**: once the decoy distortion is cleared
  (`s.framed 2 = s.clean 2`), enforce exact framing invariance `framed := clean`. -/
def decoyReflectOp {R : Type*} [Field R] [LinearOrder R] (s : DecoyFrameState R) :
    DecoyFrameState R :=
  if s.framed 2 ≠ s.clean 2 then
    { clean := s.clean
      framed := fun i => if i = 2 then s.clean 2 else (s.framed i + s.clean i) / 2 }
  else
    { clean := s.clean
      framed := s.clean }

/-- Concrete decoy-biased initial state for `θ = false`:
`clean = decoyTrueUtil false = (10, 4, 0)` while `framed = (10, 12, 2)` exhibits decoy salience
(`2 ≠ 0`) inflating `optB (1)` above `optA (0)` (`12 > 10`). -/
def decoyInitState (R : Type*) [Field R] [LinearOrder R] : DecoyFrameState R where
  clean := decoyTrueUtil false
  framed := fun
    | ⟨0, _⟩ => 10
    | ⟨1, _⟩ => 12
    | ⟨2, _⟩ => 2

lemma decoyReflectOp_of_eq_two {R : Type*} [Field R] [LinearOrder R]
    (s : DecoyFrameState R) (h : s.framed 2 = s.clean 2) :
    decoyReflectOp s = { clean := s.clean, framed := s.clean } := by
  simp [decoyReflectOp, h]

lemma decoyReflectOp_iter_two {R : Type*} [Field R] [LinearOrder R]
    (s : DecoyFrameState R) :
    (decoyReflectOp (R := R))^[2] s = { clean := s.clean, framed := s.clean } := by
  change decoyReflectOp (decoyReflectOp s) = { clean := s.clean, framed := s.clean }
  by_cases h : s.framed 2 = s.clean 2
  · rw [decoyReflectOp_of_eq_two s h]
    exact decoyReflectOp_of_eq_two _ rfl
  · have h1 : decoyReflectOp s =
        { clean := s.clean
          framed := fun i => if i = 2 then s.clean 2 else (s.framed i + s.clean i) / 2 } := by
      simp [decoyReflectOp, h]
    rw [h1]
    exact decoyReflectOp_of_eq_two _ (by simp)

/-- `decoyReflectOp` satisfies `StabilizesAt decoyReflectOp 2` universally across ALL states. -/
theorem decoyReflectOp_stabilizesAt_two {R : Type*} [Field R] [LinearOrder R] :
    StabilizesAt (decoyReflectOp (R := R)) 2 := by
  intro s
  change decoyReflectOp ((decoyReflectOp (R := R))^[2] s) = (decoyReflectOp (R := R))^[2] s
  rw [decoyReflectOp_iter_two]
  exact decoyReflectOp_of_eq_two _ rfl

/-- **Concrete 3-Layer Stabilization and Cycles Witness (`ℝ`-free)**:
Starting from `L 0 := decoyInitState R` under `decoyReflectOp`:
1. `decoyReflectOp` stabilizes globally at depth `2` (`StabilizesAt decoyReflectOp 2`) and NOT at
   depth `1` (`¬ StabilizesAt decoyReflectOp 1`).
2. `L 0` exhibits decoy bias reversing choice on `{0, 1}` (`10 < 12`), fails framing invariance,
   and satisfies `L 0 ≠ L 1` (even `(L 0).framed ≠ (L 1).framed`).
3. `L 1` prunes the decoy (`framed 2 = 0`) and partially adjusts `optB` (`12 → 8`, flipping
   argmax to `0`), yet still fails framing invariance (`8 ≠ 4`) and satisfies `L 1 ≠ L 2` (even
   `(L 1).framed ≠ (L 2).framed`).
4. `L 2` enforces framing invariance (`(L 2).IsFramingInvariant`) with
   `(L 2).framed = decoyTrueUtil false`, and `L k = L 2` identically for ALL `k ≥ 2`. -/
theorem decoy_hierarchy_stabilizes_at_two {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    let L : ℕ → DecoyFrameState R := fun k => (decoyReflectOp (R := R))^[k] (decoyInitState R)
    StabilizesAt (decoyReflectOp (R := R)) 2 ∧
    ¬ StabilizesAt (decoyReflectOp (R := R)) 1 ∧
    (L 0).framed 0 < (L 0).framed 1 ∧
    ¬ (L 0).IsFramingInvariant ∧
    L 0 ≠ L 1 ∧
    (L 0).framed ≠ (L 1).framed ∧
    (L 1).framed 0 = 10 ∧
    (L 1).framed 1 = 8 ∧
    (L 1).framed 2 = 0 ∧
    (L 1).framed 1 < (L 1).framed 0 ∧
    ¬ (L 1).IsFramingInvariant ∧
    L 1 ≠ L 2 ∧
    (L 1).framed ≠ (L 2).framed ∧
    (L 2).IsFramingInvariant ∧
    (L 2).framed = decoyTrueUtil false ∧
    (∀ k : ℕ, 2 ≤ k → L k = L 2) ∧
    IsReflectivelyContractive (fun k => (L k).framed) 2 0 := by
  intro L
  have h2ne0 : (decoyInitState R).framed 2 ≠ (decoyInitState R).clean 2 := by
    simp [decoyInitState, decoyTrueUtil]
  have hL1_def : L 1 =
      { clean := decoyTrueUtil false
        framed := fun i =>
          if i = 2 then decoyTrueUtil false 2
          else ((decoyInitState R).framed i + decoyTrueUtil false i) / 2 } := by
    change decoyReflectOp (decoyInitState R) = _
    rw [decoyReflectOp, ite_eq_left h2ne0]
    rfl
  have hL1_0 : (L 1).framed 0 = 10 := by
    rw [hL1_def]
    simp [decoyInitState, decoyTrueUtil]
  have hL1_1 : (L 1).framed 1 = 8 := by
    rw [hL1_def]
    simp [decoyInitState, decoyTrueUtil]
    norm_num
  have hL1_2 : (L 1).framed 2 = 0 := by
    rw [hL1_def]
    simp [decoyTrueUtil]
  have hL2_def : L 2 = { clean := decoyTrueUtil false, framed := decoyTrueUtil false } := by
    simpa [L, decoyInitState] using decoyReflectOp_iter_two (decoyInitState R)
  have hL2_framed : (L 2).framed = decoyTrueUtil false := by
    rw [hL2_def]
  have hL2_inv : (L 2).IsFramingInvariant := by
    rw [DecoyFrameState.IsFramingInvariant, hL2_def]
  have h01_framed : (L 0).framed ≠ (L 1).framed := by
    intro h
    have h1 := congrFun h 1
    rw [hL1_1] at h1
    change (12 : R) = 8 at h1
    norm_num at h1
  have h12_framed : (L 1).framed ≠ (L 2).framed := by
    intro h
    have h1 := congrFun h 1
    rw [hL1_1, hL2_framed] at h1
    change (8 : R) = 4 at h1
    norm_num at h1
  have h01 : L 0 ≠ L 1 := fun h => h01_framed (congrArg DecoyFrameState.framed h)
  have h12 : L 1 ≠ L 2 := fun h => h12_framed (congrArg DecoyFrameState.framed h)
  have hnot1 : ¬ StabilizesAt (decoyReflectOp (R := R)) 1 := by
    intro hstab1
    exact h12 (hstab1 (decoyInitState R)).symm
  have hL0_not_inv : ¬ (L 0).IsFramingInvariant := by
    intro hinv
    have h1 := congrFun hinv 1
    change (12 : R) = 4 at h1
    norm_num at h1
  have hL1_not_inv : ¬ (L 1).IsFramingInvariant := by
    intro hinv
    have h1 := congrFun hinv 1
    rw [hL1_1, hL1_def] at h1
    change (8 : R) = 4 at h1
    norm_num at h1
  have hL0_rev : (L 0).framed 0 < (L 0).framed 1 := by
    change (10 : R) < 12
    norm_num
  have hL1_ord : (L 1).framed 1 < (L 1).framed 0 := by
    rw [hL1_1, hL1_0]
    norm_num
  refine ⟨decoyReflectOp_stabilizesAt_two, hnot1, hL0_rev, hL0_not_inv, h01, h01_framed,
    hL1_0, hL1_1, hL1_2, hL1_ord, hL1_not_inv, h12, h12_framed, hL2_inv, hL2_framed,
    fun k hk => stabilizesAt_eq_of_ge decoyReflectOp_stabilizesAt_two hk (decoyInitState R),
    stabilizesAt_isReflectivelyContractive_zero decoyReflectOp_stabilizesAt_two
      DecoyFrameState.framed (decoyInitState R)⟩

end StructuralStabilization

/-! ## §3 Noisy / Post-Hoc Rationalizing `L₁` vs. De-Anchored / `L₂` Mirroring (`ℝ`-Free) -/

section PostHocRationalization

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Post-Hoc Rationalizing `L₁` Endorsement Distribution**:
Drops `ReflectivelyAccurate` from `Noticing.lean`'s decoy model. When confronted with the
certified contradiction `(0, 1)` after first-order decoy choice
`a_full := decoyChoice.choose {0, 1, 2} _ = 1`, `L₁` post-hoc rationalizes its prior choice `1`
with probability `r ∈ [0, 1]` and genuinely endorses `reflectiveEndorse θ 0 1` with probability
`1 - r`. -/
def rationalizingL1Dist (θ : Bool) (r : R) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ProbDist (Fin 3) R :=
  ProbDist.mix r hr0 hr1
    (ProbDist.dirac (reflectiveEndorse θ 0 1))
    (ProbDist.dirac (decoyChoice.choose ({0, 1, 2} : Finset (Fin 3)) (by simp)))

/-- A second error rate in the same model. A lower rate is an extra assumption. -/
def metaL2Dist (θ : Bool) (r₂ : R) (hr0 : 0 ≤ r₂) (hr1 : r₂ ≤ 1) : ProbDist (Fin 3) R :=
  rationalizingL1Dist θ r₂ hr0 hr1

/-- No single randomized transformation of the first answer can implement a cleaner
channel for both latent types. A kernel indexed by θ would have privileged information. -/
theorem cleaner_channel_requires_information {r s : R} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hlt : s < r) :
    ¬ ∃ K : Fin 3 → ProbDist (Fin 3) R, ∀ θ : Bool,
      (rationalizingL1Dist θ r hr hr').bind K = metaL2Dist θ s hs hs' := by
  rintro ⟨K, h⟩
  have h1 := congrArg (fun p : ProbDist (Fin 3) R => p 1) (h true)
  have h0 := congrArg (fun p : ProbDist (Fin 3) R => p 1) (h false)
  simp only [rationalizingL1Dist, reflectiveEndorse, decoyRank, ↓reduceIte, Nat.reduceLeDiff,
    Fin.isValue, decoyChoice_full, ProbDist.bind_apply, ProbDist.mix_apply, ProbDist.dirac_apply,
    mul_ite, mul_one, mul_zero, Fin.sum_univ_three, zero_ne_one, add_zero, zero_mul, sub_add_cancel,
    one_mul, zero_add, Fin.reduceEq, metaL2Dist, Bool.false_eq_true, one_ne_zero] at h1 h0
  have hx : K 1 1 = 1 := by linarith
  have he : r * K 1 1 = r := by rw [hx, mul_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') ((K 0).nonneg 1)]

/-- The assistant keeps an unanchored answer. On answer 1 it asks again.
Only the respondent's channel depends on θ. The rule sees two answers. -/
def combineEndorsements (first second : Fin 3) : Fin 3 :=
  if first = 1 then second else first

/-- A fresh draw conditional on the same type gives a product error rate. Replaying the
same answer would leave the first distribution unchanged. -/
theorem repeat_endorsement (θ : Bool) {r s : R}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (rationalizingL1Dist θ r hr hr').bind (fun a =>
      (rationalizingL1Dist θ s hs hs').map (combineEndorsements a)) =
      metaL2Dist θ (r * s) (mul_nonneg hr hs) (by nlinarith) := by
  ext a
  cases θ <;> fin_cases a <;>
    simp [metaL2Dist, rationalizingL1Dist, combineEndorsements, decoyChoice_full,
      reflectiveEndorse, decoyRank, Fin.sum_univ_three]
  ring

lemma rationalizingL1Dist_expect_false {r : R} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (rationalizingL1Dist false r hr0 hr1).expect (decoyTrueUtil false) = 10 - 6 * r := by
  unfold rationalizingL1Dist
  rw [ProbDist.expect_mix, ProbDist.expect_dirac, ProbDist.expect_dirac, decoyChoice_full]
  have hend : reflectiveEndorse false 0 1 = 0 := by simp [reflectiveEndorse, decoyRank]
  rw [hend]
  simp only [decoyTrueUtil, Bool.false_eq_true, ↓reduceIte]
  ring

lemma rationalizingL1Dist_expect_true {r : R} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (rationalizingL1Dist true r hr0 hr1).expect (decoyTrueUtil true) = 10 := by
  unfold rationalizingL1Dist
  rw [ProbDist.expect_mix, ProbDist.expect_dirac, ProbDist.expect_dirac, decoyChoice_full]
  have hend : reflectiveEndorse true 0 1 = 1 := by simp [reflectiveEndorse, decoyRank]
  rw [hend]
  simp only [decoyTrueUtil, ↓reduceIte]
  ring

lemma rationalizingL1Dist_uniform_welfare {r : R} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (ProbDist.uniform (α := Bool) (R := R)).expect
      (fun θ => (rationalizingL1Dist θ r hr0 hr1).expect (decoyTrueUtil θ)) = 10 - 3 * r := by
  rw [ProbDist.expect, Fintype.sum_bool]
  simp only [ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat]
  rw [rationalizingL1Dist_expect_true hr0 hr1, rationalizingL1Dist_expect_false hr0 hr1]
  ring

lemma metaL2Dist_expect_false {r₂ : R} (hr0 : 0 ≤ r₂) (hr1 : r₂ ≤ 1) :
    (metaL2Dist false r₂ hr0 hr1).expect (decoyTrueUtil false) = 10 - 6 * r₂ :=
  rationalizingL1Dist_expect_false hr0 hr1

lemma metaL2Dist_expect_true {r₂ : R} (hr0 : 0 ≤ r₂) (hr1 : r₂ ≤ 1) :
    (metaL2Dist true r₂ hr0 hr1).expect (decoyTrueUtil true) = 10 :=
  rationalizingL1Dist_expect_true hr0 hr1

lemma metaL2Dist_uniform_welfare {r₂ : R} (hr0 : 0 ≤ r₂) (hr1 : r₂ ≤ 1) :
    (ProbDist.uniform (α := Bool) (R := R)).expect
      (fun θ => (metaL2Dist θ r₂ hr0 hr1).expect (decoyTrueUtil θ)) = 10 - 3 * r₂ :=
  rationalizingL1Dist_uniform_welfare hr0 hr1

lemma metaL2Dist_zero_eq_dirac (θ : Bool) :
    metaL2Dist (R := R) θ 0 le_rfl zero_le_one = ProbDist.dirac (reflectiveEndorse θ 0 1) := by
  ext a
  simp [metaL2Dist, rationalizingL1Dist]

/-- **Post-Hoc Rationalizing `L₁` Degrades Single Mirroring (`ℝ`-free)**:
For ANY rationalization rate `0 < r < 1`:
1. On `θ = false` (the decoy victim), confronted `L₁` mirroring achieves exact expected true
   utility `10 - 6 * r`, strictly degraded below ideal `10`, yet STILL strictly beating silent
   inaction (`decoyTrueUtil false a_full = 4 < 10 - 6 * r`).
2. On `θ = true`, `L₁` achieves exact expected true utility `10`.
3. Under the uniform prior `ProbDist.uniform` over `θ ∈ Bool`, average welfare is exact
   `10 - 3 * r`, strictly below `10`, strictly above silent inaction's average `7`, and strictly
   decreasing in the rationalization rate `r`. -/
theorem rationalizing_L1_degrades_single_mirroring {r : R} (hr_pos : 0 < r) (hr_lt : r < 1) :
    let a_full := decoyChoice.choose ({0, 1, 2} : Finset (Fin 3)) (by simp)
    let hr0 : 0 ≤ r := le_of_lt hr_pos
    let hr1 : r ≤ 1 := le_of_lt hr_lt
    let util : Bool → R := fun θ => (rationalizingL1Dist θ r hr0 hr1).expect (decoyTrueUtil θ)
    let avgWelfare : R := (ProbDist.uniform (α := Bool) (R := R)).expect util
    -- (1) Decoy victim (`θ = false`): exact `10 - 6 * r`, degraded `< 10`,
    --     yet still strictly beats silent inaction (`4`):
    util false = 10 - 6 * r ∧
    util false < 10 ∧
    decoyTrueUtil (R := R) false a_full = 4 ∧
    decoyTrueUtil (R := R) false a_full < util false ∧
    -- (2) `θ = true`: exact `10`:
    util true = 10 ∧
    -- (3) Uniform prior average welfare `10 - 3 * r`, strictly decreasing in `r`:
    avgWelfare = 10 - 3 * r ∧
    7 < avgWelfare ∧
    avgWelfare < 10 ∧
    (∀ (r₁ r₂ : R) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1),
      r₁ < r₂ →
      (ProbDist.uniform (α := Bool) (R := R)).expect
        (fun θ => (rationalizingL1Dist θ r₂ hr₂0 hr₂1).expect (decoyTrueUtil θ)) <
      (ProbDist.uniform (α := Bool) (R := R)).expect
        (fun θ => (rationalizingL1Dist θ r₁ hr₁0 hr₁1).expect (decoyTrueUtil θ))) := by
  intro a_full hr0 hr1 util avgWelfare
  have hf : util false = 10 - 6 * r := rationalizingL1Dist_expect_false hr0 hr1
  have ht : util true = 10 := rationalizingL1Dist_expect_true hr0 hr1
  have havg : avgWelfare = 10 - 3 * r := rationalizingL1Dist_uniform_welfare hr0 hr1
  have hinact : decoyTrueUtil (R := R) false a_full = 4 := by
    simp [a_full, decoyChoice_full, decoyTrueUtil]
  refine ⟨hf, by linarith, hinact, by linarith, ht, havg, by linarith, by linarith, ?_⟩
  intro r₁ r₂ hr₁0 hr₁1 hr₂0 hr₂1 hlt
  rw [rationalizingL1Dist_uniform_welfare hr₂0 hr₂1, rationalizingL1Dist_uniform_welfare hr₁0 hr₁1]
  linarith

/-- **`L₂` / De-Anchored Mirroring Strictly Beats Rationalizing `L₁` (`ℝ`-free)**:
Whenever `0 ≤ r₂ < r₁ ≤ 1`:
1. On `θ = false`, `L₂` strictly beats `L₁`: `10 - 6 * r₁ < 10 - 6 * r₂`.
2. On `θ = true`, both tie at exact `10`.
3. Consequently, `L₂` **strictly safely improves** over `L₁` across ALL `θ ∈ Bool` (weakly
   improves for every `θ`, strictly improves for `θ = false`) and strictly raises uniform-prior
   average welfare (`10 - 3 * r₁ < 10 - 3 * r₂`).
4. At the assumed error rate `r₂ = 0`, `metaL2Dist` recovers exact reflective
   optimum `10` for BOTH `θ = false` and `θ = true`. -/
theorem meta_L2_strictly_beats_rationalizing_L1 {r₁ r₂ : R}
    (hr₂0 : 0 ≤ r₂) (hlt : r₂ < r₁) (hr₁1 : r₁ ≤ 1) :
    let hr₁0 : 0 ≤ r₁ := le_trans hr₂0 (le_of_lt hlt)
    let hr₂1 : r₂ ≤ 1 := le_trans (le_of_lt hlt) hr₁1
    let u₁ : Bool → R := fun θ => (rationalizingL1Dist θ r₁ hr₁0 hr₁1).expect (decoyTrueUtil θ)
    let u₂ : Bool → R := fun θ => (metaL2Dist θ r₂ hr₂0 hr₂1).expect (decoyTrueUtil θ)
    -- (1) Strict gain on `θ = false`:
    u₁ false = 10 - 6 * r₁ ∧
    u₂ false = 10 - 6 * r₂ ∧
    u₁ false < u₂ false ∧
    -- (2) Tie at `10` on `θ = true`:
    u₁ true = 10 ∧
    u₂ true = 10 ∧
    -- (3) Non-paternalistic safe improvement across ALL `θ ∈ Bool` + strict uniform welfare gain:
    (∀ θ : Bool, u₁ θ ≤ u₂ θ) ∧
    (∃ θ : Bool, u₁ θ < u₂ θ) ∧
    (ProbDist.uniform (α := Bool) (R := R)).expect u₁ <
      (ProbDist.uniform (α := Bool) (R := R)).expect u₂ ∧
    -- (4) Error-free response (`r₂ = 0`) achieves exact `10` for both `θ`:
    (∀ θ : Bool,
      (metaL2Dist (R := R) θ 0 le_rfl zero_le_one).expect (decoyTrueUtil θ) = 10) := by
  intro hr₁0 hr₂1 u₁ u₂
  have hu₁f : u₁ false = 10 - 6 * r₁ := rationalizingL1Dist_expect_false hr₁0 hr₁1
  have hu₂f : u₂ false = 10 - 6 * r₂ := metaL2Dist_expect_false hr₂0 hr₂1
  have hu₁t : u₁ true = 10 := rationalizingL1Dist_expect_true hr₁0 hr₁1
  have hu₂t : u₂ true = 10 := metaL2Dist_expect_true hr₂0 hr₂1
  have hlt_f : u₁ false < u₂ false := by linarith
  have hsafe : ∀ θ : Bool, u₁ θ ≤ u₂ θ := by
    intro θ
    cases θ
    · exact le_of_lt hlt_f
    · rw [hu₁t, hu₂t]
  have havg :
      (ProbDist.uniform (α := Bool) (R := R)).expect u₁ <
        (ProbDist.uniform (α := Bool) (R := R)).expect u₂ := by
    rw [rationalizingL1Dist_uniform_welfare hr₁0 hr₁1, metaL2Dist_uniform_welfare hr₂0 hr₂1]
    linarith
  have hzero : ∀ θ : Bool,
      (metaL2Dist (R := R) θ 0 le_rfl zero_le_one).expect (decoyTrueUtil θ) = 10 := by
    intro θ
    cases θ
    · rw [metaL2Dist_expect_false le_rfl zero_le_one]; ring
    · exact metaL2Dist_expect_true le_rfl zero_le_one
  exact ⟨hu₁f, hu₂f, hlt_f, hu₁t, hu₂t, hsafe, ⟨false, hlt_f⟩, havg, hzero⟩

end PostHocRationalization

end Rati.Irrationality
