/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.Sperner
import Rati.LogicalInduction.Features
import Rati.LogicalInduction.Core
import Rati.LogicalInduction.Online

/-!
# `ℝ`-Free Reflective Oracles, Rational Nash Equilibria & Multi-Inductor Equilibrium

This module builds directly on `Rati.Math.Sperner.approx_brouwer_cube_rat` to establish three
foundational pillars of agent-foundations / game-theoretic Logical Induction, **100% `ℝ`-free
over `ℚ`**:

## Main Results

1. **§1 `ℝ`-Free Approximate Reflective Oracles over `ℚ`**:
   * `IsOracle` and `IsEpsReflectiveOracle`: rational `[0, 1]`-valued oracles over a finite query
     space `Q` matching a machine-response functional `F : (Q → ℚ) → Q → ℚ` within `ε`.
   * `approx_reflective_oracle_rat`: every `L`-Lipschitz `[0, 1]^Q`-self-map `F` admits a rational
     `ε`-reflective oracle for every `ε > 0`, via `approx_brouwer_cube_rat`.
   * `threshold_reflective_oracle_rat`: **Randomized Threshold Reflective Oracle**
     (Fallenstein–Taylor–Christiano 2015, `ℝ`-free over `ℚ`): for queries `(m, t)` asking whether
     machine `m` outputs `1` with probability `> thresh t`, smoothing with `ctsIndGt δ` yields a
     rational oracle `O : M × T → ℚ` that outputs `≥ 1 - ε` when `prob O m ≥ thresh t + δ`,
     `≤ ε` when `prob O m ≤ thresh t`, and randomizes in `[0, 1]` inside the boundary band to
     escape self-referential paradoxes.
   * `reflective_liar_deterministic_impossible`, `reflective_liar_approx_near_half`, and
     `reflective_liar_exact_half`: exact separation between `{0, 1}` deterministic oracles
     (impossible for any `ε < 1`) and randomized rational reflective oracles (`O () = 1/2`).

2. **§2 Constructive `ℝ`-Free Approximate Nash Equilibrium over `ℚ` (via `Sperner.lean`)**:
   * `retractSimplex`: explicit piecewise-linear `(2 + |A|)`-Lipschitz retraction `[0, 1]^A → Δ_A`
     over `ℚ`, fixing every point of `Δ_A`.
   * `BimatrixGame`, `IsMixed`, `eu₁`, `eu₂`, `IsEpsNash`, and Nash's 1951 continuous update map
     `nashMap₁`, `nashMap₂` with explicit `ℚ`-Lipschitz bounds.
   * **`approx_nash_exists_rat`**: EVERY finite 2-player game over `ℚ` admits a rational `ε`-Nash
     equilibrium `(σ₁, σ₂) ∈ Δ_A × Δ_B` for every `ε > 0`, proved 100% `ℝ`-free from
     `approx_brouwer_cube_rat`!

3. **§3 Multi-Inductor Equilibrium Convergence & Concrete Games**:
   * `IsEpsBestResponse₁`, `IsEpsBestResponse₂`, `multi_lia_converges_to_eps_nash`: if two
     inductors predict each other's action distributions within `δ` and each player plays a
     `γ`-best response to their inductor's predictions (without even needing the inductor's
     probabilities to sum to exactly `1`!), the realized profile is a
     `(γ + 2 * M * max |A| |B| * δ)`-Nash equilibrium.
   * `IsEpsCorrelatedEq` and `multi_lia_correlated_eq`: shared-signal multi-inductor convergence
     to `ε`-Correlated Equilibrium.
   * Concrete instantiations: **Matching Pennies** (`matchingPennies_no_pure_nash`,
     `matchingPennies_half_nash`) and **Prisoner's Dilemma** (`pd_defect_nash`,
     `pd_eps_nash_coop_le`).
-/

namespace Rati.LogicalInduction.ReflectiveOracle

open scoped BigOperators
open Rati.Math Rati.Math.Sperner Rati.LogicalInduction Rati.LogicalInduction.Online

/-! ## §0 Elementary `ℚ`-Lipschitz Helpers -/

section LipHelpers

/-- `max 0 ·` is `1`-Lipschitz on `ℚ`. -/
theorem abs_max_zero_sub_le (x y : ℚ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _

/-- `max c ·` is `1`-Lipschitz on `ℚ`. -/
theorem abs_max_const_sub_le (c x y : ℚ) : |max c x - max c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _

/-- `min c ·` is `1`-Lipschitz on `ℚ`. -/
theorem abs_min_const_sub_le (c x y : ℚ) : |min c x - min c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_right hy]

/-- **Quotient Lipschitz helper**: if `0 ≤ n₂ ≤ d₂` and `1 ≤ d₁, d₂`, then
`|n₁ / d₁ - n₂ / d₂| ≤ |n₁ - n₂| + |d₁ - d₂|`. -/
theorem abs_div_sub_div_le {n₁ n₂ d₁ d₂ : ℚ}
    (hn₂ : 0 ≤ n₂) (hn₂_le : n₂ ≤ d₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    |n₁ / d₁ - n₂ / d₂| ≤ |n₁ - n₂| + |d₁ - d₂| := by
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hid : n₁ / d₁ - n₂ / d₂ = ((n₁ - n₂) + (n₂ / d₂) * (d₂ - d₁)) / d₁ := by
    field_simp [ne_of_gt hd₁_pos, ne_of_gt hd₂_pos]
    ring
  rw [hid, abs_div, abs_of_pos hd₁_pos]
  have hfrac_nn : 0 ≤ n₂ / d₂ := div_nonneg hn₂ hd₂_pos.le
  have hfrac_le : n₂ / d₂ ≤ 1 := (div_le_one hd₂_pos).mpr hn₂_le
  have hnum : |(n₁ - n₂) + (n₂ / d₂) * (d₂ - d₁)| ≤ |n₁ - n₂| + |d₁ - d₂| := by
    calc |(n₁ - n₂) + (n₂ / d₂) * (d₂ - d₁)|
        ≤ |n₁ - n₂| + |(n₂ / d₂) * (d₂ - d₁)| := abs_add_le _ _
      _ = |n₁ - n₂| + (n₂ / d₂) * |d₂ - d₁| := by rw [abs_mul, abs_of_nonneg hfrac_nn]
      _ ≤ |n₁ - n₂| + 1 * |d₂ - d₁| := by
          gcongr
      _ = |n₁ - n₂| + |d₁ - d₂| := by rw [one_mul, abs_sub_comm d₂ d₁]
  calc |(n₁ - n₂) + (n₂ / d₂) * (d₂ - d₁)| / d₁
      ≤ (|n₁ - n₂| + |d₁ - d₂|) / d₁ := div_le_div_of_nonneg_right hnum hd₁_pos.le
    _ ≤ |n₁ - n₂| + |d₁ - d₂| := by
        exact div_le_self (by positivity) hd₁

/-- `ctsIndGt δ x c` is `(1 / δ)`-Lipschitz in `x`. -/
theorem ctsIndGt_lip {δ : ℚ} (hδ : 0 < δ) (x y c : ℚ) :
    |ctsIndGt δ x c - ctsIndGt δ y c| ≤ |x - y| / δ := by
  unfold ctsIndGt
  have h1 : |max 0 (min 1 ((x - c) / δ)) - max 0 (min 1 ((y - c) / δ))| ≤
      |min 1 ((x - c) / δ) - min 1 ((y - c) / δ)| := abs_max_zero_sub_le _ _
  have h2 : |min 1 ((x - c) / δ) - min 1 ((y - c) / δ)| ≤ |(x - c) / δ - (y - c) / δ| :=
    abs_min_const_sub_le 1 _ _
  have h3 : (x - c) / δ - (y - c) / δ = (x - y) / δ := by ring
  rw [h3, abs_div, abs_of_pos hδ] at h2
  exact le_trans h1 h2

end LipHelpers

/-! ## §1 `ℝ`-Free Approximate Reflective Oracles over `ℚ` -/

section ReflectiveOracles

/-- A `[0, 1]`-valued rational oracle on a query space `Q`. -/
def IsOracle {Q : Type*} (O : Q → ℚ) : Prop :=
  ∀ q, 0 ≤ O q ∧ O q ≤ 1

/-- `O` is an **`ε`-Reflective Oracle** for machine-response map `F : (Q → ℚ) → Q → ℚ` if
`O` takes values in `[0, 1] ∩ ℚ` and matches `F O` within `ε` on every query `q : Q`. -/
def IsEpsReflectiveOracle {Q : Type*} (F : (Q → ℚ) → Q → ℚ) (ε : ℚ) (O : Q → ℚ) : Prop :=
  IsOracle O ∧ ∀ q, |O q - F O q| ≤ ε

/-- **Constructive `ℝ`-Free Approximate Reflective Oracle Theorem over `ℚ`**:
For any finite query space `Q`, any `L`-Lipschitz (`0 ≤ L`) machine-response map
`F : (Q → ℚ) → Q → ℚ` preserving `[0, 1]^Q`, and any rational tolerance `ε > 0`, there exists a
rational `ε`-reflective oracle `O : Q → ℚ`! -/
theorem approx_reflective_oracle_rat {Q : Type*} [Finite Q]
    (F : (Q → ℚ) → Q → ℚ)
    (hF_map : ∀ O, IsOracle O → IsOracle (F O))
    (L : ℚ) (hL : 0 ≤ L)
    (hF_lip : ∀ O₁ O₂, IsOracle O₁ → IsOracle O₂ → ∀ δ : ℚ,
      (∀ q, |O₁ q - O₂ q| ≤ δ) → ∀ q, |F O₁ q - F O₂ q| ≤ L * δ)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ O : Q → ℚ, IsEpsReflectiveOracle F ε O := by
  classical
  have _ : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let H : (Fin (Fintype.card Q) → ℚ) → (Fin (Fintype.card Q) → ℚ) :=
    fun x i => F (fun q => x (e q)) (e.symm i)
  have hH_map : ∀ x, InCube x → InCube (H x) := fun x hx i =>
    hF_map (fun q => x (e q)) (fun q => hx (e q)) (e.symm i)
  have hH_lip : ∀ x₁ x₂, InCube x₁ → InCube x₂ → ∀ δ : ℚ,
      (∀ i, |x₁ i - x₂ i| ≤ δ) → ∀ i, |H x₁ i - H x₂ i| ≤ L * δ := by
    intro x₁ x₂ hx₁ hx₂ δ hδ i
    exact hF_lip (fun q => x₁ (e q)) (fun q => x₂ (e q))
      (fun q => hx₁ (e q)) (fun q => hx₂ (e q)) δ (fun q => hδ (e q)) (e.symm i)
  obtain ⟨xStar, hxStar, hfix⟩ :=
    approx_brouwer_cube_rat (Fintype.card Q) H hH_map L hL hH_lip ε hε
  refine ⟨fun q => xStar (e q), fun q => hxStar (e q), fun q => ?_⟩
  have hq := hfix (e q)
  simp only [H, Equiv.symm_apply_apply] at hq
  rw [abs_sub_comm]
  exact hq

/-- **Randomized Threshold Reflective Oracle Theorem over `ℚ`**
(Fallenstein–Taylor–Christiano 2015, `ℝ`-free):
Given a finite family of oracle machines `M`, a finite set of rational probability thresholds
`thresh : T → ℚ`, and an `L`-Lipschitz acceptance-probability functional
`prob : ((M × T) → ℚ) → M → ℚ` taking values in `[0, 1]`, for every boundary half-width `δ > 0`
and accuracy `ε > 0`, there exists a rational oracle `O : M × T → ℚ` in `[0, 1]` such that:
1. `|O (m, t) - ctsIndGt δ (prob O m) (thresh t)| ≤ ε` for all `(m, t)`,
2. **Above-threshold soundness**: `prob O m ≥ thresh t + δ → 1 - ε ≤ O (m, t)`,
3. **Below-threshold soundness**: `prob O m ≤ thresh t → O (m, t) ≤ ε`.
Inside `(thresh t, thresh t + δ)`, `O` randomizes continuously to escape self-referential Liar
paradoxes! -/
theorem threshold_reflective_oracle_rat {M T : Type*} [Finite M] [Finite T]
    (thresh : T → ℚ)
    (prob : ((M × T) → ℚ) → M → ℚ)
    (hprob_01 : ∀ O, IsOracle O → ∀ m, 0 ≤ prob O m ∧ prob O m ≤ 1)
    (L : ℚ) (hL : 0 ≤ L)
    (hprob_lip : ∀ O₁ O₂, IsOracle O₁ → IsOracle O₂ → ∀ η : ℚ,
      (∀ q, |O₁ q - O₂ q| ≤ η) → ∀ m, |prob O₁ m - prob O₂ m| ≤ L * η)
    (δ : ℚ) (hδ : 0 < δ) (ε : ℚ) (hε : 0 < ε) :
    ∃ O : M × T → ℚ,
      IsOracle O ∧
      (∀ m t, |O (m, t) - ctsIndGt δ (prob O m) (thresh t)| ≤ ε) ∧
      (∀ m t, thresh t + δ ≤ prob O m → 1 - ε ≤ O (m, t)) ∧
      (∀ m t, prob O m ≤ thresh t → O (m, t) ≤ ε) := by
  let _ := hprob_01
  let F : ((M × T) → ℚ) → (M × T) → ℚ := fun O q => ctsIndGt δ (prob O q.1) (thresh q.2)
  have hF_map : ∀ O, IsOracle O → IsOracle (F O) := fun O _ q =>
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hF_lip : ∀ O₁ O₂, IsOracle O₁ → IsOracle O₂ → ∀ η : ℚ,
      (∀ q, |O₁ q - O₂ q| ≤ η) → ∀ q, |F O₁ q - F O₂ q| ≤ (L / δ) * η := by
    intro O₁ O₂ hO₁ hO₂ η hη q
    have h1 := ctsIndGt_lip hδ (prob O₁ q.1) (prob O₂ q.1) (thresh q.2)
    have h2 := hprob_lip O₁ O₂ hO₁ hO₂ η hη q.1
    calc |ctsIndGt δ (prob O₁ q.1) (thresh q.2) - ctsIndGt δ (prob O₂ q.1) (thresh q.2)|
        ≤ |prob O₁ q.1 - prob O₂ q.1| / δ := h1
      _ ≤ (L * η) / δ := div_le_div_of_nonneg_right h2 hδ.le
      _ = (L / δ) * η := by ring
  obtain ⟨O, hO_in, hO_fix⟩ :=
    approx_reflective_oracle_rat F hF_map (L / δ) (div_nonneg hL hδ.le) hF_lip ε hε
  refine ⟨O, hO_in, fun m t => hO_fix (m, t), fun m t hge => ?_, fun m t hle => ?_⟩
  · have h1 := hO_fix (m, t)
    have hge' : thresh t + δ ≤ prob O m := hge
    have hval : ctsIndGt δ (prob O m) (thresh t) = 1 := by
      exact ctsIndGt_eq_one_of_ge hδ (by linarith)
    simp only [F, hval] at h1
    linarith [(abs_le.mp h1).1]
  · have h1 := hO_fix (m, t)
    have hval : ctsIndGt δ (prob O m) (thresh t) = 0 := ctsIndGt_eq_zero_of_le hδ hle
    simp only [F, hval, sub_zero] at h1
    linarith [(abs_le.mp h1).2]

/-- The **Reflective Liar** machine: queries the oracle about itself and outputs the negation
`1 - O ()`. -/
def liarResponse (O : Unit → ℚ) (_ : Unit) : ℚ := 1 - O ()

/-- **Deterministic Reflective Liar Impossibility**: NO `{0, 1}`-valued deterministic oracle can be
`ε`-reflective for `liarResponse` for any `ε < 1`! -/
theorem reflective_liar_deterministic_impossible (O : Unit → ℚ)
    (hdet : O () = 0 ∨ O () = 1) {ε : ℚ} (hε : ε < 1) :
    ¬ IsEpsReflectiveOracle liarResponse ε O := by
  rintro ⟨_, hfix⟩
  have h1 := hfix ()
  unfold liarResponse at h1
  rcases hdet with h0 | h1'
  · rw [h0] at h1; norm_num at h1; linarith
  · rw [h1'] at h1; norm_num at h1; linarith

/-- Every `ε`-reflective oracle for `liarResponse` must lie within `ε / 2` of `1 / 2`. -/
theorem reflective_liar_approx_near_half {O : Unit → ℚ} {ε : ℚ}
    (hO : IsEpsReflectiveOracle liarResponse ε O) :
    |O () - 1 / 2| ≤ ε / 2 := by
  have h1 := hO.2 ()
  unfold liarResponse at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-- The randomized rational oracle `O () = 1 / 2` is an exact `0`-reflective oracle for
`liarResponse`. -/
theorem reflective_liar_exact_half :
    IsEpsReflectiveOracle liarResponse 0 (fun _ => 1 / 2) := by
  refine ⟨fun _ => by norm_num, fun _ => ?_⟩
  unfold liarResponse
  norm_num

end ReflectiveOracles

/-! ## §2 Constructive `ℝ`-Free Approximate Nash Equilibrium over `ℚ` (via `Sperner.lean`) -/

section RationalNash

/-- A mixed strategy `σ : A → ℚ` over a finite action type `A`: nonnegative entries summing to
`1`. -/
def IsMixed {A : Type*} [Fintype A] (σ : A → ℚ) : Prop :=
  (∀ a, 0 ≤ σ a) ∧ ∑ a : A, σ a = 1

/-- Every mixed strategy lies in the hypercube `[0, 1]^A`. -/
theorem IsMixed.le_one {A : Type*} [Fintype A] {σ : A → ℚ} (hσ : IsMixed σ) (a : A) :
    σ a ≤ 1 := by
  have h1 : σ a ≤ ∑ a' : A, σ a' :=
    Finset.single_le_sum (fun a' _ => hσ.1 a') (Finset.mem_univ a)
  linarith [hσ.2]

/-- **Piecewise-Linear Lipschitz Retraction `[0, 1]^A → Δ_A` over `ℚ`**:
`retractSimplex x a := (x a + max 0 (1 - ∑ x) / |A|) / max 1 (∑ x)`.
Maps the entire hypercube `[0, 1]^A` into `Δ_A`, fixes `Δ_A` pointwise, and is
`(2 + |A|)`-Lipschitz in `ℓ_∞`! -/
def retractSimplex {A : Type*} [Fintype A] (x : A → ℚ) (a : A) : ℚ :=
  let s := ∑ a' : A, x a'
  (x a + max 0 (1 - s) / (Fintype.card A : ℚ)) / max 1 s

theorem retractSimplex_isMixed {A : Type*} [Fintype A] [Nonempty A]
    {x : A → ℚ} (hx : ∀ a, 0 ≤ x a) :
    IsMixed (retractSimplex x) := by
  have hk_pos : (0 : ℚ) < (Fintype.card A : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := A)
  set s := ∑ a' : A, x a'
  have hd_pos : 0 < max 1 s := lt_of_lt_of_le zero_lt_one (le_max_left 1 s)
  constructor
  · intro a
    exact div_nonneg
      (add_nonneg (hx a) (div_nonneg (le_max_left 0 _) hk_pos.le))
      hd_pos.le
  · unfold retractSimplex
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hk_pos)]
    rcases le_total s 1 with hs | hs
    · rw [max_eq_right (by linarith : 0 ≤ 1 - s), max_eq_left hs]
      ring
    · rw [max_eq_left (by linarith : 1 - s ≤ 0), max_eq_right hs, add_zero,
        div_self (by linarith)]

theorem retractSimplex_eq_self {A : Type*} [Fintype A] {σ : A → ℚ} (hσ : IsMixed σ) (a : A) :
    retractSimplex σ a = σ a := by
  unfold retractSimplex
  rw [hσ.2]
  norm_num

theorem retractSimplex_lip {A : Type*} [Fintype A] [Nonempty A]
    {x y : A → ℚ} (hy : ∀ a, 0 ≤ y a)
    {δ : ℚ} (hδ : ∀ a, |x a - y a| ≤ δ) (a : A) :
    |retractSimplex x a - retractSimplex y a| ≤ (2 + (Fintype.card A : ℚ)) * δ := by
  have hk_pos : (0 : ℚ) < (Fintype.card A : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := A)
  set sx := ∑ a' : A, x a'
  set sy := ∑ a' : A, y a'
  have hs_diff : |sx - sy| ≤ (Fintype.card A : ℚ) * δ := by
    calc |sx - sy| = |∑ a' : A, (x a' - y a')| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ a' : A, |x a' - y a'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a' : A, δ := Finset.sum_le_sum fun a' _ => hδ a'
      _ = (Fintype.card A : ℚ) * δ := by simp
  set nx := x a + max 0 (1 - sx) / (Fintype.card A : ℚ)
  set ny := y a + max 0 (1 - sy) / (Fintype.card A : ℚ)
  set dx := max 1 sx
  set dy := max 1 sy
  have hny_nn : 0 ≤ ny := add_nonneg (hy a) (div_nonneg (le_max_left 0 _) hk_pos.le)
  have hny_le : ny ≤ dy := by
    have hya_le : y a ≤ sy := Finset.single_le_sum (fun a' _ => hy a') (Finset.mem_univ a)
    have hk_ge1 : (1 : ℚ) ≤ (Fintype.card A : ℚ) := by
      exact_mod_cast Fintype.card_pos (α := A)
    rcases le_total sy 1 with hsy | hsy
    · have hdy : dy = 1 := max_eq_left hsy
      have hmax : max 0 (1 - sy) = 1 - sy := max_eq_right (by linarith)
      have hdiv : (1 - sy) / (Fintype.card A : ℚ) ≤ 1 - sy :=
        div_le_self (by linarith) hk_ge1
      dsimp [ny]
      rw [hdy, hmax]
      linarith
    · have hdy : dy = sy := max_eq_right hsy
      have hmax : max 0 (1 - sy) = 0 := max_eq_left (by linarith)
      dsimp [ny]
      rw [hdy, hmax, zero_div, add_zero]
      exact hya_le
  have hnum_diff : |nx - ny| ≤ 2 * δ := by
    have hsub : nx - ny =
        (x a - y a) + (max 0 (1 - sx) - max 0 (1 - sy)) / (Fintype.card A : ℚ) := by
      dsimp [nx, ny]; ring
    rw [hsub]
    calc |(x a - y a) + (max 0 (1 - sx) - max 0 (1 - sy)) / (Fintype.card A : ℚ)|
        ≤ |x a - y a| + |(max 0 (1 - sx) - max 0 (1 - sy)) / (Fintype.card A : ℚ)| :=
          abs_add_le _ _
      _ = |x a - y a| + |max 0 (1 - sx) - max 0 (1 - sy)| / (Fintype.card A : ℚ) := by
          rw [abs_div, abs_of_pos hk_pos]
      _ ≤ δ + |(1 - sx) - (1 - sy)| / (Fintype.card A : ℚ) :=
          add_le_add (hδ a) (div_le_div_of_nonneg_right (abs_max_zero_sub_le _ _) hk_pos.le)
      _ = δ + |sx - sy| / (Fintype.card A : ℚ) := by
          have : (1 - sx) - (1 - sy) = -(sx - sy) := by ring
          rw [this, abs_neg]
      _ ≤ δ + ((Fintype.card A : ℚ) * δ) / (Fintype.card A : ℚ) := by
          gcongr
      _ = 2 * δ := by
          rw [mul_div_cancel_left₀ _ (ne_of_gt hk_pos)]; ring
  have hden_diff : |dx - dy| ≤ (Fintype.card A : ℚ) * δ :=
    le_trans (abs_max_const_sub_le 1 sx sy) hs_diff
  have hmain := abs_div_sub_div_le (n₁ := nx) (n₂ := ny) (d₁ := dx) (d₂ := dy)
    hny_nn hny_le (le_max_left 1 sx) (le_max_left 1 sy)
  change |nx / dx - ny / dy| ≤ (2 + (Fintype.card A : ℚ)) * δ
  linarith

/-- A finite 2-player rational bimatrix game `(u₁, u₂)` over action types `A` and `B`. -/
structure BimatrixGame (A B : Type*) where
  /-- Player 1's rational payoff `u₁ a b`. -/
  u₁ : A → B → ℚ
  /-- Player 2's rational payoff `u₂ a b`. -/
  u₂ : A → B → ℚ

section GameDefs

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Player 1's expected payoff from pure action `a` against opponent distribution `σ₂`. -/
def eu₁Pure (G : BimatrixGame A B) (a : A) (σ₂ : B → ℚ) : ℚ :=
  ∑ b : B, σ₂ b * G.u₁ a b

/-- Player 2's expected payoff from pure action `b` against opponent distribution `σ₁`. -/
def eu₂Pure (G : BimatrixGame A B) (σ₁ : A → ℚ) (b : B) : ℚ :=
  ∑ a : A, σ₁ a * G.u₂ a b

/-- Player 1's expected payoff under mixed profile `(σ₁, σ₂)`. -/
def eu₁ (G : BimatrixGame A B) (σ₁ : A → ℚ) (σ₂ : B → ℚ) : ℚ :=
  ∑ a : A, σ₁ a * eu₁Pure G a σ₂

/-- Player 2's expected payoff under mixed profile `(σ₁, σ₂)`. -/
def eu₂ (G : BimatrixGame A B) (σ₁ : A → ℚ) (σ₂ : B → ℚ) : ℚ :=
  ∑ b : B, σ₂ b * eu₂Pure G σ₁ b

/-- `σ₁` is a **`γ`-best response** for Player 1 to opponent distribution `q₂` (note `q₂` need
not even sum to `1`, making this directly composable with Logical Inductor beliefs!). -/
def IsEpsBestResponse₁ (G : BimatrixGame A B) (q₂ : B → ℚ) (γ : ℚ) (σ₁ : A → ℚ) : Prop :=
  IsMixed σ₁ ∧ ∀ σ₁' : A → ℚ, IsMixed σ₁' → eu₁ G σ₁' q₂ ≤ eu₁ G σ₁ q₂ + γ

/-- `σ₂` is a **`γ`-best response** for Player 2 to opponent distribution `q₁`. -/
def IsEpsBestResponse₂ (G : BimatrixGame A B) (q₁ : A → ℚ) (γ : ℚ) (σ₂ : B → ℚ) : Prop :=
  IsMixed σ₂ ∧ ∀ σ₂' : B → ℚ, IsMixed σ₂' → eu₂ G q₁ σ₂' ≤ eu₂ G q₁ σ₂ + γ

/-- `(σ₁, σ₂)` is a rational **`ε`-Nash Equilibrium** of `G`. -/
def IsEpsNash (G : BimatrixGame A B) (ε : ℚ) (σ₁ : A → ℚ) (σ₂ : B → ℚ) : Prop :=
  IsEpsBestResponse₁ G σ₂ ε σ₁ ∧ IsEpsBestResponse₂ G σ₁ ε σ₂

/-- Pure-action deviation characterization of `IsEpsBestResponse₁`. -/
theorem isEpsBestResponse₁_of_pure {G : BimatrixGame A B} {q₂ : B → ℚ} {γ : ℚ} {σ₁ : A → ℚ}
    (hσ₁ : IsMixed σ₁) (hpure : ∀ a : A, eu₁Pure G a q₂ ≤ eu₁ G σ₁ q₂ + γ) :
    IsEpsBestResponse₁ G q₂ γ σ₁ := by
  refine ⟨hσ₁, fun σ₁' hσ₁' => ?_⟩
  unfold eu₁
  calc ∑ a : A, σ₁' a * eu₁Pure G a q₂
      ≤ ∑ a : A, σ₁' a * (eu₁ G σ₁ q₂ + γ) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpure a) (hσ₁'.1 a)
    _ = (∑ a : A, σ₁' a) * (eu₁ G σ₁ q₂ + γ) := (Finset.sum_mul _ _ _).symm
    _ = eu₁ G σ₁ q₂ + γ := by rw [hσ₁'.2, one_mul]

/-- Pure-action deviation characterization of `IsEpsBestResponse₂`. -/
theorem isEpsBestResponse₂_of_pure {G : BimatrixGame A B} {q₁ : A → ℚ} {γ : ℚ} {σ₂ : B → ℚ}
    (hσ₂ : IsMixed σ₂) (hpure : ∀ b : B, eu₂Pure G q₁ b ≤ eu₂ G q₁ σ₂ + γ) :
    IsEpsBestResponse₂ G q₁ γ σ₂ := by
  refine ⟨hσ₂, fun σ₂' hσ₂' => ?_⟩
  unfold eu₂
  calc ∑ b : B, σ₂' b * eu₂Pure G q₁ b
      ≤ ∑ b : B, σ₂' b * (eu₂ G q₁ σ₂ + γ) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpure b) (hσ₂'.1 b)
    _ = (∑ b : B, σ₂' b) * (eu₂ G q₁ σ₂ + γ) := (Finset.sum_mul _ _ _).symm
    _ = eu₂ G q₁ σ₂ + γ := by rw [hσ₂'.2, one_mul]

/-- Uniform payoff bound for a finite bimatrix game `G`: `M ≥ 1` with `|u₁|, |u₂| ≤ M`. -/
def payoffBound (G : BimatrixGame A B) : ℚ :=
  1 + ∑ a : A, ∑ b : B, (|G.u₁ a b| + |G.u₂ a b|)

theorem one_le_payoffBound (G : BimatrixGame A B) : 1 ≤ payoffBound G := by
  unfold payoffBound
  have hnn : 0 ≤ ∑ a : A, ∑ b : B, (|G.u₁ a b| + |G.u₂ a b|) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem abs_u₁_le_payoffBound (G : BimatrixGame A B) (a : A) (b : B) :
    |G.u₁ a b| ≤ payoffBound G := by
  unfold payoffBound
  have h1 : |G.u₁ a b| ≤ |G.u₁ a b| + |G.u₂ a b| := by linarith [abs_nonneg (G.u₂ a b)]
  have h2 : |G.u₁ a b| + |G.u₂ a b| ≤ ∑ b' : B, (|G.u₁ a b'| + |G.u₂ a b'|) :=
    Finset.single_le_sum (f := fun b' => |G.u₁ a b'| + |G.u₂ a b'|)
      (fun _ _ => by positivity) (Finset.mem_univ b)
  have h3 : ∑ b' : B, (|G.u₁ a b'| + |G.u₂ a b'|) ≤
      ∑ a' : A, ∑ b' : B, (|G.u₁ a' b'| + |G.u₂ a' b'|) :=
    Finset.single_le_sum (f := fun a' => ∑ b' : B, (|G.u₁ a' b'| + |G.u₂ a' b'|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a)
  linarith

theorem abs_u₂_le_payoffBound (G : BimatrixGame A B) (a : A) (b : B) :
    |G.u₂ a b| ≤ payoffBound G := by
  unfold payoffBound
  have h1 : |G.u₂ a b| ≤ |G.u₁ a b| + |G.u₂ a b| := by linarith [abs_nonneg (G.u₁ a b)]
  have h2 : |G.u₁ a b| + |G.u₂ a b| ≤ ∑ b' : B, (|G.u₁ a b'| + |G.u₂ a b'|) :=
    Finset.single_le_sum (f := fun b' => |G.u₁ a b'| + |G.u₂ a b'|)
      (fun _ _ => by positivity) (Finset.mem_univ b)
  have h3 : ∑ b' : B, (|G.u₁ a b'| + |G.u₂ a b'|) ≤
      ∑ a' : A, ∑ b' : B, (|G.u₁ a' b'| + |G.u₂ a' b'|) :=
    Finset.single_le_sum (f := fun a' => ∑ b' : B, (|G.u₁ a' b'| + |G.u₂ a' b'|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a)
  linarith

/-- Payoff bound on `eu₁Pure`. -/
theorem abs_eu₁Pure_le (G : BimatrixGame A B) (a : A) {σ₂ : B → ℚ} (hσ₂ : IsMixed σ₂) :
    |eu₁Pure G a σ₂| ≤ payoffBound G := by
  unfold eu₁Pure
  calc |∑ b : B, σ₂ b * G.u₁ a b|
      ≤ ∑ b : B, |σ₂ b * G.u₁ a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : B, σ₂ b * |G.u₁ a b| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [abs_mul, abs_of_nonneg (hσ₂.1 b)]
    _ ≤ ∑ b : B, σ₂ b * payoffBound G :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (abs_u₁_le_payoffBound G a b) (hσ₂.1 b)
    _ = (∑ b : B, σ₂ b) * payoffBound G := (Finset.sum_mul _ _ _).symm
    _ = payoffBound G := by rw [hσ₂.2, one_mul]

/-- Payoff bound on `eu₂Pure`. -/
theorem abs_eu₂Pure_le (G : BimatrixGame A B) {σ₁ : A → ℚ} (hσ₁ : IsMixed σ₁) (b : B) :
    |eu₂Pure G σ₁ b| ≤ payoffBound G := by
  unfold eu₂Pure
  calc |∑ a : A, σ₁ a * G.u₂ a b|
      ≤ ∑ a : A, |σ₁ a * G.u₂ a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, σ₁ a * |G.u₂ a b| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (hσ₁.1 a)]
    _ ≤ ∑ a : A, σ₁ a * payoffBound G :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (abs_u₂_le_payoffBound G a b) (hσ₁.1 a)
    _ = (∑ a : A, σ₁ a) * payoffBound G := (Finset.sum_mul _ _ _).symm
    _ = payoffBound G := by rw [hσ₁.2, one_mul]

/-- Payoff bound on `eu₁`. -/
theorem abs_eu₁_le (G : BimatrixGame A B) {σ₁ : A → ℚ} {σ₂ : B → ℚ}
    (hσ₁ : IsMixed σ₁) (hσ₂ : IsMixed σ₂) :
    |eu₁ G σ₁ σ₂| ≤ payoffBound G := by
  unfold eu₁
  calc |∑ a : A, σ₁ a * eu₁Pure G a σ₂|
      ≤ ∑ a : A, |σ₁ a * eu₁Pure G a σ₂| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, σ₁ a * |eu₁Pure G a σ₂| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (hσ₁.1 a)]
    _ ≤ ∑ a : A, σ₁ a * payoffBound G :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (abs_eu₁Pure_le G a hσ₂) (hσ₁.1 a)
    _ = (∑ a : A, σ₁ a) * payoffBound G := (Finset.sum_mul _ _ _).symm
    _ = payoffBound G := by rw [hσ₁.2, one_mul]

/-- Payoff bound on `eu₂`. -/
theorem abs_eu₂_le (G : BimatrixGame A B) {σ₁ : A → ℚ} {σ₂ : B → ℚ}
    (hσ₁ : IsMixed σ₁) (hσ₂ : IsMixed σ₂) :
    |eu₂ G σ₁ σ₂| ≤ payoffBound G := by
  unfold eu₂
  calc |∑ b : B, σ₂ b * eu₂Pure G σ₁ b|
      ≤ ∑ b : B, |σ₂ b * eu₂Pure G σ₁ b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : B, σ₂ b * |eu₂Pure G σ₁ b| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [abs_mul, abs_of_nonneg (hσ₂.1 b)]
    _ ≤ ∑ b : B, σ₂ b * payoffBound G :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (abs_eu₂Pure_le G hσ₁ b) (hσ₂.1 b)
    _ = (∑ b : B, σ₂ b) * payoffBound G := (Finset.sum_mul _ _ _).symm
    _ = payoffBound G := by rw [hσ₂.2, one_mul]

/-- Sensitivity of `eu₁Pure` to opponent belief perturbation (even if `q₂` does not sum to `1`!). -/
theorem abs_eu₁Pure_sub_le (G : BimatrixGame A B) (a : A) (q₂ q₂' : B → ℚ) {δ : ℚ}
    (hδ : ∀ b, |q₂ b - q₂' b| ≤ δ) :
    |eu₁Pure G a q₂ - eu₁Pure G a q₂'| ≤ (Fintype.card B : ℚ) * payoffBound G * δ := by
  unfold eu₁Pure
  rw [← Finset.sum_sub_distrib]
  calc |∑ b : B, (q₂ b * G.u₁ a b - q₂' b * G.u₁ a b)|
      ≤ ∑ b : B, |q₂ b * G.u₁ a b - q₂' b * G.u₁ a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : B, |q₂ b - q₂' b| * |G.u₁ a b| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← sub_mul, abs_mul]
    _ ≤ ∑ _b : B, (δ * payoffBound G) := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul (hδ b) (abs_u₁_le_payoffBound G a b) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hδ b))
    _ = (Fintype.card B : ℚ) * payoffBound G * δ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Sensitivity of `eu₂Pure` to opponent belief perturbation. -/
theorem abs_eu₂Pure_sub_le (G : BimatrixGame A B) (q₁ q₁' : A → ℚ) (b : B) {δ : ℚ}
    (hδ : ∀ a, |q₁ a - q₁' a| ≤ δ) :
    |eu₂Pure G q₁ b - eu₂Pure G q₁' b| ≤ (Fintype.card A : ℚ) * payoffBound G * δ := by
  unfold eu₂Pure
  rw [← Finset.sum_sub_distrib]
  calc |∑ a : A, (q₁ a * G.u₂ a b - q₁' a * G.u₂ a b)|
      ≤ ∑ a : A, |q₁ a * G.u₂ a b - q₁' a * G.u₂ a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, |q₁ a - q₁' a| * |G.u₂ a b| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← sub_mul, abs_mul]
    _ ≤ ∑ _a : A, (δ * payoffBound G) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul (hδ a) (abs_u₂_le_payoffBound G a b) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hδ a))
    _ = (Fintype.card A : ℚ) * payoffBound G * δ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Sensitivity of `eu₁` to opponent belief perturbation (`σ₁ ∈ Δ_A`, `q₂, q₂'` arbitrary). -/
theorem abs_eu₁_sub_right_le (G : BimatrixGame A B) {σ₁ : A → ℚ} (hσ₁ : IsMixed σ₁)
    (q₂ q₂' : B → ℚ) {δ : ℚ} (hδ : ∀ b, |q₂ b - q₂' b| ≤ δ) :
    |eu₁ G σ₁ q₂ - eu₁ G σ₁ q₂'| ≤ (Fintype.card B : ℚ) * payoffBound G * δ := by
  unfold eu₁
  rw [← Finset.sum_sub_distrib]
  calc |∑ a : A, (σ₁ a * eu₁Pure G a q₂ - σ₁ a * eu₁Pure G a q₂')|
      ≤ ∑ a : A, |σ₁ a * eu₁Pure G a q₂ - σ₁ a * eu₁Pure G a q₂'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, σ₁ a * |eu₁Pure G a q₂ - eu₁Pure G a q₂'| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hσ₁.1 a)]
    _ ≤ ∑ a : A, σ₁ a * ((Fintype.card B : ℚ) * payoffBound G * δ) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (abs_eu₁Pure_sub_le G a q₂ q₂' hδ) (hσ₁.1 a)
    _ = (∑ a : A, σ₁ a) * ((Fintype.card B : ℚ) * payoffBound G * δ) :=
        (Finset.sum_mul _ _ _).symm
    _ = (Fintype.card B : ℚ) * payoffBound G * δ := by rw [hσ₁.2, one_mul]

/-- Sensitivity of `eu₂` to opponent belief perturbation (`σ₂ ∈ Δ_B`, `q₁, q₁'` arbitrary). -/
theorem abs_eu₂_sub_left_le (G : BimatrixGame A B) (q₁ q₁' : A → ℚ) {σ₂ : B → ℚ}
    (hσ₂ : IsMixed σ₂) {δ : ℚ} (hδ : ∀ a, |q₁ a - q₁' a| ≤ δ) :
    |eu₂ G q₁ σ₂ - eu₂ G q₁' σ₂| ≤ (Fintype.card A : ℚ) * payoffBound G * δ := by
  unfold eu₂
  rw [← Finset.sum_sub_distrib]
  calc |∑ b : B, (σ₂ b * eu₂Pure G q₁ b - σ₂ b * eu₂Pure G q₁' b)|
      ≤ ∑ b : B, |σ₂ b * eu₂Pure G q₁ b - σ₂ b * eu₂Pure G q₁' b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : B, σ₂ b * |eu₂Pure G q₁ b - eu₂Pure G q₁' b| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hσ₂.1 b)]
    _ ≤ ∑ b : B, σ₂ b * ((Fintype.card A : ℚ) * payoffBound G * δ) :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (abs_eu₂Pure_sub_le G q₁ q₁' b hδ) (hσ₂.1 b)
    _ = (∑ b : B, σ₂ b) * ((Fintype.card A : ℚ) * payoffBound G * δ) :=
        (Finset.sum_mul _ _ _).symm
    _ = (Fintype.card A : ℚ) * payoffBound G * δ := by rw [hσ₂.2, one_mul]

/-- Joint Lipschitz bound for `eu₁` on `Δ_A × Δ_B`. -/
theorem abs_eu₁_sub_le (G : BimatrixGame A B) {σ₁ σ₁' : A → ℚ} {σ₂ σ₂' : B → ℚ}
    (hσ₁ : IsMixed σ₁) (hσ₂' : IsMixed σ₂') {δ : ℚ}
    (hδ₁ : ∀ a, |σ₁ a - σ₁' a| ≤ δ) (hδ₂ : ∀ b, |σ₂ b - σ₂' b| ≤ δ) :
    |eu₁ G σ₁ σ₂ - eu₁ G σ₁' σ₂'| ≤
      ((Fintype.card A : ℚ) + (Fintype.card B : ℚ)) * payoffBound G * δ := by
  have h1 := abs_eu₁_sub_right_le G hσ₁ σ₂ σ₂' hδ₂
  have h2 : |eu₁ G σ₁ σ₂' - eu₁ G σ₁' σ₂'| ≤ (Fintype.card A : ℚ) * payoffBound G * δ := by
    unfold eu₁
    rw [← Finset.sum_sub_distrib]
    calc |∑ a : A, (σ₁ a * eu₁Pure G a σ₂' - σ₁' a * eu₁Pure G a σ₂')|
        ≤ ∑ a : A, |σ₁ a * eu₁Pure G a σ₂' - σ₁' a * eu₁Pure G a σ₂'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : A, |σ₁ a - σ₁' a| * |eu₁Pure G a σ₂'| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← sub_mul, abs_mul]
      _ ≤ ∑ _a : A, (δ * payoffBound G) := by
          refine Finset.sum_le_sum fun a _ => ?_
          exact mul_le_mul (hδ₁ a) (abs_eu₁Pure_le G a hσ₂') (abs_nonneg _)
            (le_trans (abs_nonneg _) (hδ₁ a))
      _ = (Fintype.card A : ℚ) * payoffBound G * δ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have htri : |eu₁ G σ₁ σ₂ - eu₁ G σ₁' σ₂'| ≤
      |eu₁ G σ₁ σ₂ - eu₁ G σ₁ σ₂'| + |eu₁ G σ₁ σ₂' - eu₁ G σ₁' σ₂'| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (eu₁ G σ₁ σ₂ - eu₁ G σ₁ σ₂') (eu₁ G σ₁ σ₂' - eu₁ G σ₁' σ₂')
  linarith

/-- Joint Lipschitz bound for `eu₂` on `Δ_A × Δ_B`. -/
theorem abs_eu₂_sub_le (G : BimatrixGame A B) {σ₁ σ₁' : A → ℚ} {σ₂ σ₂' : B → ℚ}
    (hσ₁' : IsMixed σ₁') (hσ₂ : IsMixed σ₂) {δ : ℚ}
    (hδ₁ : ∀ a, |σ₁ a - σ₁' a| ≤ δ) (hδ₂ : ∀ b, |σ₂ b - σ₂' b| ≤ δ) :
    |eu₂ G σ₁ σ₂ - eu₂ G σ₁' σ₂'| ≤
      ((Fintype.card A : ℚ) + (Fintype.card B : ℚ)) * payoffBound G * δ := by
  have h1 := abs_eu₂_sub_left_le G σ₁ σ₁' hσ₂ hδ₁
  have h2 : |eu₂ G σ₁' σ₂ - eu₂ G σ₁' σ₂'| ≤ (Fintype.card B : ℚ) * payoffBound G * δ := by
    unfold eu₂
    rw [← Finset.sum_sub_distrib]
    calc |∑ b : B, (σ₂ b * eu₂Pure G σ₁' b - σ₂' b * eu₂Pure G σ₁' b)|
        ≤ ∑ b : B, |σ₂ b * eu₂Pure G σ₁' b - σ₂' b * eu₂Pure G σ₁' b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : B, |σ₂ b - σ₂' b| * |eu₂Pure G σ₁' b| := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← sub_mul, abs_mul]
      _ ≤ ∑ _b : B, (δ * payoffBound G) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact mul_le_mul (hδ₂ b) (abs_eu₂Pure_le G hσ₁' b) (abs_nonneg _)
            (le_trans (abs_nonneg _) (hδ₂ b))
      _ = (Fintype.card B : ℚ) * payoffBound G * δ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have htri : |eu₂ G σ₁ σ₂ - eu₂ G σ₁' σ₂'| ≤
      |eu₂ G σ₁ σ₂ - eu₂ G σ₁' σ₂| + |eu₂ G σ₁' σ₂ - eu₂ G σ₁' σ₂'| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (eu₂ G σ₁ σ₂ - eu₂ G σ₁' σ₂) (eu₂ G σ₁' σ₂ - eu₂ G σ₁' σ₂')
  linarith

/-! ### Nash's 1951 Continuous Update Map over `ℚ` -/

/-- Player 1's positive deviation gain `g₁(a) = max 0 (eu₁(a, σ₂) - eu₁(σ₁, σ₂))`. -/
def nashGain₁ (G : BimatrixGame A B) (σ₁ : A → ℚ) (σ₂ : B → ℚ) (a : A) : ℚ :=
  max 0 (eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂)

/-- Player 2's positive deviation gain `g₂(b) = max 0 (eu₂(σ₁, b) - eu₂(σ₁, σ₂))`. -/
def nashGain₂ (G : BimatrixGame A B) (σ₁ : A → ℚ) (σ₂ : B → ℚ) (b : B) : ℚ :=
  max 0 (eu₂Pure G σ₁ b - eu₂ G σ₁ σ₂)

/-- Nash's 1951 continuous update map for Player 1 on `Δ_A × Δ_B`. -/
def nashMap₁ (G : BimatrixGame A B) (σ₁ : A → ℚ) (σ₂ : B → ℚ) (a : A) : ℚ :=
  (σ₁ a + nashGain₁ G σ₁ σ₂ a) / (1 + ∑ a' : A, nashGain₁ G σ₁ σ₂ a')

/-- Nash's 1951 continuous update map for Player 2 on `Δ_A × Δ_B`. -/
def nashMap₂ (G : BimatrixGame A B) (σ₁ : A → ℚ) (σ₂ : B → ℚ) (b : B) : ℚ :=
  (σ₂ b + nashGain₂ G σ₁ σ₂ b) / (1 + ∑ b' : B, nashGain₂ G σ₁ σ₂ b')

theorem nashMap₁_isMixed (G : BimatrixGame A B) {σ₁ : A → ℚ} (hσ₁ : IsMixed σ₁) (σ₂ : B → ℚ) :
    IsMixed (nashMap₁ G σ₁ σ₂) := by
  have hgnn : ∀ a, 0 ≤ nashGain₁ G σ₁ σ₂ a := fun _ => le_max_left 0 _
  have hsum_nn : 0 ≤ ∑ a' : A, nashGain₁ G σ₁ σ₂ a' := Finset.sum_nonneg fun a _ => hgnn a
  have hden_pos : 0 < 1 + ∑ a' : A, nashGain₁ G σ₁ σ₂ a' := by linarith
  refine ⟨fun a => div_nonneg (add_nonneg (hσ₁.1 a) (hgnn a)) hden_pos.le, ?_⟩
  unfold nashMap₁
  rw [← Finset.sum_div, Finset.sum_add_distrib, hσ₁.2, div_self (ne_of_gt hden_pos)]

theorem nashMap₂_isMixed (G : BimatrixGame A B) (σ₁ : A → ℚ) {σ₂ : B → ℚ} (hσ₂ : IsMixed σ₂) :
    IsMixed (nashMap₂ G σ₁ σ₂) := by
  have hgnn : ∀ b, 0 ≤ nashGain₂ G σ₁ σ₂ b := fun _ => le_max_left 0 _
  have hsum_nn : 0 ≤ ∑ b' : B, nashGain₂ G σ₁ σ₂ b' := Finset.sum_nonneg fun b _ => hgnn b
  have hden_pos : 0 < 1 + ∑ b' : B, nashGain₂ G σ₁ σ₂ b' := by linarith
  refine ⟨fun b => div_nonneg (add_nonneg (hσ₂.1 b) (hgnn b)) hden_pos.le, ?_⟩
  unfold nashMap₂
  rw [← Finset.sum_div, Finset.sum_add_distrib, hσ₂.2, div_self (ne_of_gt hden_pos)]

/-- Lipschitz constant of `nashGain₁` on `Δ_A × Δ_B`. -/
theorem nashGain₁_lip (G : BimatrixGame A B) {σ₁ σ₁' : A → ℚ} {σ₂ σ₂' : B → ℚ}
    (hσ₁ : IsMixed σ₁) (hσ₂' : IsMixed σ₂') {δ : ℚ}
    (hδ₁ : ∀ a, |σ₁ a - σ₁' a| ≤ δ) (hδ₂ : ∀ b, |σ₂ b - σ₂' b| ≤ δ) (a : A) :
    |nashGain₁ G σ₁ σ₂ a - nashGain₁ G σ₁' σ₂' a| ≤
      ((Fintype.card A : ℚ) + 2 * (Fintype.card B : ℚ)) * payoffBound G * δ := by
  unfold nashGain₁
  have h1 := abs_max_zero_sub_le (eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂) (eu₁Pure G a σ₂' - eu₁ G σ₁' σ₂')
  have hsub : (eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂) - (eu₁Pure G a σ₂' - eu₁ G σ₁' σ₂') =
      (eu₁Pure G a σ₂ - eu₁Pure G a σ₂') - (eu₁ G σ₁ σ₂ - eu₁ G σ₁' σ₂') := by ring
  rw [hsub] at h1
  have h2 := abs_sub (eu₁Pure G a σ₂ - eu₁Pure G a σ₂') (eu₁ G σ₁ σ₂ - eu₁ G σ₁' σ₂')
  have h3 := abs_eu₁Pure_sub_le G a σ₂ σ₂' hδ₂
  have h4 := abs_eu₁_sub_le G hσ₁ hσ₂' hδ₁ hδ₂
  linarith

/-- Lipschitz constant of `nashGain₂` on `Δ_A × Δ_B`. -/
theorem nashGain₂_lip (G : BimatrixGame A B) {σ₁ σ₁' : A → ℚ} {σ₂ σ₂' : B → ℚ}
    (hσ₁' : IsMixed σ₁') (hσ₂ : IsMixed σ₂) {δ : ℚ}
    (hδ₁ : ∀ a, |σ₁ a - σ₁' a| ≤ δ) (hδ₂ : ∀ b, |σ₂ b - σ₂' b| ≤ δ) (b : B) :
    |nashGain₂ G σ₁ σ₂ b - nashGain₂ G σ₁' σ₂' b| ≤
      (2 * (Fintype.card A : ℚ) + (Fintype.card B : ℚ)) * payoffBound G * δ := by
  unfold nashGain₂
  have h1 := abs_max_zero_sub_le (eu₂Pure G σ₁ b - eu₂ G σ₁ σ₂) (eu₂Pure G σ₁' b - eu₂ G σ₁' σ₂')
  have hsub : (eu₂Pure G σ₁ b - eu₂ G σ₁ σ₂) - (eu₂Pure G σ₁' b - eu₂ G σ₁' σ₂') =
      (eu₂Pure G σ₁ b - eu₂Pure G σ₁' b) - (eu₂ G σ₁ σ₂ - eu₂ G σ₁' σ₂') := by ring
  rw [hsub] at h1
  have h2 := abs_sub (eu₂Pure G σ₁ b - eu₂Pure G σ₁' b) (eu₂ G σ₁ σ₂ - eu₂ G σ₁' σ₂')
  have h3 := abs_eu₂Pure_sub_le G σ₁ σ₁' b hδ₁
  have h4 := abs_eu₂_sub_le G hσ₁' hσ₂ hδ₁ hδ₂
  linarith

/-- Lipschitz bound for `nashMap₁` on `Δ_A × Δ_B`. -/
theorem nashMap₁_lip (G : BimatrixGame A B) {σ₁ σ₁' : A → ℚ} {σ₂ σ₂' : B → ℚ}
    (hσ₁ : IsMixed σ₁) (hσ₁' : IsMixed σ₁') (hσ₂' : IsMixed σ₂') {δ : ℚ}
    (hδ₁ : ∀ a, |σ₁ a - σ₁' a| ≤ δ) (hδ₂ : ∀ b, |σ₂ b - σ₂' b| ≤ δ) (a : A) :
    |nashMap₁ G σ₁ σ₂ a - nashMap₁ G σ₁' σ₂' a| ≤
      (1 + (1 + (Fintype.card A : ℚ)) *
        ((Fintype.card A : ℚ) + 2 * (Fintype.card B : ℚ)) * payoffBound G) * δ := by
  set lg := ((Fintype.card A : ℚ) + 2 * (Fintype.card B : ℚ)) * payoffBound G
  have hglip : ∀ a', |nashGain₁ G σ₁ σ₂ a' - nashGain₁ G σ₁' σ₂' a'| ≤ lg * δ :=
    nashGain₁_lip G hσ₁ hσ₂' hδ₁ hδ₂
  set n₁ := σ₁ a + nashGain₁ G σ₁ σ₂ a
  set n₂ := σ₁' a + nashGain₁ G σ₁' σ₂' a
  set d₁ := 1 + ∑ a' : A, nashGain₁ G σ₁ σ₂ a'
  set d₂ := 1 + ∑ a' : A, nashGain₁ G σ₁' σ₂' a'
  have hgnn₁ : ∀ a', 0 ≤ nashGain₁ G σ₁ σ₂ a' := fun _ => le_max_left 0 _
  have hgnn₂ : ∀ a', 0 ≤ nashGain₁ G σ₁' σ₂' a' := fun _ => le_max_left 0 _
  have hd₁ : 1 ≤ d₁ := by
    have : 0 ≤ ∑ a' : A, nashGain₁ G σ₁ σ₂ a' := Finset.sum_nonneg fun a' _ => hgnn₁ a'
    linarith
  have hd₂ : 1 ≤ d₂ := by
    have : 0 ≤ ∑ a' : A, nashGain₁ G σ₁' σ₂' a' := Finset.sum_nonneg fun a' _ => hgnn₂ a'
    linarith
  have hn₂_nn : 0 ≤ n₂ := add_nonneg (hσ₁'.1 a) (hgnn₂ a)
  have hn₂_le : n₂ ≤ d₂ := by
    have ha_le : σ₁' a ≤ 1 := hσ₁'.le_one a
    have hg_le : nashGain₁ G σ₁' σ₂' a ≤ ∑ a' : A, nashGain₁ G σ₁' σ₂' a' :=
      Finset.single_le_sum (fun a' _ => hgnn₂ a') (Finset.mem_univ a)
    linarith
  have hnum : |n₁ - n₂| ≤ δ + lg * δ := by
    have hsub : n₁ - n₂ = (σ₁ a - σ₁' a) + (nashGain₁ G σ₁ σ₂ a - nashGain₁ G σ₁' σ₂' a) := by
      dsimp [n₁, n₂]; ring
    rw [hsub]
    calc |(σ₁ a - σ₁' a) + (nashGain₁ G σ₁ σ₂ a - nashGain₁ G σ₁' σ₂' a)|
        ≤ |σ₁ a - σ₁' a| + |nashGain₁ G σ₁ σ₂ a - nashGain₁ G σ₁' σ₂' a| := abs_add_le _ _
      _ ≤ δ + lg * δ := add_le_add (hδ₁ a) (hglip a)
  have hden : |d₁ - d₂| ≤ (Fintype.card A : ℚ) * (lg * δ) := by
    have hsub : d₁ - d₂ = ∑ a' : A, (nashGain₁ G σ₁ σ₂ a' - nashGain₁ G σ₁' σ₂' a') := by
      dsimp [d₁, d₂]; rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc |∑ a' : A, (nashGain₁ G σ₁ σ₂ a' - nashGain₁ G σ₁' σ₂' a')|
        ≤ ∑ a' : A, |nashGain₁ G σ₁ σ₂ a' - nashGain₁ G σ₁' σ₂' a'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a' : A, (lg * δ) := Finset.sum_le_sum fun a' _ => hglip a'
      _ = (Fintype.card A : ℚ) * (lg * δ) := by simp
  have hmain := abs_div_sub_div_le (n₁ := n₁) (n₂ := n₂) (d₁ := d₁) (d₂ := d₂)
    hn₂_nn hn₂_le hd₁ hd₂
  change |n₁ / d₁ - n₂ / d₂| ≤ _
  have hrhs : δ + lg * δ + (Fintype.card A : ℚ) * (lg * δ) =
      (1 + (1 + (Fintype.card A : ℚ)) *
        ((Fintype.card A : ℚ) + 2 * (Fintype.card B : ℚ)) * payoffBound G) * δ := by
    dsimp [lg]; ring
  linarith

/-- Lipschitz bound for `nashMap₂` on `Δ_A × Δ_B`. -/
theorem nashMap₂_lip (G : BimatrixGame A B) {σ₁ σ₁' : A → ℚ} {σ₂ σ₂' : B → ℚ}
    (hσ₁' : IsMixed σ₁') (hσ₂ : IsMixed σ₂) (hσ₂' : IsMixed σ₂') {δ : ℚ}
    (hδ₁ : ∀ a, |σ₁ a - σ₁' a| ≤ δ) (hδ₂ : ∀ b, |σ₂ b - σ₂' b| ≤ δ) (b : B) :
    |nashMap₂ G σ₁ σ₂ b - nashMap₂ G σ₁' σ₂' b| ≤
      (1 + (1 + (Fintype.card B : ℚ)) *
        (2 * (Fintype.card A : ℚ) + (Fintype.card B : ℚ)) * payoffBound G) * δ := by
  set lg := (2 * (Fintype.card A : ℚ) + (Fintype.card B : ℚ)) * payoffBound G
  have hglip : ∀ b', |nashGain₂ G σ₁ σ₂ b' - nashGain₂ G σ₁' σ₂' b'| ≤ lg * δ :=
    nashGain₂_lip G hσ₁' hσ₂ hδ₁ hδ₂
  set n₁ := σ₂ b + nashGain₂ G σ₁ σ₂ b
  set n₂ := σ₂' b + nashGain₂ G σ₁' σ₂' b
  set d₁ := 1 + ∑ b' : B, nashGain₂ G σ₁ σ₂ b'
  set d₂ := 1 + ∑ b' : B, nashGain₂ G σ₁' σ₂' b'
  have hgnn₁ : ∀ b', 0 ≤ nashGain₂ G σ₁ σ₂ b' := fun _ => le_max_left 0 _
  have hgnn₂ : ∀ b', 0 ≤ nashGain₂ G σ₁' σ₂' b' := fun _ => le_max_left 0 _
  have hd₁ : 1 ≤ d₁ := by
    have : 0 ≤ ∑ b' : B, nashGain₂ G σ₁ σ₂ b' := Finset.sum_nonneg fun b' _ => hgnn₁ b'
    linarith
  have hd₂ : 1 ≤ d₂ := by
    have : 0 ≤ ∑ b' : B, nashGain₂ G σ₁' σ₂' b' := Finset.sum_nonneg fun b' _ => hgnn₂ b'
    linarith
  have hn₂_nn : 0 ≤ n₂ := add_nonneg (hσ₂'.1 b) (hgnn₂ b)
  have hn₂_le : n₂ ≤ d₂ := by
    have hb_le : σ₂' b ≤ 1 := hσ₂'.le_one b
    have hg_le : nashGain₂ G σ₁' σ₂' b ≤ ∑ b' : B, nashGain₂ G σ₁' σ₂' b' :=
      Finset.single_le_sum (fun b' _ => hgnn₂ b') (Finset.mem_univ b)
    linarith
  have hnum : |n₁ - n₂| ≤ δ + lg * δ := by
    have hsub : n₁ - n₂ = (σ₂ b - σ₂' b) + (nashGain₂ G σ₁ σ₂ b - nashGain₂ G σ₁' σ₂' b) := by
      dsimp [n₁, n₂]; ring
    rw [hsub]
    calc |(σ₂ b - σ₂' b) + (nashGain₂ G σ₁ σ₂ b - nashGain₂ G σ₁' σ₂' b)|
        ≤ |σ₂ b - σ₂' b| + |nashGain₂ G σ₁ σ₂ b - nashGain₂ G σ₁' σ₂' b| := abs_add_le _ _
      _ ≤ δ + lg * δ := add_le_add (hδ₂ b) (hglip b)
  have hden : |d₁ - d₂| ≤ (Fintype.card B : ℚ) * (lg * δ) := by
    have hsub : d₁ - d₂ = ∑ b' : B, (nashGain₂ G σ₁ σ₂ b' - nashGain₂ G σ₁' σ₂' b') := by
      dsimp [d₁, d₂]; rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc |∑ b' : B, (nashGain₂ G σ₁ σ₂ b' - nashGain₂ G σ₁' σ₂' b')|
        ≤ ∑ b' : B, |nashGain₂ G σ₁ σ₂ b' - nashGain₂ G σ₁' σ₂' b'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b' : B, (lg * δ) := Finset.sum_le_sum fun b' _ => hglip b'
      _ = (Fintype.card B : ℚ) * (lg * δ) := by simp
  have hmain := abs_div_sub_div_le (n₁ := n₁) (n₂ := n₂) (d₁ := d₁) (d₂ := d₂)
    hn₂_nn hn₂_le hd₁ hd₂
  change |n₁ / d₁ - n₂ / d₂| ≤ _
  have hrhs : δ + lg * δ + (Fintype.card B : ℚ) * (lg * δ) =
      (1 + (1 + (Fintype.card B : ℚ)) *
        (2 * (Fintype.card A : ℚ) + (Fintype.card B : ℚ)) * payoffBound G) * δ := by
    dsimp [lg]; ring
  linarith

/-- **Quantitative Nash Fixed-Point-to-Best-Response Bound (Player 1)**:
If `|nashMap₁ G σ₁ σ₂ a - σ₁ a| ≤ γ` for all `a`, then for every `a₀ : A`,
`(nashGain₁ G σ₁ σ₂ a₀)^2 ≤ γ * (1 + 2 * M * |A|) * (4 * M * |A|)`! -/
theorem nashGain₁_sq_le_of_approx_fix (G : BimatrixGame A B) {σ₁ : A → ℚ} {σ₂ : B → ℚ}
    (hσ₁ : IsMixed σ₁) (hσ₂ : IsMixed σ₂) {γ : ℚ} (hγ : 0 ≤ γ)
    (hfix : ∀ a, |nashMap₁ G σ₁ σ₂ a - σ₁ a| ≤ γ) (a₀ : A) :
    (nashGain₁ G σ₁ σ₂ a₀) ^ 2 ≤
      γ * (1 + 2 * payoffBound G * (Fintype.card A : ℚ)) *
        (4 * payoffBound G * (Fintype.card A : ℚ)) := by
  classical
  set M := payoffBound G
  set g := nashGain₁ G σ₁ σ₂
  set Gsum := ∑ a : A, g a
  have hM : 1 ≤ M := one_le_payoffBound G
  have hgnn : ∀ a, 0 ≤ g a := fun _ => le_max_left 0 _
  have hgle : ∀ a, g a ≤ 2 * M := fun a => by
    have h1 := (abs_le.mp (abs_eu₁Pure_le G a hσ₂)).2
    have h2 := (abs_le.mp (abs_eu₁_le G hσ₁ hσ₂)).1
    exact max_le (by linarith) (by linarith)
  have hGsum_nn : 0 ≤ Gsum := Finset.sum_nonneg fun a _ => hgnn a
  have hGsum_le : Gsum ≤ 2 * M * (Fintype.card A : ℚ) := by
    calc Gsum ≤ ∑ _a : A, (2 * M) := Finset.sum_le_sum fun a _ => hgle a
      _ = 2 * M * (Fintype.card A : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hden_pos : 0 < 1 + Gsum := by linarith
  -- Step 1: `|g a - σ₁ a * Gsum| ≤ γ * (1 + Gsum)` for every `a : A`.
  have hstep : ∀ a, |g a - σ₁ a * Gsum| ≤ γ * (1 + Gsum) := by
    intro a
    have h1 := hfix a
    have hid : nashMap₁ G σ₁ σ₂ a - σ₁ a = (g a - σ₁ a * Gsum) / (1 + Gsum) := by
      change (σ₁ a + g a) / (1 + Gsum) - σ₁ a = (g a - σ₁ a * Gsum) / (1 + Gsum)
      field_simp [ne_of_gt hden_pos]
      ring
    rw [hid, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos] at h1
    exact h1
  -- Step 2: Split `Finset.univ` into `Aneg` (`eu₁Pure ≤ eu₁`) and `Apos` (`eu₁ < eu₁Pure`).
  let Aneg := Finset.univ.filter fun a : A => eu₁Pure G a σ₂ ≤ eu₁ G σ₁ σ₂
  let Apos := Finset.univ.filter fun a : A => ¬ eu₁Pure G a σ₂ ≤ eu₁ G σ₁ σ₂
  have hg_neg : ∀ a ∈ Aneg, g a = 0 := by
    intro a ha
    have hle : eu₁Pure G a σ₂ ≤ eu₁ G σ₁ σ₂ := (Finset.mem_filter.mp ha).2
    exact max_eq_left (by linarith)
  have hg_pos : ∀ a ∈ Apos, g a = eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂ := by
    intro a ha
    have hlt : eu₁ G σ₁ σ₂ < eu₁Pure G a σ₂ := not_le.mp (Finset.mem_filter.mp ha).2
    exact max_eq_right (by linarith)
  -- Step 3: `∑ a, σ₁ a * (eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂) = 0`, hence
  -- `∑ a, σ₁ a * g a ≤ 2 * M * ∑ a ∈ Aneg, σ₁ a`.
  have hzero : ∑ a : A, σ₁ a * (eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ₁.2, one_mul]
    exact sub_self (eu₁ G σ₁ σ₂)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun a : A => eu₁Pure G a σ₂ ≤ eu₁ G σ₁ σ₂)
    (fun a : A => σ₁ a * (eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂)))
  have hpos_eq : ∑ a : A, σ₁ a * g a =
      ∑ a ∈ Apos, σ₁ a * (eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : A => eu₁Pure G a σ₂ ≤ eu₁ G σ₁ σ₂) (fun a => σ₁ a * g a)]
    have h1 : ∑ a ∈ Aneg, σ₁ a * g a = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hg_neg a ha, mul_zero]
    have h2 : ∑ a ∈ Apos, σ₁ a * g a = ∑ a ∈ Apos, σ₁ a * (eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂) :=
      Finset.sum_congr rfl fun a ha => by rw [hg_pos a ha]
    change (∑ a ∈ Aneg, σ₁ a * g a) + (∑ a ∈ Apos, σ₁ a * g a) = _
    rw [h1, zero_add, h2]
  have hsum_le_neg : ∑ a : A, σ₁ a * g a ≤ 2 * M * ∑ a ∈ Aneg, σ₁ a := by
    have heq : ∑ a : A, σ₁ a * g a = ∑ a ∈ Aneg, σ₁ a * (eu₁ G σ₁ σ₂ - eu₁Pure G a σ₂) := by
      have hsub : ∑ a ∈ Aneg, σ₁ a * (eu₁ G σ₁ σ₂ - eu₁Pure G a σ₂) =
          -(∑ a ∈ Aneg, σ₁ a * (eu₁Pure G a σ₂ - eu₁ G σ₁ σ₂)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpos_eq, hsub]
      change _ = -(∑ a ∈ Aneg, _)
      linarith [hsplit, hzero]
    rw [heq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := (abs_le.mp (abs_eu₁_le G hσ₁ hσ₂)).2
    have h2 := (abs_le.mp (abs_eu₁Pure_le G a hσ₂)).1
    have hdiff : eu₁ G σ₁ σ₂ - eu₁Pure G a σ₂ ≤ 2 * M := by linarith
    have hnn := hσ₁.1 a
    nlinarith
  -- Step 4: Upper bound `Gsum * (∑ a, σ₁ a * g a) ≤ 2 * M * |A| * γ * (1 + Gsum)`.
  have hupper : Gsum * ∑ a : A, σ₁ a * g a ≤
      2 * M * (Fintype.card A : ℚ) * (γ * (1 + Gsum)) := by
    have hwG : Gsum * ∑ a ∈ Aneg, σ₁ a ≤ (Fintype.card A : ℚ) * (γ * (1 + Gsum)) := by
      rw [Finset.mul_sum]
      calc ∑ a ∈ Aneg, Gsum * σ₁ a
          ≤ ∑ _a ∈ Aneg, (γ * (1 + Gsum)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h1 := (abs_le.mp (hstep a)).1
            rw [hg_neg a ha] at h1
            linarith
        _ = (Aneg.card : ℚ) * (γ * (1 + Gsum)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card A : ℚ) * (γ * (1 + Gsum)) := by
            have hcard : (Aneg.card : ℚ) ≤ (Fintype.card A : ℚ) := by
              exact_mod_cast Finset.card_le_univ Aneg
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    calc Gsum * ∑ a : A, σ₁ a * g a
        ≤ Gsum * (2 * M * ∑ a ∈ Aneg, σ₁ a) := mul_le_mul_of_nonneg_left hsum_le_neg hGsum_nn
      _ = 2 * M * (Gsum * ∑ a ∈ Aneg, σ₁ a) := by ring
      _ ≤ 2 * M * ((Fintype.card A : ℚ) * (γ * (1 + Gsum))) :=
          mul_le_mul_of_nonneg_left hwG (by linarith)
      _ = 2 * M * (Fintype.card A : ℚ) * (γ * (1 + Gsum)) := by ring
  -- Step 5: Lower bound `Gsum * (∑ a, σ₁ a * g a) ≥ ∑ a, (g a)^2 - γ * (1 + Gsum) * Gsum`.
  have hlower : (∑ a : A, (g a) ^ 2) - γ * (1 + Gsum) * Gsum ≤
      Gsum * ∑ a : A, σ₁ a * g a := by
    have hrew : Gsum * ∑ a : A, σ₁ a * g a = ∑ a : A, g a * (σ₁ a * Gsum) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew]
    have hterm : ∑ a : A, ((g a) ^ 2 - γ * (1 + Gsum) * g a) ≤
        ∑ a : A, g a * (σ₁ a * Gsum) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 := (abs_le.mp (hstep a)).2
      have hnn := hgnn a
      nlinarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hterm
    exact hterm
  -- Step 6: Combine lower & upper bounds!
  have hsq_sum : ∑ a : A, (g a) ^ 2 ≤
      γ * (1 + Gsum) * (Gsum + 2 * M * (Fintype.card A : ℚ)) := by
    linarith
  have hsq_a0 : (g a₀) ^ 2 ≤ ∑ a : A, (g a) ^ 2 :=
    Finset.single_le_sum (fun a _ => sq_nonneg (g a)) (Finset.mem_univ a₀)
  have hmon : γ * (1 + Gsum) * (Gsum + 2 * M * (Fintype.card A : ℚ)) ≤
      γ * (1 + 2 * M * (Fintype.card A : ℚ)) * (4 * M * (Fintype.card A : ℚ)) := by
    have h1 : 1 + Gsum ≤ 1 + 2 * M * (Fintype.card A : ℚ) := by linarith
    have h2 : Gsum + 2 * M * (Fintype.card A : ℚ) ≤ 4 * M * (Fintype.card A : ℚ) := by linarith
    have h3 : (1 + Gsum) * (Gsum + 2 * M * (Fintype.card A : ℚ)) ≤
        (1 + 2 * M * (Fintype.card A : ℚ)) * (4 * M * (Fintype.card A : ℚ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc γ * (1 + Gsum) * (Gsum + 2 * M * (Fintype.card A : ℚ))
        = γ * ((1 + Gsum) * (Gsum + 2 * M * (Fintype.card A : ℚ))) := by ring
      _ ≤ γ * ((1 + 2 * M * (Fintype.card A : ℚ)) * (4 * M * (Fintype.card A : ℚ))) :=
          mul_le_mul_of_nonneg_left h3 hγ
      _ = γ * (1 + 2 * M * (Fintype.card A : ℚ)) * (4 * M * (Fintype.card A : ℚ)) := by ring
  exact le_trans hsq_a0 (le_trans hsq_sum hmon)

/-- **Quantitative Nash Fixed-Point-to-Best-Response Bound (Player 2)**:
If `|nashMap₂ G σ₁ σ₂ b - σ₂ b| ≤ γ` for all `b`, then for every `b₀ : B`,
`(nashGain₂ G σ₁ σ₂ b₀)^2 ≤ γ * (1 + 2 * M * |B|) * (4 * M * |B|)`! -/
theorem nashGain₂_sq_le_of_approx_fix (G : BimatrixGame A B) {σ₁ : A → ℚ} {σ₂ : B → ℚ}
    (hσ₁ : IsMixed σ₁) (hσ₂ : IsMixed σ₂) {γ : ℚ} (hγ : 0 ≤ γ)
    (hfix : ∀ b, |nashMap₂ G σ₁ σ₂ b - σ₂ b| ≤ γ) (b₀ : B) :
    (nashGain₂ G σ₁ σ₂ b₀) ^ 2 ≤
      γ * (1 + 2 * payoffBound G * (Fintype.card B : ℚ)) *
        (4 * payoffBound G * (Fintype.card B : ℚ)) := by
  classical
  set M := payoffBound G
  set g := nashGain₂ G σ₁ σ₂
  set Gsum := ∑ b : B, g b
  have hM : 1 ≤ M := one_le_payoffBound G
  have hgnn : ∀ b, 0 ≤ g b := fun _ => le_max_left 0 _
  have hgle : ∀ b, g b ≤ 2 * M := fun b => by
    have h1 := (abs_le.mp (abs_eu₂Pure_le G hσ₁ b)).2
    have h2 := (abs_le.mp (abs_eu₂_le G hσ₁ hσ₂)).1
    exact max_le (by linarith) (by linarith)
  have hGsum_nn : 0 ≤ Gsum := Finset.sum_nonneg fun b _ => hgnn b
  have hGsum_le : Gsum ≤ 2 * M * (Fintype.card B : ℚ) := by
    calc Gsum ≤ ∑ _b : B, (2 * M) := Finset.sum_le_sum fun b _ => hgle b
      _ = 2 * M * (Fintype.card B : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hden_pos : 0 < 1 + Gsum := by linarith
  have hstep : ∀ b, |g b - σ₂ b * Gsum| ≤ γ * (1 + Gsum) := by
    intro b
    have h1 := hfix b
    have hid : nashMap₂ G σ₁ σ₂ b - σ₂ b = (g b - σ₂ b * Gsum) / (1 + Gsum) := by
      change (σ₂ b + g b) / (1 + Gsum) - σ₂ b = (g b - σ₂ b * Gsum) / (1 + Gsum)
      field_simp [ne_of_gt hden_pos]
      ring
    rw [hid, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos] at h1
    exact h1
  let Bneg := Finset.univ.filter fun b : B => eu₂Pure G σ₁ b ≤ eu₂ G σ₁ σ₂
  let Bpos := Finset.univ.filter fun b : B => ¬ eu₂Pure G σ₁ b ≤ eu₂ G σ₁ σ₂
  have hg_neg : ∀ b ∈ Bneg, g b = 0 := by
    intro b hb
    have hle : eu₂Pure G σ₁ b ≤ eu₂ G σ₁ σ₂ := (Finset.mem_filter.mp hb).2
    exact max_eq_left (by linarith)
  have hg_pos : ∀ b ∈ Bpos, g b = eu₂Pure G σ₁ b - eu₂ G σ₁ σ₂ := by
    intro b hb
    have hlt : eu₂ G σ₁ σ₂ < eu₂Pure G σ₁ b := not_le.mp (Finset.mem_filter.mp hb).2
    exact max_eq_right (by linarith)
  have hzero : ∑ b : B, σ₂ b * (eu₂Pure G σ₁ b - eu₂ G σ₁ σ₂) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ₂.2, one_mul]
    exact sub_self (eu₂ G σ₁ σ₂)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun b : B => eu₂Pure G σ₁ b ≤ eu₂ G σ₁ σ₂)
    (fun b : B => σ₂ b * (eu₂Pure G σ₁ b - eu₂ G σ₁ σ₂)))
  have hpos_eq : ∑ b : B, σ₂ b * g b =
      ∑ b ∈ Bpos, σ₂ b * (eu₂Pure G σ₁ b - eu₂ G σ₁ σ₂) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : B => eu₂Pure G σ₁ b ≤ eu₂ G σ₁ σ₂) (fun b => σ₂ b * g b)]
    have h1 : ∑ b ∈ Bneg, σ₂ b * g b = 0 :=
      Finset.sum_eq_zero fun b hb => by rw [hg_neg b hb, mul_zero]
    have h2 : ∑ b ∈ Bpos, σ₂ b * g b = ∑ b ∈ Bpos, σ₂ b * (eu₂Pure G σ₁ b - eu₂ G σ₁ σ₂) :=
      Finset.sum_congr rfl fun b hb => by rw [hg_pos b hb]
    change (∑ b ∈ Bneg, σ₂ b * g b) + (∑ b ∈ Bpos, σ₂ b * g b) = _
    rw [h1, zero_add, h2]
  have hsum_le_neg : ∑ b : B, σ₂ b * g b ≤ 2 * M * ∑ b ∈ Bneg, σ₂ b := by
    have heq : ∑ b : B, σ₂ b * g b = ∑ b ∈ Bneg, σ₂ b * (eu₂ G σ₁ σ₂ - eu₂Pure G σ₁ b) := by
      have hsub : ∑ b ∈ Bneg, σ₂ b * (eu₂ G σ₁ σ₂ - eu₂Pure G σ₁ b) =
          -(∑ b ∈ Bneg, σ₂ b * (eu₂Pure G σ₁ b - eu₂ G σ₁ σ₂)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hpos_eq, hsub]
      change _ = -(∑ b ∈ Bneg, _)
      linarith [hsplit, hzero]
    rw [heq, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 := (abs_le.mp (abs_eu₂_le G hσ₁ hσ₂)).2
    have h2 := (abs_le.mp (abs_eu₂Pure_le G hσ₁ b)).1
    have hdiff : eu₂ G σ₁ σ₂ - eu₂Pure G σ₁ b ≤ 2 * M := by linarith
    have hnn := hσ₂.1 b
    nlinarith
  have hupper : Gsum * ∑ b : B, σ₂ b * g b ≤
      2 * M * (Fintype.card B : ℚ) * (γ * (1 + Gsum)) := by
    have hwG : Gsum * ∑ b ∈ Bneg, σ₂ b ≤ (Fintype.card B : ℚ) * (γ * (1 + Gsum)) := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ Bneg, Gsum * σ₂ b
          ≤ ∑ _b ∈ Bneg, (γ * (1 + Gsum)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have h1 := (abs_le.mp (hstep b)).1
            rw [hg_neg b hb] at h1
            linarith
        _ = (Bneg.card : ℚ) * (γ * (1 + Gsum)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card B : ℚ) * (γ * (1 + Gsum)) := by
            have hcard : (Bneg.card : ℚ) ≤ (Fintype.card B : ℚ) := by
              exact_mod_cast Finset.card_le_univ Bneg
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    calc Gsum * ∑ b : B, σ₂ b * g b
        ≤ Gsum * (2 * M * ∑ b ∈ Bneg, σ₂ b) := mul_le_mul_of_nonneg_left hsum_le_neg hGsum_nn
      _ = 2 * M * (Gsum * ∑ b ∈ Bneg, σ₂ b) := by ring
      _ ≤ 2 * M * ((Fintype.card B : ℚ) * (γ * (1 + Gsum))) :=
          mul_le_mul_of_nonneg_left hwG (by linarith)
      _ = 2 * M * (Fintype.card B : ℚ) * (γ * (1 + Gsum)) := by ring
  have hlower : (∑ b : B, (g b) ^ 2) - γ * (1 + Gsum) * Gsum ≤
      Gsum * ∑ b : B, σ₂ b * g b := by
    have hrew : Gsum * ∑ b : B, σ₂ b * g b = ∑ b : B, g b * (σ₂ b * Gsum) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hrew]
    have hterm : ∑ b : B, ((g b) ^ 2 - γ * (1 + Gsum) * g b) ≤
        ∑ b : B, g b * (σ₂ b * Gsum) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have h1 := (abs_le.mp (hstep b)).2
      have hnn := hgnn b
      nlinarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hterm
    exact hterm
  have hsq_sum : ∑ b : B, (g b) ^ 2 ≤
      γ * (1 + Gsum) * (Gsum + 2 * M * (Fintype.card B : ℚ)) := by
    linarith
  have hsq_b0 : (g b₀) ^ 2 ≤ ∑ b : B, (g b) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (g b)) (Finset.mem_univ b₀)
  have hmon : γ * (1 + Gsum) * (Gsum + 2 * M * (Fintype.card B : ℚ)) ≤
      γ * (1 + 2 * M * (Fintype.card B : ℚ)) * (4 * M * (Fintype.card B : ℚ)) := by
    have h1 : 1 + Gsum ≤ 1 + 2 * M * (Fintype.card B : ℚ) := by linarith
    have h2 : Gsum + 2 * M * (Fintype.card B : ℚ) ≤ 4 * M * (Fintype.card B : ℚ) := by linarith
    have h3 : (1 + Gsum) * (Gsum + 2 * M * (Fintype.card B : ℚ)) ≤
        (1 + 2 * M * (Fintype.card B : ℚ)) * (4 * M * (Fintype.card B : ℚ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc γ * (1 + Gsum) * (Gsum + 2 * M * (Fintype.card B : ℚ))
        = γ * ((1 + Gsum) * (Gsum + 2 * M * (Fintype.card B : ℚ))) := by ring
      _ ≤ γ * ((1 + 2 * M * (Fintype.card B : ℚ)) * (4 * M * (Fintype.card B : ℚ))) :=
          mul_le_mul_of_nonneg_left h3 hγ
      _ = γ * (1 + 2 * M * (Fintype.card B : ℚ)) * (4 * M * (Fintype.card B : ℚ)) := by ring
  exact le_trans hsq_b0 (le_trans hsq_sum hmon)

/-- **FLAGSHIP CONSTRUCTIVE `ℝ`-FREE APPROXIMATE NASH EQUILIBRIUM THEOREM OVER `ℚ`**:
Every finite 2-player bimatrix game `G` over `ℚ` admits a rational `ε`-Nash equilibrium
`(σ₁, σ₂) ∈ Δ_A × Δ_B` for every `ε > 0`, proved 100% `ℝ`-free from
`Rati.Math.Sperner.approx_brouwer_cube_rat` via `retractSimplex` + Nash's continuous update map! -/
theorem approx_nash_exists_rat [Nonempty A] [Nonempty B]
    (G : BimatrixGame A B) {ε : ℚ} (hε : 0 < ε) :
    ∃ (σ₁ : A → ℚ) (σ₂ : B → ℚ), IsEpsNash G ε σ₁ σ₂ := by
  classical
  set cA : ℚ := (Fintype.card A : ℚ)
  set cB : ℚ := (Fintype.card B : ℚ)
  set M : ℚ := payoffBound G
  have hcA_pos : 0 < cA := by dsimp [cA]; exact_mod_cast Fintype.card_pos (α := A)
  have hcB_pos : 0 < cB := by dsimp [cB]; exact_mod_cast Fintype.card_pos (α := B)
  have hM : 1 ≤ M := one_le_payoffBound G
  -- Combine `[0, 1]^A × [0, 1]^B` as `[0, 1]^{A ⊕ B}` and define the Lipschitz self-map `F`.
  let F : ((A ⊕ B) → ℚ) → (A ⊕ B) → ℚ := fun z =>
    let p₁ := retractSimplex (fun a => z (Sum.inl a))
    let p₂ := retractSimplex (fun b => z (Sum.inr b))
    fun q => match q with
      | Sum.inl a => nashMap₁ G p₁ p₂ a
      | Sum.inr b => nashMap₂ G p₁ p₂ b
  have hF_map : ∀ z, IsOracle z → IsOracle (F z) := by
    intro z hz q
    have hp₁ : IsMixed (retractSimplex (fun a => z (Sum.inl a))) :=
      retractSimplex_isMixed (fun a => (hz (Sum.inl a)).1)
    have hp₂ : IsMixed (retractSimplex (fun b => z (Sum.inr b))) :=
      retractSimplex_isMixed (fun b => (hz (Sum.inr b)).1)
    cases q with
    | inl a =>
      have hm := nashMap₁_isMixed G hp₁ (retractSimplex (fun b => z (Sum.inr b)))
      exact ⟨hm.1 a, hm.le_one a⟩
    | inr b =>
      have hm := nashMap₂_isMixed G (retractSimplex (fun a => z (Sum.inl a))) hp₂
      exact ⟨hm.1 b, hm.le_one b⟩
  set Kret : ℚ := max (2 + cA) (2 + cB)
  set L₁ : ℚ := 1 + (1 + cA) * (cA + 2 * cB) * M
  set L₂ : ℚ := 1 + (1 + cB) * (2 * cA + cB) * M
  set L : ℚ := max L₁ L₂ * Kret
  have hKret_pos : 0 < Kret := lt_of_lt_of_le (by positivity : (0 : ℚ) < 2 + cA) (le_max_left _ _)
  have hL_nn : 0 ≤ L := by
    have hL₁_nn : 0 ≤ L₁ := by positivity
    exact mul_nonneg (le_trans hL₁_nn (le_max_left _ _)) hKret_pos.le
  have hF_lip : ∀ z₁ z₂, IsOracle z₁ → IsOracle z₂ → ∀ δ : ℚ,
      (∀ q, |z₁ q - z₂ q| ≤ δ) → ∀ q, |F z₁ q - F z₂ q| ≤ L * δ := by
    intro z₁ z₂ hz₁ hz₂ δ hδ q
    have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ (Sum.inl (Classical.arbitrary A)))
    let p₁ := retractSimplex (fun a => z₁ (Sum.inl a))
    let p₂ := retractSimplex (fun b => z₁ (Sum.inr b))
    let p₁' := retractSimplex (fun a => z₂ (Sum.inl a))
    let p₂' := retractSimplex (fun b => z₂ (Sum.inr b))
    have hp₁ : IsMixed p₁ := retractSimplex_isMixed (fun a => (hz₁ (Sum.inl a)).1)
    have hp₂ : IsMixed p₂ := retractSimplex_isMixed (fun b => (hz₁ (Sum.inr b)).1)
    have hp₁' : IsMixed p₁' := retractSimplex_isMixed (fun a => (hz₂ (Sum.inl a)).1)
    have hp₂' : IsMixed p₂' := retractSimplex_isMixed (fun b => (hz₂ (Sum.inr b)).1)
    have hδp₁ : ∀ a, |p₁ a - p₁' a| ≤ Kret * δ := fun a =>
      le_trans (retractSimplex_lip (fun a => (hz₂ (Sum.inl a)).1)
        (fun a => hδ (Sum.inl a)) a)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_nn)
    have hδp₂ : ∀ b, |p₂ b - p₂' b| ≤ Kret * δ := fun b =>
      le_trans (retractSimplex_lip (fun b => (hz₂ (Sum.inr b)).1)
        (fun b => hδ (Sum.inr b)) b)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_nn)
    cases q with
    | inl a =>
      have h1 := nashMap₁_lip G hp₁ hp₁' hp₂' hδp₁ hδp₂ a
      have h2 : L₁ * (Kret * δ) ≤ max L₁ L₂ * Kret * δ := by
        have hle := le_max_left L₁ L₂
        have hnn : 0 ≤ Kret * δ := mul_nonneg hKret_pos.le hδ_nn
        calc L₁ * (Kret * δ) ≤ max L₁ L₂ * (Kret * δ) := mul_le_mul_of_nonneg_right hle hnn
          _ = max L₁ L₂ * Kret * δ := by ring
      exact le_trans h1 h2
    | inr b =>
      have h1 := nashMap₂_lip G hp₁' hp₂ hp₂' hδp₁ hδp₂ b
      have h2 : L₂ * (Kret * δ) ≤ max L₁ L₂ * Kret * δ := by
        have hle := le_max_right L₁ L₂
        have hnn : 0 ≤ Kret * δ := mul_nonneg hKret_pos.le hδ_nn
        calc L₂ * (Kret * δ) ≤ max L₁ L₂ * (Kret * δ) := mul_le_mul_of_nonneg_right hle hnn
          _ = max L₁ L₂ * Kret * δ := by ring
      exact le_trans h1 h2
  -- Choose `η > 0` small enough so `γ = Kret * η` forces `(nashGain)^2 ≤ ε^2` for both players!
  set C₁ : ℚ := (1 + 2 * M * cA) * (4 * M * cA)
  set C₂ : ℚ := (1 + 2 * M * cB) * (4 * M * cB)
  set Cmax : ℚ := max C₁ C₂
  have hC₁_pos : 0 < C₁ := by positivity
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  set η : ℚ := ε ^ 2 / (Kret * Cmax)
  have hη_pos : 0 < η := div_pos (sq_pos_of_pos hε) (mul_pos hKret_pos hCmax_pos)
  obtain ⟨zStar, hzStar, hfix⟩ := approx_reflective_oracle_rat F hF_map L hL_nn hF_lip η hη_pos
  let p₁ := retractSimplex (fun a => zStar (Sum.inl a))
  let p₂ := retractSimplex (fun b => zStar (Sum.inr b))
  have hp₁ : IsMixed p₁ := retractSimplex_isMixed (fun a => (hzStar (Sum.inl a)).1)
  have hp₂ : IsMixed p₂ := retractSimplex_isMixed (fun b => (hzStar (Sum.inr b)).1)
  -- Since `nashMap₁ G p₁ p₂ ∈ Δ_A` is fixed by `retractSimplex`,
  -- `|nashMap₁ G p₁ p₂ a - p₁ a| = |retractSimplex (nashMap₁ G p₁ p₂) a - retractSimplex z₁ a|
  --   ≤ Kret * η`!
  set γ : ℚ := Kret * η
  have hγ_nn : 0 ≤ γ := mul_nonneg hKret_pos.le hη_pos.le
  have hfix₁ : ∀ a, |nashMap₁ G p₁ p₂ a - p₁ a| ≤ γ := by
    intro a
    have hm₁ := nashMap₁_isMixed G hp₁ p₂
    rw [← retractSimplex_eq_self hm₁ a]
    have h1 := retractSimplex_lip (fun a' => (hzStar (Sum.inl a')).1)
      (fun a' => by
        have hq := hfix (Sum.inl a')
        rw [abs_sub_comm] at hq
        exact hq) a
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hη_pos.le)
  have hfix₂ : ∀ b, |nashMap₂ G p₁ p₂ b - p₂ b| ≤ γ := by
    intro b
    have hm₂ := nashMap₂_isMixed G p₁ hp₂
    rw [← retractSimplex_eq_self hm₂ b]
    have h1 := retractSimplex_lip (fun b' => (hzStar (Sum.inr b')).1)
      (fun b' => by
        have hq := hfix (Sum.inr b')
        rw [abs_sub_comm] at hq
        exact hq) b
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hη_pos.le)
  have hγC₁ : γ * C₁ ≤ ε ^ 2 := by
    have hle : γ * C₁ ≤ γ * Cmax := mul_le_mul_of_nonneg_left (le_max_left _ _) hγ_nn
    have heq : γ * Cmax = ε ^ 2 := by
      dsimp [γ, η]
      field_simp [ne_of_gt hKret_pos, ne_of_gt hCmax_pos]
    linarith
  have hγC₂ : γ * C₂ ≤ ε ^ 2 := by
    have hle : γ * C₂ ≤ γ * Cmax := mul_le_mul_of_nonneg_left (le_max_right _ _) hγ_nn
    have heq : γ * Cmax = ε ^ 2 := by
      dsimp [γ, η]
      field_simp [ne_of_gt hKret_pos, ne_of_gt hCmax_pos]
    linarith
  refine ⟨p₁, p₂, isEpsBestResponse₁_of_pure hp₁ fun a => ?_,
    isEpsBestResponse₂_of_pure hp₂ fun b => ?_⟩
  · have hsq := nashGain₁_sq_le_of_approx_fix G hp₁ hp₂ hγ_nn hfix₁ a
    have hsq' : (nashGain₁ G p₁ p₂ a) ^ 2 ≤ ε ^ 2 := by
      have hmul : γ * (1 + 2 * M * cA) * (4 * M * cA) = γ * C₁ := by dsimp [C₁]; ring
      linarith
    have hgle : nashGain₁ G p₁ p₂ a ≤ ε := by
      by_contra hlt
      push Not at hlt
      have hnn : 0 ≤ nashGain₁ G p₁ p₂ a := le_max_left 0 _
      nlinarith
    have hmax : eu₁Pure G a p₂ - eu₁ G p₁ p₂ ≤ nashGain₁ G p₁ p₂ a :=
      le_max_right 0 (eu₁Pure G a p₂ - eu₁ G p₁ p₂)
    linarith
  · have hsq := nashGain₂_sq_le_of_approx_fix G hp₁ hp₂ hγ_nn hfix₂ b
    have hsq' : (nashGain₂ G p₁ p₂ b) ^ 2 ≤ ε ^ 2 := by
      have hmul : γ * (1 + 2 * M * cB) * (4 * M * cB) = γ * C₂ := by dsimp [C₂]; ring
      linarith
    have hgle : nashGain₂ G p₁ p₂ b ≤ ε := by
      by_contra hlt
      push Not at hlt
      have hnn : 0 ≤ nashGain₂ G p₁ p₂ b := le_max_left 0 _
      nlinarith
    have hmax : eu₂Pure G p₁ b - eu₂ G p₁ p₂ ≤ nashGain₂ G p₁ p₂ b :=
      le_max_right 0 (eu₂Pure G p₁ b - eu₂ G p₁ p₂)
    linarith

end GameDefs

end RationalNash

/-! ## §3 Multi-Inductor Equilibrium Convergence & Concrete Games -/

section MultiInductorEquilibrium

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Single-Day Belief-Accuracy-to-Nash Lemma**:
If `σ₁ ∈ Δ_A` is a `γ`-best response to belief `q₂` with `|q₂ b - σ₂ b| ≤ δ` (note `q₂` does
NOT need to sum to `1`!), and `σ₂ ∈ Δ_B` is a `γ`-best response to belief `q₁` with
`|q₁ a - σ₁ a| ≤ δ`, then `(σ₁, σ₂)` is a
`(γ + 2 * payoffBound G * max |A| |B| * δ)`-Nash equilibrium! -/
theorem epsNash_of_accurate_beliefs (G : BimatrixGame A B)
    {σ₁ q₁ : A → ℚ} {σ₂ q₂ : B → ℚ} {γ δ : ℚ}
    (hbr₁ : IsEpsBestResponse₁ G q₂ γ σ₁)
    (hbr₂ : IsEpsBestResponse₂ G q₁ γ σ₂)
    (hacc₁ : ∀ a, |q₁ a - σ₁ a| ≤ δ)
    (hacc₂ : ∀ b, |q₂ b - σ₂ b| ≤ δ) :
    IsEpsNash G
      (γ + 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * δ)
      σ₁ σ₂ := by
  have hM : 0 ≤ payoffBound G := le_trans zero_le_one (one_le_payoffBound G)
  have hδ_nn : 0 ≤ δ := by
    by_cases hA : Nonempty A
    · exact le_trans (abs_nonneg _) (hacc₁ (Classical.arbitrary A))
    · by_cases hB : Nonempty B
      · exact le_trans (abs_nonneg _) (hacc₂ (Classical.arbitrary B))
      · exfalso
        have hsum : ∑ a : A, σ₁ a = 0 :=
          Finset.sum_eq_zero fun a _ => (hA ⟨a⟩).elim
        linarith [hbr₁.1.2]
  constructor
  · refine ⟨hbr₁.1, fun σ₁' hσ₁' => ?_⟩
    have h1 := hbr₁.2 σ₁' hσ₁'
    have h2 := (abs_le.mp (abs_eu₁_sub_right_le G hσ₁' q₂ σ₂ hacc₂)).1
    have h3 := (abs_le.mp (abs_eu₁_sub_right_le G hbr₁.1 q₂ σ₂ hacc₂)).2
    have hmax : (Fintype.card B : ℚ) ≤ max (Fintype.card A : ℚ) (Fintype.card B : ℚ) :=
      le_max_right _ _
    have hmono : (Fintype.card B : ℚ) * payoffBound G * δ ≤
        payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * δ := by
      have : (Fintype.card B : ℚ) * (payoffBound G * δ) ≤
          max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * (payoffBound G * δ) :=
        mul_le_mul_of_nonneg_right hmax (mul_nonneg hM hδ_nn)
      linarith
    linarith
  · refine ⟨hbr₂.1, fun σ₂' hσ₂' => ?_⟩
    have h1 := hbr₂.2 σ₂' hσ₂'
    have h2 := (abs_le.mp (abs_eu₂_sub_left_le G q₁ σ₁ hσ₂' hacc₁)).1
    have h3 := (abs_le.mp (abs_eu₂_sub_left_le G q₁ σ₁ hbr₂.1 hacc₁)).2
    have hmax : (Fintype.card A : ℚ) ≤ max (Fintype.card A : ℚ) (Fintype.card B : ℚ) :=
      le_max_left _ _
    have hmono : (Fintype.card A : ℚ) * payoffBound G * δ ≤
        payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * δ := by
      have : (Fintype.card A : ℚ) * (payoffBound G * δ) ≤
          max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * (payoffBound G * δ) :=
        mul_le_mul_of_nonneg_right hmax (mul_nonneg hM hδ_nn)
      linarith
    linarith

/-- **Multi-Inductor Equilibrium Convergence (`multi_lia_converges_to_eps_nash`)**:
Given two Logical Inductor markets `P₁, P₂ : Market Φ ℚ` with action-claim encodings
`claim₁ : A → Φ`, `claim₂ : B → Φ`, if:
1. For every `δ > 0`, `P₁` eventually predicts Player 2's day-`n` mixed strategy `σ₂ n` within `δ`
   and `P₂` eventually predicts Player 1's day-`n` mixed strategy `σ₁ n` within `δ`, AND
2. For every `γ > 0`, each player eventually plays a `γ`-best response to their inductor's day-`n`
   beliefs `fun b => P₁ n (claim₂ b)` / `fun a => P₂ n (claim₁ a)`,
then for EVERY rational `ε > 0`, there exists `N : ℕ` such that for all `n ≥ N`,
`(σ₁ n, σ₂ n)` is an **`ε`-Nash Equilibrium** of `G`! -/
theorem multi_lia_converges_to_eps_nash {Φ : Type*} (G : BimatrixGame A B)
    (P₁ P₂ : Market Φ ℚ) (claim₁ : A → Φ) (claim₂ : B → Φ)
    (σ₁ : ℕ → A → ℚ) (σ₂ : ℕ → B → ℚ)
    (hpred₁ : ∀ δ : ℚ, 0 < δ → ∃ N, ∀ n ≥ N, ∀ a, |P₂ n (claim₁ a) - σ₁ n a| ≤ δ)
    (hpred₂ : ∀ δ : ℚ, 0 < δ → ∃ N, ∀ n ≥ N, ∀ b, |P₁ n (claim₂ b) - σ₂ n b| ≤ δ)
    (hbr₁ : ∀ γ : ℚ, 0 < γ → ∃ N, ∀ n ≥ N,
      IsEpsBestResponse₁ G (fun b => P₁ n (claim₂ b)) γ (σ₁ n))
    (hbr₂ : ∀ γ : ℚ, 0 < γ → ∃ N, ∀ n ≥ N,
      IsEpsBestResponse₂ G (fun a => P₂ n (claim₁ a)) γ (σ₂ n))
    {ε : ℚ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, IsEpsNash G ε (σ₁ n) (σ₂ n) := by
  set C : ℚ := 1 + 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ)
  have hM : 0 ≤ payoffBound G := le_trans zero_le_one (one_le_payoffBound G)
  have hmax_nn : 0 ≤ max (Fintype.card A : ℚ) (Fintype.card B : ℚ) :=
    le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hC_pos : 0 < C := by
    have : 0 ≤ 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) := by positivity
    linarith
  set δ : ℚ := (ε / 2) / C
  have hδ_pos : 0 < δ := div_pos (by linarith) hC_pos
  obtain ⟨N₁, hN₁⟩ := hpred₁ δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := hpred₂ δ hδ_pos
  obtain ⟨N₃, hN₃⟩ := hbr₁ (ε / 2) (by linarith)
  obtain ⟨N₄, hN₄⟩ := hbr₂ (ε / 2) (by linarith)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn₃ : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₄ : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hraw := epsNash_of_accurate_beliefs G (hN₃ n hn₃) (hN₄ n hn₄) (hN₁ n hn₁) (hN₂ n hn₂)
  have hbound :
      ε / 2 + 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * δ ≤ ε := by
    have hmul : 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * δ ≤
        C * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
      dsimp [C]; linarith
    have hCd : C * δ = ε / 2 := mul_div_cancel₀ _ (ne_of_gt hC_pos)
    linarith
  exact ⟨⟨hraw.1.1, fun σ₁' hσ₁' => le_trans (hraw.1.2 σ₁' hσ₁') (by linarith)⟩,
    ⟨hraw.2.1, fun σ₂' hσ₂' => le_trans (hraw.2.2 σ₂' hσ₂') (by linarith)⟩⟩

/-! ### Multi-Inductor Correlated Equilibrium -/

/-- A shared-signal recommendation profile `(μ, π₁, π₂)` over a finite signal space `S` is an
**`ε`-Correlated Equilibrium** of `G` if no signal-contingent deviation `π₁' : S → A → ℚ`
(resp. `π₂' : S → B → ℚ`) improves either player's expected payoff by more than `ε`. -/
def IsEpsCorrelatedEq {S : Type*} [Fintype S] (G : BimatrixGame A B)
    (μ : S → ℚ) (π₁ : S → A → ℚ) (π₂ : S → B → ℚ) (ε : ℚ) : Prop :=
  IsMixed μ ∧
  (∀ s, IsMixed (π₁ s) ∧ IsMixed (π₂ s)) ∧
  (∀ π₁' : S → A → ℚ, (∀ s, IsMixed (π₁' s)) →
    ∑ s : S, μ s * eu₁ G (π₁' s) (π₂ s) ≤ (∑ s : S, μ s * eu₁ G (π₁ s) (π₂ s)) + ε) ∧
  (∀ π₂' : S → B → ℚ, (∀ s, IsMixed (π₂' s)) →
    ∑ s : S, μ s * eu₂ G (π₁ s) (π₂' s) ≤ (∑ s : S, μ s * eu₂ G (π₁ s) (π₂ s)) + ε)

/-- **Multi-Inductor Correlated Equilibrium Theorem (`multi_lia_correlated_eq`)**:
If a shared public signal `s : S` is distributed according to `μ ∈ Δ_S`, and conditional on each
signal `s` each player's inductor predicts the opponent's conditional strategy within `δ` while
each player plays a `γ`-best response to their conditional belief, then `(μ, π₁, π₂)` is a
`(γ + 2 * payoffBound G * max |A| |B| * δ)`-Correlated Equilibrium! -/
theorem multi_lia_correlated_eq {S : Type*} [Fintype S] (G : BimatrixGame A B)
    {μ : S → ℚ} (hμ : IsMixed μ)
    {π₁ q₁ : S → A → ℚ} {π₂ q₂ : S → B → ℚ} {γ δ : ℚ}
    (hbr₁ : ∀ s, IsEpsBestResponse₁ G (q₂ s) γ (π₁ s))
    (hbr₂ : ∀ s, IsEpsBestResponse₂ G (q₁ s) γ (π₂ s))
    (hacc₁ : ∀ s a, |q₁ s a - π₁ s a| ≤ δ)
    (hacc₂ : ∀ s b, |q₂ s b - π₂ s b| ≤ δ) :
    IsEpsCorrelatedEq G μ π₁ π₂
      (γ + 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * δ) := by
  set ε := γ + 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * δ
  have hday : ∀ s, IsEpsNash G ε (π₁ s) (π₂ s) := fun s =>
    epsNash_of_accurate_beliefs G (hbr₁ s) (hbr₂ s) (hacc₁ s) (hacc₂ s)
  refine ⟨hμ, fun s => ⟨(hday s).1.1, (hday s).2.1⟩, ?_, ?_⟩
  · intro π₁' hπ₁'
    calc ∑ s : S, μ s * eu₁ G (π₁' s) (π₂ s)
        ≤ ∑ s : S, μ s * (eu₁ G (π₁ s) (π₂ s) + ε) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left ((hday s).1.2 (π₁' s) (hπ₁' s)) (hμ.1 s)
      _ = (∑ s : S, μ s * eu₁ G (π₁ s) (π₂ s)) + (∑ s : S, μ s) * ε := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ s : S, μ s * eu₁ G (π₁ s) (π₂ s)) + ε := by rw [hμ.2, one_mul]
  · intro π₂' hπ₂'
    calc ∑ s : S, μ s * eu₂ G (π₁ s) (π₂' s)
        ≤ ∑ s : S, μ s * (eu₂ G (π₁ s) (π₂ s) + ε) :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left ((hday s).2.2 (π₂' s) (hπ₂' s)) (hμ.1 s)
      _ = (∑ s : S, μ s * eu₂ G (π₁ s) (π₂ s)) + (∑ s : S, μ s) * ε := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ s : S, μ s * eu₂ G (π₁ s) (π₂ s)) + ε := by rw [hμ.2, one_mul]

end MultiInductorEquilibrium

/-! ## §4 Concrete Game Instantiations (Matching Pennies & Prisoner's Dilemma) -/

section ConcreteGames

/-- Pure point-mass mixed strategy placing probability `1` on action `a₀`. -/
def pureMixed {A : Type*} [DecidableEq A] (a₀ : A) : A → ℚ :=
  fun a => if a = a₀ then 1 else 0

theorem pureMixed_isMixed {A : Type*} [Fintype A] [DecidableEq A] (a₀ : A) :
    IsMixed (pureMixed a₀) := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold pureMixed; split_ifs <;> norm_num
  · unfold pureMixed; simp

/-- **Matching Pennies**: Player 1 wins `+1` on match (`a = b`), `-1` on mismatch; zero-sum. -/
def matchingPenniesGame : BimatrixGame Bool Bool where
  u₁ a b := if a = b then 1 else -1
  u₂ a b := if a = b then -1 else 1

/-- Uniform `(1/2, 1/2)` mixed strategy on `Bool`. -/
def uniformBool : Bool → ℚ := fun _ => 1 / 2

theorem uniformBool_isMixed : IsMixed uniformBool := by
  refine ⟨fun _ => by unfold uniformBool; norm_num, ?_⟩
  simp [uniformBool]

/-- Matching Pennies has NO pure `ε`-Nash equilibrium for any `ε < 2`! -/
theorem matchingPennies_no_pure_nash (a b : Bool) {ε : ℚ} (hε : ε < 2) :
    ¬ IsEpsNash matchingPenniesGame ε (pureMixed a) (pureMixed b) := by
  rintro ⟨hbr₁, hbr₂⟩
  cases a <;> cases b
  · -- (false, false): Player 2 deviates to true, gaining 1 - (-1) = 2
    have h := hbr₂.2 (pureMixed true) (pureMixed_isMixed true)
    simp [eu₂, eu₂Pure, matchingPenniesGame, pureMixed] at h
    linarith
  · -- (false, true): Player 1 deviates to true, gaining 1 - (-1) = 2
    have h := hbr₁.2 (pureMixed true) (pureMixed_isMixed true)
    simp [eu₁, eu₁Pure, matchingPenniesGame, pureMixed] at h
    linarith
  · -- (true, false): Player 1 deviates to false, gaining 1 - (-1) = 2
    have h := hbr₁.2 (pureMixed false) (pureMixed_isMixed false)
    simp [eu₁, eu₁Pure, matchingPenniesGame, pureMixed] at h
    linarith
  · -- (true, true): Player 2 deviates to false, gaining 1 - (-1) = 2
    have h := hbr₂.2 (pureMixed false) (pureMixed_isMixed false)
    simp [eu₂, eu₂Pure, matchingPenniesGame, pureMixed] at h
    linarith

/-- `(uniformBool, uniformBool)` is an exact `0`-Nash Equilibrium of Matching Pennies! -/
theorem matchingPennies_half_nash :
    IsEpsNash matchingPenniesGame 0 uniformBool uniformBool := by
  refine ⟨isEpsBestResponse₁_of_pure uniformBool_isMixed fun a => ?_,
    isEpsBestResponse₂_of_pure uniformBool_isMixed fun b => ?_⟩
  · cases a <;> simp [eu₁, eu₁Pure, matchingPenniesGame, uniformBool]
  · cases b <;> simp [eu₂, eu₂Pure, matchingPenniesGame, uniformBool]

/-- **Prisoner's Dilemma** (`true = Cooperate`, `false = Defect`):
`(C, C) = (3, 3)`, `(C, D) = (0, 5)`, `(D, C) = (5, 0)`, `(D, D) = (1, 1)`. -/
def prisonersDilemmaGame : BimatrixGame Bool Bool where
  u₁ a b := match a, b with
    | true, true => 3
    | true, false => 0
    | false, true => 5
    | false, false => 1
  u₂ a b := match a, b with
    | true, true => 3
    | true, false => 5
    | false, true => 0
    | false, false => 1

/-- Mutual Defection `(false, false)` is an exact `0`-Nash Equilibrium of Prisoner's Dilemma! -/
theorem pd_defect_nash :
    IsEpsNash prisonersDilemmaGame 0 (pureMixed false) (pureMixed false) := by
  refine ⟨isEpsBestResponse₁_of_pure (pureMixed_isMixed false) fun a => ?_,
    isEpsBestResponse₂_of_pure (pureMixed_isMixed false) fun b => ?_⟩
  · cases a <;> simp [eu₁, eu₁Pure, prisonersDilemmaGame, pureMixed]
  · cases b <;> simp [eu₂, eu₂Pure, prisonersDilemmaGame, pureMixed]

/-- **Dominance Uniqueness in Prisoner's Dilemma**: in EVERY `ε`-Nash equilibrium `(σ₁, σ₂)`,
both players cooperate with probability at most `ε` (`σ₁ true ≤ ε ∧ σ₂ true ≤ ε`), so mutual
defection is the UNIQUE `0`-Nash equilibrium! -/
theorem pd_eps_nash_coop_le {σ₁ σ₂ : Bool → ℚ} {ε : ℚ}
    (hnash : IsEpsNash prisonersDilemmaGame ε σ₁ σ₂) :
    σ₁ true ≤ ε ∧ σ₂ true ≤ ε := by
  have h1 := hnash.1.2 (pureMixed false) (pureMixed_isMixed false)
  have h2 := hnash.2.2 (pureMixed false) (pureMixed_isMixed false)
  have hsum₁ : σ₁ true + σ₁ false = 1 := by
    have := hnash.1.1.2
    simp only [Fintype.sum_bool] at this
    linarith
  have hsum₂ : σ₂ true + σ₂ false = 1 := by
    have := hnash.2.1.2
    simp only [Fintype.sum_bool] at this
    linarith
  have hnn₁ : 0 ≤ σ₁ true := hnash.1.1.1 true
  have hnn₂ : 0 ≤ σ₂ true := hnash.2.1.1 true
  simp only [eu₁, eu₁Pure, eu₂, eu₂Pure, prisonersDilemmaGame, pureMixed, Fintype.sum_bool] at h1 h2
  norm_num at h1 h2
  constructor <;> nlinarith

end ConcreteGames

/-! ## §5 Constructive `ℝ`-Free $N$-Player Rational Nash & von Neumann Minimax over `ℚ` -/

section NPlayerNashAndMinimax

private theorem prod_le_one_of_unit {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ j ∈ S, 0 ≤ f j) (hf1 : ∀ j ∈ S, f j ≤ 1) :
    ∏ j ∈ S, f j ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := ih (fun j hj => hf0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf1 j (Finset.mem_insert_of_mem hj))
    have h0 : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj => hf0 j (Finset.mem_insert_of_mem hj)
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    nlinarith

/-- **Product Lipschitz Helper**: if `0 ≤ f j, g j ≤ 1` and `|f j - g j| ≤ δ` for all `j ∈ S`,
then `|∏ j ∈ S, f j - ∏ j ∈ S, g j| ≤ (S.card : ℚ) * δ`. -/
theorem abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (f g : ι → ℚ) {δ : ℚ}
    (hf : ∀ j ∈ S, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j ∈ S, 0 ≤ g j ∧ g j ≤ 1)
    (hδ : ∀ j ∈ S, |f j - g j| ≤ δ) :
    |(∏ j ∈ S, f j) - (∏ j ∈ S, g j)| ≤ (S.card : ℚ) * δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hpf_nn : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj => (hf j (Finset.mem_insert_of_mem hj)).1
    have hpf_le : ∏ j ∈ s, f j ≤ 1 :=
      prod_le_one_of_unit s f (fun j hj => (hf j (Finset.mem_insert_of_mem hj)).1)
        (fun j hj => (hf j (Finset.mem_insert_of_mem hj)).2)
    have hga : 0 ≤ g a ∧ g a ≤ 1 := hg a (Finset.mem_insert_self a s)
    have hih := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      (fun j hj => hδ j (Finset.mem_insert_of_mem hj))
    have hsplit : f a * (∏ j ∈ s, f j) - g a * (∏ j ∈ s, g j) =
        (f a - g a) * (∏ j ∈ s, f j) + g a * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) := by ring
    rw [hsplit]
    have h1 : |(f a - g a) * (∏ j ∈ s, f j)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hpf_nn]
      have hfa := hδ a (Finset.mem_insert_self a s)
      have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) hfa
      calc |f a - g a| * (∏ j ∈ s, f j) ≤ δ * 1 :=
            mul_le_mul hfa hpf_le hpf_nn hδ_nn
        _ = δ := mul_one δ
    have h2 : |g a * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j))| ≤ (s.card : ℚ) * δ := by
      rw [abs_mul, abs_of_nonneg hga.1]
      have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ a (Finset.mem_insert_self a s))
      calc g a * |(∏ j ∈ s, f j) - (∏ j ∈ s, g j)| ≤ 1 * ((s.card : ℚ) * δ) :=
            mul_le_mul hga.2 hih (abs_nonneg _) zero_le_one
        _ = (s.card : ℚ) * δ := one_mul _
    have htri := abs_add_le ((f a - g a) * (∏ j ∈ s, f j))
      (g a * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)))
    linarith

/-- A finite $N$-player normal-form game over `ℚ` with player set `ι` and action types `Act i`. -/
structure NPlayerGame (ι : Type*) (Act : ι → Type*) where
  /-- Player `i`'s rational payoff on pure action profile `a : (j : ι) → Act j`. -/
  u : ι → ((j : ι) → Act j) → ℚ

section NPlayerDefs

variable {ι : Type*} {Act : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (Act i)]

/-- A mixed strategy profile `σ` assigns a mixed strategy `σ i ∈ Δ_{Act i}` to every player `i`. -/
def IsMixedProfile (σ : (i : ι) → Act i → ℚ) : Prop :=
  ∀ i, IsMixed (σ i)

/-- Player `i`'s expected utility under mixed profile `σ`. -/
def euN (G : NPlayerGame ι Act) (i : ι) (σ : (j : ι) → Act j → ℚ) : ℚ :=
  ∑ a : ((j : ι) → Act j), (∏ j : ι, σ j (a j)) * G.u i a

/-- Player `i`'s expected utility when playing pure action `a₀ : Act i` against `σ_{-i}`. -/
def euNPure [∀ i, DecidableEq (Act i)] (G : NPlayerGame ι Act) (i : ι) (a₀ : Act i)
    (σ : (j : ι) → Act j → ℚ) : ℚ :=
  ∑ a : ((j : ι) → Act j),
    if a i = a₀ then (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.u i a else 0

/-- Exact multilinearity identity: `euN G i σ = ∑ a₀, σ i a₀ * euNPure G i a₀ σ`. -/
theorem euN_eq_sum_pure [∀ i, DecidableEq (Act i)] (G : NPlayerGame ι Act) (i : ι)
    (σ : (j : ι) → Act j → ℚ) :
    euN G i σ = ∑ a₀ : Act i, σ i a₀ * euNPure G i a₀ σ := by
  unfold euN euNPure
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hite :
      (∑ a₀ : Act i,
        σ i a₀ * (if a i = a₀ then (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.u i a else 0)) =
      σ i (a i) * ((∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.u i a) := by
    have hcongr :
        (∑ a₀ : Act i,
          σ i a₀ * (if a i = a₀ then (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.u i a else 0)) =
        ∑ a₀ : Act i,
          if a₀ = a i then σ i a₀ * ((∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.u i a)
          else 0 := by
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      by_cases h : a₀ = a i
      · subst h; simp
      · have h' : a i ≠ a₀ := Ne.symm h; simp [h, h']
    rw [hcongr, Finset.sum_ite_eq' Finset.univ (a i)]
    simp
  rw [hite, ← mul_assoc, Finset.mul_prod_erase Finset.univ (fun j => σ j (a j)) (Finset.mem_univ i)]

/-- Player `i`'s expected utility when unilaterally deviating to mixed strategy `τ : Act i → ℚ`. -/
def euNDev [∀ i, DecidableEq (Act i)] (G : NPlayerGame ι Act) (i : ι) (τ : Act i → ℚ)
    (σ : (j : ι) → Act j → ℚ) : ℚ :=
  ∑ a₀ : Act i, τ a₀ * euNPure G i a₀ σ

/-- A rational **`ε`-Nash Equilibrium** of an $N$-player game `G`. -/
def IsEpsNashN [∀ i, DecidableEq (Act i)] (G : NPlayerGame ι Act) (ε : ℚ)
    (σ : (j : ι) → Act j → ℚ) : Prop :=
  IsMixedProfile σ ∧ ∀ i : ι, ∀ τ : Act i → ℚ, IsMixed τ → euNDev G i τ σ ≤ euN G i σ + ε

/-- Uniform payoff bound `M ≥ 1` for an $N$-player game `G`. -/
def payoffBoundN (G : NPlayerGame ι Act) : ℚ :=
  1 + ∑ i : ι, ∑ a : ((j : ι) → Act j), |G.u i a|

theorem one_le_payoffBoundN (G : NPlayerGame ι Act) : 1 ≤ payoffBoundN G := by
  unfold payoffBoundN
  have hnn : 0 ≤ ∑ i : ι, ∑ a : ((j : ι) → Act j), |G.u i a| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem abs_uN_le_payoffBoundN (G : NPlayerGame ι Act) (i : ι) (a : (j : ι) → Act j) :
    |G.u i a| ≤ payoffBoundN G := by
  unfold payoffBoundN
  have h1 : |G.u i a| ≤ ∑ a' : ((j : ι) → Act j), |G.u i a'| :=
    Finset.single_le_sum (f := fun a' => |G.u i a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : ∑ a' : ((j : ι) → Act j), |G.u i a'| ≤
      ∑ j : ι, ∑ a' : ((j : ι) → Act j), |G.u j a'| :=
    Finset.single_le_sum (f := fun j => ∑ a' : ((j : ι) → Act j), |G.u j a'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

theorem abs_euNPure_le [∀ i, DecidableEq (Act i)] (G : NPlayerGame ι Act) (i : ι) (a₀ : Act i)
    {σ : (j : ι) → Act j → ℚ} (hσ : IsMixedProfile σ) :
    |euNPure G i a₀ σ| ≤ payoffBoundN G := by
  unfold euNPure
  calc |∑ a : ((j : ι) → Act j),
          if a i = a₀ then (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.u i a else 0|
      ≤ ∑ a : ((j : ι) → Act j),
          |if a i = a₀ then (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.u i a else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ((j : ι) → Act j), |G.u i a| := by
        refine Finset.sum_le_sum fun a _ => ?_
        split_ifs
        · have hp_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, σ j (a j) :=
            Finset.prod_nonneg fun j _ => (hσ j).1 (a j)
          have hp_le : ∏ j ∈ Finset.univ.erase i, σ j (a j) ≤ 1 :=
            prod_le_one_of_unit _ _ (fun j _ => (hσ j).1 (a j)) (fun j _ => (hσ j).le_one (a j))
          rw [abs_mul, abs_of_nonneg hp_nn]
          exact mul_le_of_le_one_left (abs_nonneg _) hp_le
        · simp
    _ ≤ payoffBoundN G := by
        unfold payoffBoundN
        have h2 : ∑ a : ((j : ι) → Act j), |G.u i a| ≤
            ∑ j : ι, ∑ a : ((j : ι) → Act j), |G.u j a| :=
          Finset.single_le_sum (f := fun j => ∑ a : ((j : ι) → Act j), |G.u j a|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        linarith

theorem abs_euN_le (G : NPlayerGame ι Act) (i : ι)
    {σ : (j : ι) → Act j → ℚ} (hσ : IsMixedProfile σ) :
    |euN G i σ| ≤ payoffBoundN G := by
  classical
  rw [euN_eq_sum_pure]
  calc |∑ a₀ : Act i, σ i a₀ * euNPure G i a₀ σ|
      ≤ ∑ a₀ : Act i, |σ i a₀ * euNPure G i a₀ σ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a₀ : Act i, σ i a₀ * |euNPure G i a₀ σ| := by
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        rw [abs_mul, abs_of_nonneg ((hσ i).1 a₀)]
    _ ≤ ∑ a₀ : Act i, σ i a₀ * payoffBoundN G :=
        Finset.sum_le_sum fun a₀ _ =>
          mul_le_mul_of_nonneg_left (abs_euNPure_le G i a₀ hσ) ((hσ i).1 a₀)
    _ = (∑ a₀ : Act i, σ i a₀) * payoffBoundN G := (Finset.sum_mul _ _ _).symm
    _ = payoffBoundN G := by rw [(hσ i).2, one_mul]

/-- Lipschitz bound for `euNPure` on the product of simplices. -/
theorem abs_euNPure_sub_le [∀ i, DecidableEq (Act i)] (G : NPlayerGame ι Act) (i : ι) (a₀ : Act i)
    {σ σ' : (j : ι) → Act j → ℚ} (hσ : IsMixedProfile σ) (hσ' : IsMixedProfile σ')
    {δ : ℚ} (hδ : ∀ j a, |σ j a - σ' j a| ≤ δ) :
    |euNPure G i a₀ σ - euNPure G i a₀ σ'| ≤
      (Fintype.card ((j : ι) → Act j) : ℚ) * (Fintype.card ι : ℚ) * payoffBoundN G * δ := by
  unfold euNPure
  rw [← Finset.sum_sub_distrib]
  have hM_nn : 0 ≤ payoffBoundN G := le_trans zero_le_one (one_le_payoffBoundN G)
  calc |∑ a : ((j : ι) → Act j),
          ((if a i = a₀ then (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.u i a else 0) -
           (if a i = a₀ then (∏ j ∈ Finset.univ.erase i, σ' j (a j)) * G.u i a else 0))|
      ≤ ∑ a : ((j : ι) → Act j),
          |(if a i = a₀ then (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.u i a else 0) -
           (if a i = a₀ then (∏ j ∈ Finset.univ.erase i, σ' j (a j)) * G.u i a else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : ((j : ι) → Act j), ((Fintype.card ι : ℚ) * payoffBoundN G * δ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        split_ifs
        · rw [← sub_mul, abs_mul]
          have hp := abs_prod_sub_prod_le (Finset.univ.erase i)
            (fun j => σ j (a j)) (fun j => σ' j (a j))
            (fun j _ => ⟨(hσ j).1 (a j), (hσ j).le_one (a j)⟩)
            (fun j _ => ⟨(hσ' j).1 (a j), (hσ' j).le_one (a j)⟩)
            (fun j _ => hδ j (a j))
          have hcard : ((Finset.univ.erase i).card : ℚ) ≤ (Fintype.card ι : ℚ) := by
            exact_mod_cast Finset.card_le_univ (Finset.univ.erase i)
          have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ i a₀)
          have hp' : |(∏ j ∈ Finset.univ.erase i, σ j (a j)) -
              (∏ j ∈ Finset.univ.erase i, σ' j (a j))| ≤ (Fintype.card ι : ℚ) * δ :=
            le_trans hp (mul_le_mul_of_nonneg_right hcard hδ_nn)
          have hmul := mul_le_mul hp' (abs_uN_le_payoffBoundN G i a) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hδ_nn)
          linarith
        · rw [sub_self, abs_zero]
          have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ i a₀)
          positivity
    _ = (Fintype.card ((j : ι) → Act j) : ℚ) * (Fintype.card ι : ℚ) * payoffBoundN G * δ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Lipschitz bound for `euN` on the product of simplices. -/
theorem abs_euN_sub_le (G : NPlayerGame ι Act) (i : ι)
    {σ σ' : (j : ι) → Act j → ℚ} (hσ : IsMixedProfile σ) (hσ' : IsMixedProfile σ')
    {δ : ℚ} (hδ : ∀ j a, |σ j a - σ' j a| ≤ δ) (hδ_nn : 0 ≤ δ) :
    |euN G i σ - euN G i σ'| ≤
      (Fintype.card ((j : ι) → Act j) : ℚ) * (Fintype.card ι : ℚ) * payoffBoundN G * δ := by
  unfold euN
  rw [← Finset.sum_sub_distrib]
  calc |∑ a : ((j : ι) → Act j),
          ((∏ j : ι, σ j (a j)) * G.u i a - (∏ j : ι, σ' j (a j)) * G.u i a)|
      ≤ ∑ a : ((j : ι) → Act j),
          |(∏ j : ι, σ j (a j)) * G.u i a - (∏ j : ι, σ' j (a j)) * G.u i a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : ((j : ι) → Act j), ((Fintype.card ι : ℚ) * payoffBoundN G * δ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← sub_mul, abs_mul]
        have hp := abs_prod_sub_prod_le Finset.univ
          (fun j => σ j (a j)) (fun j => σ' j (a j))
          (fun j _ => ⟨(hσ j).1 (a j), (hσ j).le_one (a j)⟩)
          (fun j _ => ⟨(hσ' j).1 (a j), (hσ' j).le_one (a j)⟩)
          (fun j _ => hδ j (a j))
        simp only [Finset.card_univ] at hp
        have hmul := mul_le_mul hp (abs_uN_le_payoffBoundN G i a) (abs_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hδ_nn)
        linarith
    _ = (Fintype.card ((j : ι) → Act j) : ℚ) * (Fintype.card ι : ℚ) * payoffBoundN G * δ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

section NPlayerNashFixedPoint

variable [∀ i, DecidableEq (Act i)]

/-- Player `i`'s positive deviation gain in an $N$-player game. -/
def nashGainN (G : NPlayerGame ι Act) (i : ι) (σ : (j : ι) → Act j → ℚ) (a₀ : Act i) : ℚ :=
  max 0 (euNPure G i a₀ σ - euN G i σ)

/-- Nash's 1951 continuous update map for player `i` in an $N$-player game. -/
def nashMapN (G : NPlayerGame ι Act) (i : ι) (σ : (j : ι) → Act j → ℚ) (a₀ : Act i) : ℚ :=
  (σ i a₀ + nashGainN G i σ a₀) / (1 + ∑ a' : Act i, nashGainN G i σ a')

theorem nashMapN_isMixed (G : NPlayerGame ι Act) (i : ι)
    {σ : (j : ι) → Act j → ℚ} (hσ : IsMixed (σ i)) :
    IsMixed (nashMapN G i σ) := by
  have hgnn : ∀ a, 0 ≤ nashGainN G i σ a := fun _ => le_max_left 0 _
  have hsum_nn : 0 ≤ ∑ a' : Act i, nashGainN G i σ a' := Finset.sum_nonneg fun a _ => hgnn a
  have hden_pos : 0 < 1 + ∑ a' : Act i, nashGainN G i σ a' := by linarith
  refine ⟨fun a => div_nonneg (add_nonneg (hσ.1 a) (hgnn a)) hden_pos.le, ?_⟩
  unfold nashMapN
  rw [← Finset.sum_div, Finset.sum_add_distrib, hσ.2, div_self (ne_of_gt hden_pos)]

theorem nashGainN_lip (G : NPlayerGame ι Act) (i : ι) (a₀ : Act i)
    {σ σ' : (j : ι) → Act j → ℚ} (hσ : IsMixedProfile σ) (hσ' : IsMixedProfile σ')
    {δ : ℚ} (hδ : ∀ j a, |σ j a - σ' j a| ≤ δ) :
    |nashGainN G i σ a₀ - nashGainN G i σ' a₀| ≤
      2 * (Fintype.card ((j : ι) → Act j) : ℚ) * (Fintype.card ι : ℚ) * payoffBoundN G * δ := by
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ i a₀)
  unfold nashGainN
  have h1 := abs_max_zero_sub_le (euNPure G i a₀ σ - euN G i σ) (euNPure G i a₀ σ' - euN G i σ')
  have hsub : (euNPure G i a₀ σ - euN G i σ) - (euNPure G i a₀ σ' - euN G i σ') =
      (euNPure G i a₀ σ - euNPure G i a₀ σ') - (euN G i σ - euN G i σ') := by ring
  rw [hsub] at h1
  have h2 := abs_sub (euNPure G i a₀ σ - euNPure G i a₀ σ') (euN G i σ - euN G i σ')
  have h3 := abs_euNPure_sub_le G i a₀ hσ hσ' hδ
  have h4 := abs_euN_sub_le G i hσ hσ' hδ hδ_nn
  linarith

theorem nashMapN_lip (G : NPlayerGame ι Act) (i : ι) (a₀ : Act i)
    {σ σ' : (j : ι) → Act j → ℚ} (hσ : IsMixedProfile σ) (hσ' : IsMixedProfile σ')
    {δ : ℚ} (hδ : ∀ j a, |σ j a - σ' j a| ≤ δ) :
    |nashMapN G i σ a₀ - nashMapN G i σ' a₀| ≤
      (1 + (1 + (Fintype.card (Act i) : ℚ)) *
        (2 * (Fintype.card ((j : ι) → Act j) : ℚ) * (Fintype.card ι : ℚ) *
          payoffBoundN G)) * δ := by
  set lg := 2 * (Fintype.card ((j : ι) → Act j) : ℚ) * (Fintype.card ι : ℚ) * payoffBoundN G
  have hglip : ∀ a', |nashGainN G i σ a' - nashGainN G i σ' a'| ≤ lg * δ := fun a' =>
    nashGainN_lip G i a' hσ hσ' hδ
  set n₁ := σ i a₀ + nashGainN G i σ a₀
  set n₂ := σ' i a₀ + nashGainN G i σ' a₀
  set d₁ := 1 + ∑ a' : Act i, nashGainN G i σ a'
  set d₂ := 1 + ∑ a' : Act i, nashGainN G i σ' a'
  have hgnn₁ : ∀ a', 0 ≤ nashGainN G i σ a' := fun _ => le_max_left 0 _
  have hgnn₂ : ∀ a', 0 ≤ nashGainN G i σ' a' := fun _ => le_max_left 0 _
  have hd₁ : 1 ≤ d₁ := by
    have : 0 ≤ ∑ a' : Act i, nashGainN G i σ a' := Finset.sum_nonneg fun a' _ => hgnn₁ a'
    linarith
  have hd₂ : 1 ≤ d₂ := by
    have : 0 ≤ ∑ a' : Act i, nashGainN G i σ' a' := Finset.sum_nonneg fun a' _ => hgnn₂ a'
    linarith
  have hn₂_nn : 0 ≤ n₂ := add_nonneg ((hσ' i).1 a₀) (hgnn₂ a₀)
  have hn₂_le : n₂ ≤ d₂ := by
    have ha_le : σ' i a₀ ≤ 1 := (hσ' i).le_one a₀
    have hg_le : nashGainN G i σ' a₀ ≤ ∑ a' : Act i, nashGainN G i σ' a' :=
      Finset.single_le_sum (fun a' _ => hgnn₂ a') (Finset.mem_univ a₀)
    linarith
  have hnum : |n₁ - n₂| ≤ δ + lg * δ := by
    have hsub : n₁ - n₂ = (σ i a₀ - σ' i a₀) + (nashGainN G i σ a₀ - nashGainN G i σ' a₀) := by
      dsimp [n₁, n₂]; ring
    rw [hsub]
    exact le_trans (abs_add_le _ _) (add_le_add (hδ i a₀) (hglip a₀))
  have hden : |d₁ - d₂| ≤ (Fintype.card (Act i) : ℚ) * (lg * δ) := by
    have hsub : d₁ - d₂ = ∑ a' : Act i, (nashGainN G i σ a' - nashGainN G i σ' a') := by
      dsimp [d₁, d₂]; rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc |∑ a' : Act i, (nashGainN G i σ a' - nashGainN G i σ' a')|
        ≤ ∑ a' : Act i, |nashGainN G i σ a' - nashGainN G i σ' a'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a' : Act i, (lg * δ) := Finset.sum_le_sum fun a' _ => hglip a'
      _ = (Fintype.card (Act i) : ℚ) * (lg * δ) := by simp
  have hmain := abs_div_sub_div_le (n₁ := n₁) (n₂ := n₂) (d₁ := d₁) (d₂ := d₂)
    hn₂_nn hn₂_le hd₁ hd₂
  change |n₁ / d₁ - n₂ / d₂| ≤ _
  have hrhs : δ + lg * δ + (Fintype.card (Act i) : ℚ) * (lg * δ) =
      (1 + (1 + (Fintype.card (Act i) : ℚ)) * lg) * δ := by ring
  linarith

/-- Quantitative quadratic gain bound for player `i` at a `γ`-approximate fixed point of
`nashMapN`. -/
theorem nashGainN_sq_le_of_approx_fix (G : NPlayerGame ι Act) (i : ι)
    {σ : (j : ι) → Act j → ℚ} (hσ : IsMixedProfile σ) {γ : ℚ} (hγ : 0 ≤ γ)
    (hfix : ∀ a, |nashMapN G i σ a - σ i a| ≤ γ) (a₀ : Act i) :
    (nashGainN G i σ a₀) ^ 2 ≤
      γ * (1 + 2 * payoffBoundN G * (Fintype.card (Act i) : ℚ)) *
        (4 * payoffBoundN G * (Fintype.card (Act i) : ℚ)) := by
  set M := payoffBoundN G
  set g := nashGainN G i σ
  set Gsum := ∑ a : Act i, g a
  have hM : 1 ≤ M := one_le_payoffBoundN G
  have hgnn : ∀ a, 0 ≤ g a := fun _ => le_max_left 0 _
  have hgle : ∀ a, g a ≤ 2 * M := fun a => by
    have h1 := (abs_le.mp (abs_euNPure_le G i a hσ)).2
    have h2 := (abs_le.mp (abs_euN_le G i hσ)).1
    exact max_le (by linarith) (by linarith)
  have hGsum_nn : 0 ≤ Gsum := Finset.sum_nonneg fun a _ => hgnn a
  have hGsum_le : Gsum ≤ 2 * M * (Fintype.card (Act i) : ℚ) := by
    calc Gsum ≤ ∑ _a : Act i, (2 * M) := Finset.sum_le_sum fun a _ => hgle a
      _ = 2 * M * (Fintype.card (Act i) : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hden_pos : 0 < 1 + Gsum := by linarith
  have hstep : ∀ a, |g a - σ i a * Gsum| ≤ γ * (1 + Gsum) := by
    intro a
    have h1 := hfix a
    have hid : nashMapN G i σ a - σ i a = (g a - σ i a * Gsum) / (1 + Gsum) := by
      change (σ i a + g a) / (1 + Gsum) - σ i a = (g a - σ i a * Gsum) / (1 + Gsum)
      field_simp [ne_of_gt hden_pos]; ring
    rw [hid, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos] at h1
    exact h1
  let Aneg := Finset.univ.filter fun a : Act i => euNPure G i a σ ≤ euN G i σ
  let Apos := Finset.univ.filter fun a : Act i => ¬ euNPure G i a σ ≤ euN G i σ
  have hg_neg : ∀ a ∈ Aneg, g a = 0 := fun a ha =>
    max_eq_left (by linarith [(Finset.mem_filter.mp ha).2])
  have hg_pos : ∀ a ∈ Apos, g a = euNPure G i a σ - euN G i σ := fun a ha =>
    max_eq_right (by linarith [not_le.mp (Finset.mem_filter.mp ha).2])
  have hzero : ∑ a : Act i, σ i a * (euNPure G i a σ - euN G i σ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hσ i).2, one_mul,
      ← euN_eq_sum_pure]
    exact sub_self (euN G i σ)
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun a : Act i => euNPure G i a σ ≤ euN G i σ)
    (fun a : Act i => σ i a * (euNPure G i a σ - euN G i σ))
  have hpos_eq : ∑ a : Act i, σ i a * g a =
      ∑ a ∈ Apos, σ i a * (euNPure G i a σ - euN G i σ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : Act i => euNPure G i a σ ≤ euN G i σ) (fun a => σ i a * g a)]
    have h1 : ∑ a ∈ Aneg, σ i a * g a = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hg_neg a ha, mul_zero]
    have h2 : ∑ a ∈ Apos, σ i a * g a = ∑ a ∈ Apos, σ i a * (euNPure G i a σ - euN G i σ) :=
      Finset.sum_congr rfl fun a ha => by rw [hg_pos a ha]
    change (∑ a ∈ Aneg, σ i a * g a) + (∑ a ∈ Apos, σ i a * g a) = _
    rw [h1, zero_add, h2]
  have hsum_le_neg : ∑ a : Act i, σ i a * g a ≤ 2 * M * ∑ a ∈ Aneg, σ i a := by
    have heq : ∑ a : Act i, σ i a * g a = ∑ a ∈ Aneg, σ i a * (euN G i σ - euNPure G i a σ) := by
      have hsub : ∑ a ∈ Aneg, σ i a * (euN G i σ - euNPure G i a σ) =
          -(∑ a ∈ Aneg, σ i a * (euNPure G i a σ - euN G i σ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpos_eq, hsub]
      change _ = -(∑ a ∈ Aneg, _)
      linarith [hsplit, hzero]
    rw [heq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := (abs_le.mp (abs_euN_le G i hσ)).2
    have h2 := (abs_le.mp (abs_euNPure_le G i a hσ)).1
    have hnn := (hσ i).1 a
    nlinarith
  have hupper : Gsum * ∑ a : Act i, σ i a * g a ≤
      2 * M * (Fintype.card (Act i) : ℚ) * (γ * (1 + Gsum)) := by
    have hwG : Gsum * ∑ a ∈ Aneg, σ i a ≤ (Fintype.card (Act i) : ℚ) * (γ * (1 + Gsum)) := by
      rw [Finset.mul_sum]
      calc ∑ a ∈ Aneg, Gsum * σ i a
          ≤ ∑ _a ∈ Aneg, (γ * (1 + Gsum)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h1 := (abs_le.mp (hstep a)).1
            rw [hg_neg a ha] at h1
            linarith
        _ = (Aneg.card : ℚ) * (γ * (1 + Gsum)) := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (Act i) : ℚ) * (γ * (1 + Gsum)) := by
            have hcard : (Aneg.card : ℚ) ≤ (Fintype.card (Act i) : ℚ) := by
              exact_mod_cast Finset.card_le_univ Aneg
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    calc Gsum * ∑ a : Act i, σ i a * g a
        ≤ Gsum * (2 * M * ∑ a ∈ Aneg, σ i a) := mul_le_mul_of_nonneg_left hsum_le_neg hGsum_nn
      _ = 2 * M * (Gsum * ∑ a ∈ Aneg, σ i a) := by ring
      _ ≤ 2 * M * ((Fintype.card (Act i) : ℚ) * (γ * (1 + Gsum))) :=
          mul_le_mul_of_nonneg_left hwG (by linarith)
      _ = 2 * M * (Fintype.card (Act i) : ℚ) * (γ * (1 + Gsum)) := by ring
  have hlower : (∑ a : Act i, (g a) ^ 2) - γ * (1 + Gsum) * Gsum ≤
      Gsum * ∑ a : Act i, σ i a * g a := by
    have hrew : Gsum * ∑ a : Act i, σ i a * g a = ∑ a : Act i, g a * (σ i a * Gsum) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew]
    have hterm : ∑ a : Act i, ((g a) ^ 2 - γ * (1 + Gsum) * g a) ≤
        ∑ a : Act i, g a * (σ i a * Gsum) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 := (abs_le.mp (hstep a)).2
      have hnn := hgnn a
      nlinarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hterm
    exact hterm
  have hsq_sum : ∑ a : Act i, (g a) ^ 2 ≤
      γ * (1 + Gsum) * (Gsum + 2 * M * (Fintype.card (Act i) : ℚ)) := by linarith
  have hsq_a0 : (g a₀) ^ 2 ≤ ∑ a : Act i, (g a) ^ 2 :=
    Finset.single_le_sum (fun a _ => sq_nonneg (g a)) (Finset.mem_univ a₀)
  have hmon : γ * (1 + Gsum) * (Gsum + 2 * M * (Fintype.card (Act i) : ℚ)) ≤
      γ * (1 + 2 * M * (Fintype.card (Act i) : ℚ)) *
        (4 * M * (Fintype.card (Act i) : ℚ)) := by
    have h1 : 1 + Gsum ≤ 1 + 2 * M * (Fintype.card (Act i) : ℚ) := by linarith
    have h2 : Gsum + 2 * M * (Fintype.card (Act i) : ℚ) ≤
        4 * M * (Fintype.card (Act i) : ℚ) := by linarith
    have h3 : (1 + Gsum) * (Gsum + 2 * M * (Fintype.card (Act i) : ℚ)) ≤
        (1 + 2 * M * (Fintype.card (Act i) : ℚ)) * (4 * M * (Fintype.card (Act i) : ℚ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc γ * (1 + Gsum) * (Gsum + 2 * M * (Fintype.card (Act i) : ℚ))
        = γ * ((1 + Gsum) * (Gsum + 2 * M * (Fintype.card (Act i) : ℚ))) := by ring
      _ ≤ γ * ((1 + 2 * M * (Fintype.card (Act i) : ℚ)) *
            (4 * M * (Fintype.card (Act i) : ℚ))) := mul_le_mul_of_nonneg_left h3 hγ
      _ = γ * (1 + 2 * M * (Fintype.card (Act i) : ℚ)) *
            (4 * M * (Fintype.card (Act i) : ℚ)) := by ring
  exact le_trans hsq_a0 (le_trans hsq_sum hmon)

/-- **FLAGSHIP CONSTRUCTIVE `ℝ`-FREE $N$-PLAYER APPROXIMATE NASH EQUILIBRIUM THEOREM OVER `ℚ`**:
Every finite $N$-player normal-form game `G` over `ℚ` admits a rational `ε`-Nash equilibrium
profile `σ : (i : ι) → Act i → ℚ` for every `ε > 0`, proved 100% `ℝ`-free from
`Rati.Math.Sperner.approx_brouwer_cube_rat`! -/
theorem approx_nash_nplayer_rat [∀ i, Nonempty (Act i)]
    (G : NPlayerGame ι Act) {ε : ℚ} (hε : 0 < ε) :
    ∃ σ : (i : ι) → Act i → ℚ, IsEpsNashN G ε σ := by
  set M : ℚ := payoffBoundN G
  set cMax : ℚ := 1 + ∑ i : ι, (Fintype.card (Act i) : ℚ)
  set cI : ℚ := (Fintype.card ι : ℚ)
  set cProf : ℚ := (Fintype.card ((j : ι) → Act j) : ℚ)
  have hM : 1 ≤ M := one_le_payoffBoundN G
  have hcMax_pos : 0 < cMax := by
    have : 0 ≤ ∑ i : ι, (Fintype.card (Act i) : ℚ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hcard_le : ∀ i : ι, (Fintype.card (Act i) : ℚ) ≤ cMax := fun i => by
    have h1 : (Fintype.card (Act i) : ℚ) ≤ ∑ j : ι, (Fintype.card (Act j) : ℚ) :=
      Finset.single_le_sum (f := fun j => (Fintype.card (Act j) : ℚ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    dsimp [cMax]; linarith
  let F : ((Σ i : ι, Act i) → ℚ) → (Σ i : ι, Act i) → ℚ := fun z =>
    let p : (i : ι) → Act i → ℚ := fun i => retractSimplex (fun a => z ⟨i, a⟩)
    fun q => nashMapN G q.1 p q.2
  have hF_map : ∀ z, IsOracle z → IsOracle (F z) := by
    intro z hz ⟨i, a⟩
    let p : (j : ι) → Act j → ℚ := fun j => retractSimplex (fun a' => z ⟨j, a'⟩)
    have hp : IsMixed (p i) := retractSimplex_isMixed (fun a' => (hz ⟨i, a'⟩).1)
    have hm := nashMapN_isMixed G i (σ := p) hp
    exact ⟨hm.1 a, hm.le_one a⟩
  set Kret : ℚ := 2 + cMax
  set L : ℚ := (1 + (1 + cMax) * (2 * cProf * cI * M)) * Kret
  have hKret_pos : 0 < Kret := by dsimp [Kret]; linarith
  have hL_nn : 0 ≤ L := by positivity
  have hF_lip : ∀ z₁ z₂, IsOracle z₁ → IsOracle z₂ → ∀ δ : ℚ,
      (∀ q, |z₁ q - z₂ q| ≤ δ) → ∀ q, |F z₁ q - F z₂ q| ≤ L * δ := by
    intro z₁ z₂ hz₁ hz₂ δ hδ ⟨i, a⟩
    have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ ⟨i, a⟩)
    let p₁ : (j : ι) → Act j → ℚ := fun j => retractSimplex (fun a' => z₁ ⟨j, a'⟩)
    let p₂ : (j : ι) → Act j → ℚ := fun j => retractSimplex (fun a' => z₂ ⟨j, a'⟩)
    have hp₁ : IsMixedProfile p₁ := fun j => retractSimplex_isMixed (fun a' => (hz₁ ⟨j, a'⟩).1)
    have hp₂ : IsMixedProfile p₂ := fun j => retractSimplex_isMixed (fun a' => (hz₂ ⟨j, a'⟩).1)
    have hδp : ∀ j a', |p₁ j a' - p₂ j a'| ≤ Kret * δ := fun j a' =>
      le_trans (retractSimplex_lip (fun x => (hz₂ ⟨j, x⟩).1) (fun x => hδ ⟨j, x⟩) a')
        (mul_le_mul_of_nonneg_right (by dsimp [Kret]; linarith [hcard_le j]) hδ_nn)
    have h1 := nashMapN_lip G i a hp₁ hp₂ hδp
    have hle_c : (1 + (1 + (Fintype.card (Act i) : ℚ)) * (2 * cProf * cI * M)) ≤
        (1 + (1 + cMax) * (2 * cProf * cI * M)) := by
      have hfac : 0 ≤ 2 * cProf * cI * M := by positivity
      have hi := hcard_le i
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right hle_c (mul_nonneg hKret_pos.le hδ_nn)
    calc |nashMapN G i p₁ a - nashMapN G i p₂ a|
        ≤ (1 + (1 + (Fintype.card (Act i) : ℚ)) * (2 * cProf * cI * M)) * (Kret * δ) := h1
      _ ≤ (1 + (1 + cMax) * (2 * cProf * cI * M)) * (Kret * δ) := h2
      _ = L * δ := by dsimp [L]; ring
  set Cmax : ℚ := (1 + 2 * M * cMax) * (4 * M * cMax)
  have hCmax_pos : 0 < Cmax := by positivity
  set η : ℚ := ε ^ 2 / (Kret * Cmax)
  have hη_pos : 0 < η := div_pos (sq_pos_of_pos hε) (mul_pos hKret_pos hCmax_pos)
  obtain ⟨zStar, hzStar, hfix⟩ := approx_reflective_oracle_rat F hF_map L hL_nn hF_lip η hη_pos
  let p : (j : ι) → Act j → ℚ := fun j => retractSimplex (fun a' => zStar ⟨j, a'⟩)
  have hp : IsMixedProfile p := fun j => retractSimplex_isMixed (fun a' => (hzStar ⟨j, a'⟩).1)
  set γ : ℚ := Kret * η
  have hγ_nn : 0 ≤ γ := mul_nonneg hKret_pos.le hη_pos.le
  have hfixN : ∀ i a, |nashMapN G i p a - p i a| ≤ γ := by
    intro i a
    have hm := nashMapN_isMixed G i (hp i)
    rw [← retractSimplex_eq_self hm a]
    have h1 := retractSimplex_lip (fun a' => (hzStar ⟨i, a'⟩).1)
      (fun a' => by have hq := hfix ⟨i, a'⟩; rw [abs_sub_comm] at hq; exact hq) a
    exact le_trans h1
      (mul_le_mul_of_nonneg_right (by dsimp [Kret]; linarith [hcard_le i]) hη_pos.le)
  have hγC : γ * Cmax = ε ^ 2 := by
    dsimp [γ, η]; field_simp [ne_of_gt hKret_pos, ne_of_gt hCmax_pos]
  refine ⟨p, hp, fun i τ hτ => ?_⟩
  have hpure : ∀ a₀ : Act i, euNPure G i a₀ p ≤ euN G i p + ε := by
    intro a₀
    have hsq := nashGainN_sq_le_of_approx_fix G i hp hγ_nn (hfixN i) a₀
    have hmon : (1 + 2 * M * (Fintype.card (Act i) : ℚ)) *
        (4 * M * (Fintype.card (Act i) : ℚ)) ≤ Cmax := by
      have hi := hcard_le i
      have h1 : 1 + 2 * M * (Fintype.card (Act i) : ℚ) ≤ 1 + 2 * M * cMax := by nlinarith
      have h2 : 4 * M * (Fintype.card (Act i) : ℚ) ≤ 4 * M * cMax := by nlinarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hsq' : (nashGainN G i p a₀) ^ 2 ≤ ε ^ 2 := by
      have hmul : γ * (1 + 2 * M * (Fintype.card (Act i) : ℚ)) *
          (4 * M * (Fintype.card (Act i) : ℚ)) ≤ γ * Cmax := by
        calc γ * (1 + 2 * M * (Fintype.card (Act i) : ℚ)) *
              (4 * M * (Fintype.card (Act i) : ℚ))
            = γ * ((1 + 2 * M * (Fintype.card (Act i) : ℚ)) *
                (4 * M * (Fintype.card (Act i) : ℚ))) := by ring
          _ ≤ γ * Cmax := mul_le_mul_of_nonneg_left hmon hγ_nn
      linarith
    have hgle : nashGainN G i p a₀ ≤ ε := by
      by_contra hlt
      push Not at hlt
      have hnn : 0 ≤ nashGainN G i p a₀ := le_max_left 0 _
      nlinarith
    have hmax : euNPure G i a₀ p - euN G i p ≤ nashGainN G i p a₀ :=
      le_max_right 0 _
    linarith
  unfold euNDev
  calc ∑ a₀ : Act i, τ a₀ * euNPure G i a₀ p
      ≤ ∑ a₀ : Act i, τ a₀ * (euN G i p + ε) :=
        Finset.sum_le_sum fun a₀ _ => mul_le_mul_of_nonneg_left (hpure a₀) (hτ.1 a₀)
    _ = (∑ a₀ : Act i, τ a₀) * (euN G i p + ε) := (Finset.sum_mul _ _ _).symm
    _ = euN G i p + ε := by rw [hτ.2, one_mul]

end NPlayerNashFixedPoint

end NPlayerDefs

/-! ### Constructive `ℝ`-Free von Neumann Minimax Theorem over `ℚ` -/

section Minimax

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Zero-sum bimatrix game induced by Player 1's rational payoff matrix `u : A → B → ℚ`. -/
def zeroSumGame (u : A → B → ℚ) : BimatrixGame A B where
  u₁ := u
  u₂ a b := -u a b

theorem eu₂_zeroSumGame (u : A → B → ℚ) (σ₁ : A → ℚ) (σ₂ : B → ℚ) :
    eu₂ (zeroSumGame u) σ₁ σ₂ = -eu₁ (zeroSumGame u) σ₁ σ₂ := by
  unfold eu₂ eu₂Pure eu₁ eu₁Pure zeroSumGame
  simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Constructive `ℝ`-Free von Neumann Minimax Theorem over `ℚ`**:
For ANY finite 2-player zero-sum rational payoff matrix `u : A → B → ℚ` and ANY `ε > 0`, there
exist rational mixed strategies `(σ₁, σ₂) ∈ Δ_A × Δ_B` forming an `ε`-saddle point:
1. `∀ σ₁' ∈ Δ_A, eu₁ (zeroSumGame u) σ₁' σ₂ ≤ eu₁ (zeroSumGame u) σ₁ σ₂ + ε / 2`,
2. `∀ σ₂' ∈ Δ_B, eu₁ (zeroSumGame u) σ₁ σ₂ - ε / 2 ≤ eu₁ (zeroSumGame u) σ₁ σ₂'`, and
3. **Minimax duality gap `≤ ε`**:
   `∀ σ₁' ∈ Δ_A, ∀ σ₂' ∈ Δ_B, eu₁ (zeroSumGame u) σ₁' σ₂ - eu₁ (zeroSumGame u) σ₁ σ₂' ≤ ε`! -/
theorem minimax_von_neumann_rat [Nonempty A] [Nonempty B]
    (u : A → B → ℚ) {ε : ℚ} (hε : 0 < ε) :
    ∃ (σ₁ : A → ℚ) (σ₂ : B → ℚ),
      IsMixed σ₁ ∧ IsMixed σ₂ ∧
      (∀ σ₁' : A → ℚ, IsMixed σ₁' →
        eu₁ (zeroSumGame u) σ₁' σ₂ ≤ eu₁ (zeroSumGame u) σ₁ σ₂ + ε / 2) ∧
      (∀ σ₂' : B → ℚ, IsMixed σ₂' →
        eu₁ (zeroSumGame u) σ₁ σ₂ - ε / 2 ≤ eu₁ (zeroSumGame u) σ₁ σ₂') ∧
      (∀ (σ₁' : A → ℚ) (σ₂' : B → ℚ), IsMixed σ₁' → IsMixed σ₂' →
        eu₁ (zeroSumGame u) σ₁' σ₂ - eu₁ (zeroSumGame u) σ₁ σ₂' ≤ ε) := by
  obtain ⟨σ₁, σ₂, hbr₁, hbr₂⟩ := approx_nash_exists_rat (zeroSumGame u) (by linarith : 0 < ε / 2)
  have h1 : ∀ σ₁', IsMixed σ₁' →
      eu₁ (zeroSumGame u) σ₁' σ₂ ≤ eu₁ (zeroSumGame u) σ₁ σ₂ + ε / 2 := hbr₁.2
  have h2 : ∀ σ₂', IsMixed σ₂' →
      eu₁ (zeroSumGame u) σ₁ σ₂ - ε / 2 ≤ eu₁ (zeroSumGame u) σ₁ σ₂' := fun σ₂' hσ₂' => by
    have h := hbr₂.2 σ₂' hσ₂'
    rw [eu₂_zeroSumGame, eu₂_zeroSumGame] at h
    linarith
  exact ⟨σ₁, σ₂, hbr₁.1, hbr₂.1, h1, h2, fun σ₁' σ₂' hσ₁' hσ₂' => by
    linarith [h1 σ₁' hσ₁', h2 σ₂' hσ₂']⟩

/-- **Uniqueness of the Rational Minimax Value**: any two approximate saddle points `(σ₁, σ₂)`
(tolerance `ε₁`) and `(τ₁, τ₂)` (tolerance `ε₂`) have expected payoffs within `ε₁ + ε₂`. -/
theorem minimax_value_unique (u : A → B → ℚ)
    {σ₁ τ₁ : A → ℚ} {σ₂ τ₂ : B → ℚ} {ε₁ ε₂ : ℚ}
    (hσ₁ : IsMixed σ₁) (hσ₂ : IsMixed σ₂) (hτ₁ : IsMixed τ₁) (hτ₂ : IsMixed τ₂)
    (h1_hi : ∀ σ₁', IsMixed σ₁' → eu₁ (zeroSumGame u) σ₁' σ₂ ≤ eu₁ (zeroSumGame u) σ₁ σ₂ + ε₁)
    (h1_lo : ∀ σ₂', IsMixed σ₂' → eu₁ (zeroSumGame u) σ₁ σ₂ - ε₁ ≤ eu₁ (zeroSumGame u) σ₁ σ₂')
    (h2_hi : ∀ τ₁', IsMixed τ₁' → eu₁ (zeroSumGame u) τ₁' τ₂ ≤ eu₁ (zeroSumGame u) τ₁ τ₂ + ε₂)
    (h2_lo : ∀ τ₂', IsMixed τ₂' → eu₁ (zeroSumGame u) τ₁ τ₂ - ε₂ ≤ eu₁ (zeroSumGame u) τ₁ τ₂') :
    |eu₁ (zeroSumGame u) σ₁ σ₂ - eu₁ (zeroSumGame u) τ₁ τ₂| ≤ ε₁ + ε₂ := by
  have ha := h1_lo τ₂ hτ₂
  have hb := h2_hi σ₁ hσ₁
  have hc := h2_lo σ₂ hσ₂
  have hd := h1_hi τ₁ hτ₁
  rw [abs_le]
  constructor <;> linarith

end Minimax

end NPlayerNashAndMinimax

/-! ## §6 Concrete Probabilistic Oracle Program Syntax (`OracleProg`) & `LIA` Bridge -/

section OraclePrograms

/-- **Concrete Bounded-Depth Probabilistic Oracle Program Syntax (`OracleProg Q`)**:
Computes a rational acceptance probability in `[0, 1]` given any oracle `O : Q → ℚ`, with
automatic `[0, 1]`-boundedness and automatic `queryDepth`-Lipschitzness! -/
inductive OracleProg (Q : Type*) : Type _
  /-- Return Boolean output `b` (`true ↦ 1`, `false ↦ 0`). -/
  | ret (b : Bool)
  /-- Biased rational coin flip with probability `p ∈ [0, 1]`. -/
  | flip (p : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) (t f : OracleProg Q)
  /-- Query oracle `O q ∈ [0, 1]` and branch to `t` with probability `O q`, `f` with `1 - O q`. -/
  | query (q : Q) (t f : OracleProg Q)

/-- Exact rational acceptance probability of `prog` given oracle `O : Q → ℚ`. -/
def OracleProg.eval {Q : Type*} (O : Q → ℚ) : OracleProg Q → ℚ
  | .ret true => 1
  | .ret false => 0
  | .flip p _ t f => p * t.eval O + (1 - p) * f.eval O
  | .query q t f => O q * t.eval O + (1 - O q) * f.eval O

/-- Maximum number of oracle queries along any execution path of `prog`. -/
def OracleProg.queryDepth {Q : Type*} : OracleProg Q → ℕ
  | .ret _ => 0
  | .flip _ _ t f => max t.queryDepth f.queryDepth
  | .query _ t f => 1 + max t.queryDepth f.queryDepth

/-- Automatic `[0, 1]`-boundedness of every `OracleProg Q`. -/
theorem OracleProg.eval_mem_unit {Q : Type*} {O : Q → ℚ} (hO : IsOracle O) (prog : OracleProg Q) :
    0 ≤ prog.eval O ∧ prog.eval O ≤ 1 := by
  induction prog with
  | ret b => cases b <;> simp [OracleProg.eval]
  | flip p hp t f iht ihf =>
    simp only [OracleProg.eval]
    constructor <;> nlinarith [hp.1, hp.2, iht.1, iht.2, ihf.1, ihf.2]
  | query q t f iht ihf =>
    simp only [OracleProg.eval]
    have hq := hO q
    constructor <;> nlinarith [hq.1, hq.2, iht.1, iht.2, ihf.1, ihf.2]

/-- Automatic `queryDepth`-Lipschitzness of every `OracleProg Q` in `O` (zero manual Lipschitz
boilerplate!). -/
theorem OracleProg.eval_lip {Q : Type*} {O₁ O₂ : Q → ℚ} (hO₁ : IsOracle O₁) (hO₂ : IsOracle O₂)
    {δ : ℚ} (hδ_nn : 0 ≤ δ) (hδ : ∀ q, |O₁ q - O₂ q| ≤ δ) (prog : OracleProg Q) :
    |prog.eval O₁ - prog.eval O₂| ≤ (prog.queryDepth : ℚ) * δ := by
  induction prog with
  | ret b => cases b <;> simp [OracleProg.eval, OracleProg.queryDepth]
  | flip p hp t f iht ihf =>
    simp only [OracleProg.eval, OracleProg.queryDepth]
    have hsub : (p * t.eval O₁ + (1 - p) * f.eval O₁) -
        (p * t.eval O₂ + (1 - p) * f.eval O₂) =
        p * (t.eval O₁ - t.eval O₂) + (1 - p) * (f.eval O₁ - f.eval O₂) := by ring
    rw [hsub]
    have ht_le : (t.queryDepth : ℚ) ≤ ((max t.queryDepth f.queryDepth : ℕ) : ℚ) := by
      exact_mod_cast le_max_left t.queryDepth f.queryDepth
    have hf_le : (f.queryDepth : ℚ) ≤ ((max t.queryDepth f.queryDepth : ℕ) : ℚ) := by
      exact_mod_cast le_max_right t.queryDepth f.queryDepth
    calc |p * (t.eval O₁ - t.eval O₂) + (1 - p) * (f.eval O₁ - f.eval O₂)|
        ≤ |p * (t.eval O₁ - t.eval O₂)| + |(1 - p) * (f.eval O₁ - f.eval O₂)| := abs_add_le _ _
      _ = p * |t.eval O₁ - t.eval O₂| + (1 - p) * |f.eval O₁ - f.eval O₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp.1, abs_of_nonneg (a := 1 - p) (by linarith [hp.2])]
      _ ≤ p * ((t.queryDepth : ℚ) * δ) + (1 - p) * ((f.queryDepth : ℚ) * δ) := by
          have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
          exact add_le_add (mul_le_mul_of_nonneg_left iht hp.1)
            (mul_le_mul_of_nonneg_left ihf hp1)
      _ ≤ p * (((max t.queryDepth f.queryDepth : ℕ) : ℚ) * δ) +
          (1 - p) * (((max t.queryDepth f.queryDepth : ℕ) : ℚ) * δ) := by
          have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_le hδ_nn) hp.1)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_le hδ_nn) hp1)
      _ = ((max t.queryDepth f.queryDepth : ℕ) : ℚ) * δ := by ring
  | query q t f iht ihf =>
    simp only [OracleProg.eval, OracleProg.queryDepth, Nat.cast_add, Nat.cast_one]
    have hsub : (O₁ q * t.eval O₁ + (1 - O₁ q) * f.eval O₁) -
        (O₂ q * t.eval O₂ + (1 - O₂ q) * f.eval O₂) =
        (O₁ q - O₂ q) * (t.eval O₁ - f.eval O₁) +
          (O₂ q * (t.eval O₁ - t.eval O₂) + (1 - O₂ q) * (f.eval O₁ - f.eval O₂)) := by ring
    rw [hsub]
    have hq₂ := hO₂ q
    have ht₁ := t.eval_mem_unit hO₁
    have hf₁ := f.eval_mem_unit hO₁
    have htf : |t.eval O₁ - f.eval O₁| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h1 : |(O₁ q - O₂ q) * (t.eval O₁ - f.eval O₁)| ≤ δ := by
      rw [abs_mul]
      calc |O₁ q - O₂ q| * |t.eval O₁ - f.eval O₁| ≤ δ * 1 :=
            mul_le_mul (hδ q) htf (abs_nonneg _) hδ_nn
        _ = δ := mul_one δ
    have ht_le : (t.queryDepth : ℚ) ≤ ((max t.queryDepth f.queryDepth : ℕ) : ℚ) := by
      exact_mod_cast le_max_left t.queryDepth f.queryDepth
    have hf_le : (f.queryDepth : ℚ) ≤ ((max t.queryDepth f.queryDepth : ℕ) : ℚ) := by
      exact_mod_cast le_max_right t.queryDepth f.queryDepth
    have h2 : |O₂ q * (t.eval O₁ - t.eval O₂) + (1 - O₂ q) * (f.eval O₁ - f.eval O₂)| ≤
        ((max t.queryDepth f.queryDepth : ℕ) : ℚ) * δ := by
      calc |O₂ q * (t.eval O₁ - t.eval O₂) + (1 - O₂ q) * (f.eval O₁ - f.eval O₂)|
          ≤ |O₂ q * (t.eval O₁ - t.eval O₂)| + |(1 - O₂ q) * (f.eval O₁ - f.eval O₂)| :=
            abs_add_le _ _
        _ = O₂ q * |t.eval O₁ - t.eval O₂| + (1 - O₂ q) * |f.eval O₁ - f.eval O₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hq₂.1,
              abs_of_nonneg (a := 1 - O₂ q) (by linarith [hq₂.2])]
        _ ≤ O₂ q * ((t.queryDepth : ℚ) * δ) + (1 - O₂ q) * ((f.queryDepth : ℚ) * δ) := by
            have hq21 : 0 ≤ 1 - O₂ q := by linarith [hq₂.2]
            exact add_le_add (mul_le_mul_of_nonneg_left iht hq₂.1)
              (mul_le_mul_of_nonneg_left ihf hq21)
        _ ≤ O₂ q * (((max t.queryDepth f.queryDepth : ℕ) : ℚ) * δ) +
            (1 - O₂ q) * (((max t.queryDepth f.queryDepth : ℕ) : ℚ) * δ) := by
            have hq21 : 0 ≤ 1 - O₂ q := by linarith [hq₂.2]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_le hδ_nn) hq₂.1)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_le hδ_nn) hq21)
        _ = ((max t.queryDepth f.queryDepth : ℕ) : ℚ) * δ := by ring
    have htri := abs_add_le ((O₁ q - O₂ q) * (t.eval O₁ - f.eval O₁))
      (O₂ q * (t.eval O₁ - t.eval O₂) + (1 - O₂ q) * (f.eval O₁ - f.eval O₂))
    linarith

/-- **Zero-Boilerplate Threshold Reflective Oracle for Concrete `OracleProg` Machines**:
For ANY finite family of concrete probabilistic oracle programs `progs : M → OracleProg (M × T)`
and ANY finite threshold set `thresh : T → ℚ`, there exists a rational `(δ, ε)`-threshold
reflective oracle `O : M × T → ℚ` (with ZERO manual Lipschitz or boundedness proofs!). -/
theorem threshold_reflective_oracle_prog_rat {M T : Type*} [Finite M] [Finite T]
    (thresh : T → ℚ) (progs : M → OracleProg (M × T))
    (δ : ℚ) (hδ : 0 < δ) (ε : ℚ) (hε : 0 < ε) :
    ∃ O : M × T → ℚ,
      IsOracle O ∧
      (∀ m t, |O (m, t) - ctsIndGt δ ((progs m).eval O) (thresh t)| ≤ ε) ∧
      (∀ m t, thresh t + δ ≤ (progs m).eval O → 1 - ε ≤ O (m, t)) ∧
      (∀ m t, (progs m).eval O ≤ thresh t → O (m, t) ≤ ε) := by
  classical
  by_cases hT : Nonempty T
  · have _ : Fintype M := Fintype.ofFinite M
    have _ : Fintype T := Fintype.ofFinite T
    let L : ℚ := ∑ m : M, ((progs m).queryDepth : ℚ)
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine threshold_reflective_oracle_rat thresh (fun O m => (progs m).eval O)
      (fun O hO m => (progs m).eval_mem_unit hO) L hL_nn ?_ δ hδ ε hε
    intro O₁ O₂ hO₁ hO₂ η hη m
    have hη_nn : 0 ≤ η := le_trans (abs_nonneg _) (hη (m, Classical.arbitrary T))
    have h1 := (progs m).eval_lip hO₁ hO₂ hη_nn hη
    have hle : ((progs m).queryDepth : ℚ) ≤ L :=
      Finset.single_le_sum (f := fun m' => ((progs m').queryDepth : ℚ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ m)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hle hη_nn)
  · refine ⟨fun _ => 0, fun q => (hT ⟨q.2⟩).elim,
      fun _ t => (hT ⟨t⟩).elim, fun _ t _ => (hT ⟨t⟩).elim, fun _ t _ => (hT ⟨t⟩).elim⟩

/-- **Concrete Reflective Liar Program**: `query () (ret false) (ret true)`. -/
def liarProg : OracleProg Unit := .query () (.ret false) (.ret true)

theorem liarProg_eval (O : Unit → ℚ) : liarProg.eval O = liarResponse O () := by
  simp [liarProg, OracleProg.eval, liarResponse]

/-- **Concrete Reflective `FairBot` vs `FairBot` Arena** (`Bool` indexes `{true = A, false = B}`):
Each bot queries the oracle on whether the other bot cooperates, and returns that answer! -/
def reflFairBotArena : Bool → OracleProg Bool
  | true => .query false (.ret true) (.ret false)
  | false => .query true (.ret true) (.ret false)

/-- **Concrete Reflective `FairBot` vs `DefectBot` Arena**:
`true = FairBot` queries `false`; `false = DefectBot` unconditionally returns `false`. -/
def reflFairVsDefectArena : Bool → OracleProg Bool
  | true => .query false (.ret true) (.ret false)
  | false => .ret false

/-- Mutual cooperation `O = (1, 1)` is an exact `0`-reflective oracle for `reflFairBotArena`. -/
theorem reflFairBotArena_coop_fixed :
    IsEpsReflectiveOracle (fun O b => (reflFairBotArena b).eval O) 0 (fun _ => 1) := by
  refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun b => ?_⟩
  cases b <;> simp [reflFairBotArena, OracleProg.eval]

/-- Against `DefectBot`, mutual defection `O = (0, 0)` is the **UNIQUE** `0`-reflective oracle! -/
theorem reflFairVsDefectArena_unique_defect (O : Bool → ℚ) :
    IsEpsReflectiveOracle (fun O b => (reflFairVsDefectArena b).eval O) 0 O ↔
      (O true = 0 ∧ O false = 0) := by
  constructor
  · rintro ⟨_, hfix⟩
    have hF := hfix false
    have hT := hfix true
    simp only [reflFairVsDefectArena, OracleProg.eval, mul_one, mul_zero, add_zero, sub_zero,
      abs_nonpos_iff, sub_eq_zero] at hF hT
    exact ⟨by rw [hT, hF], hF⟩
  · rintro ⟨hT, hF⟩
    refine ⟨fun b => by cases b <;> simp [hT, hF], fun b => ?_⟩
    cases b <;> simp [reflFairVsDefectArena, OracleProg.eval, hT, hF]

/-- **Direct `LIA` ⟹ `ε`-Reflective Oracle Bridge (`lia_converges_to_eps_reflective_oracle`)**:
Suppose a `[0, 1]`-valued Logical Inductor market `P : Market Φ ℚ` has Cauchy-convergent prices on
a finite set of oracle-query claims `enc : Q → Φ` (automatically guaranteed by
`Complete.unconditional_lia_exists_over_rat`!) and satisfies one-step delayed reflection against an
`L`-Lipschitz machine-response functional `F : (Q → ℚ) → Q → ℚ`
(`∀ γ > 0, ∃ N, ∀ n ≥ N, ∀ q, |P (n + 1) (enc q) - F (fun q' => P n (enc q')) q| ≤ γ`).
Then for EVERY `ε > 0`, eventually `fun q => P n (enc q)` **IS an `ε`-Reflective Oracle for `F`**!
-/
theorem lia_converges_to_eps_reflective_oracle {Φ Q : Type*} [Finite Q]
    (P : Market Φ ℚ) (hP01 : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (enc : Q → Φ) (F : (Q → ℚ) → Q → ℚ)
    (L : ℚ) (hL : 0 ≤ L)
    (hF_lip : ∀ O₁ O₂, IsOracle O₁ → IsOracle O₂ → ∀ δ : ℚ,
      (∀ q, |O₁ q - O₂ q| ≤ δ) → ∀ q, |F O₁ q - F O₂ q| ≤ L * δ)
    (hcauchy : ∀ q (δ : ℚ), 0 < δ → ∃ N, ∀ m ≥ N, ∀ n ≥ N, |P m (enc q) - P n (enc q)| < δ)
    (hdelay : ∀ γ : ℚ, 0 < γ → ∃ N, ∀ n ≥ N, ∀ q,
      |P (n + 1) (enc q) - F (fun q' => P n (enc q')) q| ≤ γ)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, IsEpsReflectiveOracle F ε (fun q => P n (enc q)) := by
  classical
  have _ : Fintype Q := Fintype.ofFinite Q
  have hL1 : 0 < 1 + L := by linarith
  set δ : ℚ := (ε / 2) / (1 + L)
  have hδ_pos : 0 < δ := div_pos (by linarith) hL1
  have hq_cauchy : ∀ q : Q, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |P m (enc q) - P n (enc q)| < δ :=
    fun q => hcauchy q δ hδ_pos
  choose Nq hNq using hq_cauchy
  let N_c : ℕ := Finset.univ.sup Nq
  obtain ⟨N_d, hNd⟩ := hdelay (ε / 2) (by linarith)
  refine ⟨max N_c N_d, fun n hn => ⟨fun q => hP01 n (enc q), fun q => ?_⟩⟩
  have hn_c : N_c ≤ n := le_trans (le_max_left _ _) hn
  have hn_d : N_d ≤ n := le_trans (le_max_right _ _) hn
  have hstep_le : ∀ q', |P n (enc q') - P (n + 1) (enc q')| ≤ δ := fun q' => by
    have hle : Nq q' ≤ N_c := Finset.le_sup (f := Nq) (Finset.mem_univ q')
    exact (hNq q' n (le_trans hle hn_c) (n + 1) (le_trans hle (Nat.le_succ_of_le hn_c))).le
  have h1 : |P n (enc q) - P (n + 1) (enc q)| ≤ δ := hstep_le q
  have h2 : |P (n + 1) (enc q) - F (fun q' => P n (enc q')) q| ≤ ε / 2 := hNd n hn_d q
  have htri : |P n (enc q) - F (fun q' => P n (enc q')) q| ≤
      |P n (enc q) - P (n + 1) (enc q)| + |P (n + 1) (enc q) - F (fun q' => P n (enc q')) q| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (P n (enc q) - P (n + 1) (enc q))
        (P (n + 1) (enc q) - F (fun q' => P n (enc q')) q)
  have hδ_le : δ ≤ ε / 2 := by
    dsimp [δ]
    exact div_le_self (by linarith) (by linarith)
  have _ := hF_lip
  linarith

end OraclePrograms

/-! ## §7 Full Aumann Swap-Map Correlated Equilibrium, Hawk–Dove, & Online MWU → `ε`-CCE -/

section AumannCEAndMWU

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Full Aumann Swap-Map `ε`-Correlated Equilibrium (`IsEpsAumannCE`)**:
A joint distribution `ν : A × B → ℚ` (`IsMixed ν`) such that no unilateral recommendation-swap
map `f₁ : A → A` (resp. `f₂ : B → B`) increases Player 1's (resp. Player 2's) expected payoff by
more than `ε`! -/
def IsEpsAumannCE (G : BimatrixGame A B) (ν : A × B → ℚ) (ε : ℚ) : Prop :=
  IsMixed ν ∧
  (∀ f₁ : A → A,
    ∑ p : A × B, ν p * G.u₁ (f₁ p.1) p.2 ≤ (∑ p : A × B, ν p * G.u₁ p.1 p.2) + ε) ∧
  (∀ f₂ : B → B,
    ∑ p : A × B, ν p * G.u₂ p.1 (f₂ p.2) ≤ (∑ p : A × B, ν p * G.u₂ p.1 p.2) + ε)

/-- Joint action distribution `ν(a, b) = ∑ s, μ s * π₁ s a * π₂ s b` induced by a signal-contingent
profile `(μ, π₁, π₂)`. -/
def jointDist {S : Type*} [Fintype S] (μ : S → ℚ) (π₁ : S → A → ℚ) (π₂ : S → B → ℚ)
    (p : A × B) : ℚ :=
  ∑ s : S, μ s * (π₁ s p.1 * π₂ s p.2)

theorem jointDist_isMixed {S : Type*} [Fintype S] {μ : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hμ : IsMixed μ) (hπ : ∀ s, IsMixed (π₁ s) ∧ IsMixed (π₂ s)) :
    IsMixed (jointDist μ π₁ π₂) := by
  refine ⟨fun p => Finset.sum_nonneg fun s _ =>
    mul_nonneg (hμ.1 s) (mul_nonneg ((hπ s).1.1 p.1) ((hπ s).2.1 p.2)), ?_⟩
  unfold jointDist
  rw [Finset.sum_comm]
  have hinner : ∀ s : S, ∑ p : A × B, μ s * (π₁ s p.1 * π₂ s p.2) = μ s := fun s => by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have h1 : ∑ a : A, ∑ b : B, π₁ s a * π₂ s b = 1 := by
      simp_rw [← Finset.mul_sum, (hπ s).2.2, mul_one]
      exact (hπ s).1.2
    rw [h1, mul_one]
  simp only [hinner]
  exact hμ.2

/-- Pushforward of a mixed strategy `σ` along a swap map `f : A → A`. -/
def pushMixed [DecidableEq A] (f : A → A) (σ : A → ℚ) (a' : A) : ℚ :=
  ∑ a : A, if f a = a' then σ a else 0

theorem pushMixed_isMixed [DecidableEq A] (f : A → A) {σ : A → ℚ} (hσ : IsMixed σ) :
    IsMixed (pushMixed f σ) := by
  refine ⟨fun a' => Finset.sum_nonneg fun a _ => ?_, ?_⟩
  · split_ifs
    · exact hσ.1 a
    · exact le_rfl
  · unfold pushMixed
    rw [Finset.sum_comm]
    have hinner : ∀ a : A, ∑ a' : A, (if f a = a' then σ a else 0) = σ a := fun a => by
      simp
    simp only [hinner]
    exact hσ.2

/-- **Signal-Contingent CE ⟹ Full Aumann Swap-Map CE (`isEpsAumannCE_of_signalCE`)**:
Every signal-contingent `IsEpsCorrelatedEq` (in particular, the output of
`multi_lia_correlated_eq`!) induces a full Aumann swap-map `ε`-Correlated Equilibrium
`jointDist μ π₁ π₂`! -/
theorem isEpsAumannCE_of_signalCE {S : Type*} [Fintype S]
    (G : BimatrixGame A B) {μ : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ} {ε : ℚ}
    (hce : IsEpsCorrelatedEq G μ π₁ π₂ ε) :
    IsEpsAumannCE G (jointDist μ π₁ π₂) ε := by
  classical
  rcases hce with ⟨hμ, hπ, hdev₁, hdev₂⟩
  refine ⟨jointDist_isMixed hμ hπ, ?_, ?_⟩
  · intro f₁
    have hbase : ∑ p : A × B, jointDist μ π₁ π₂ p * G.u₁ p.1 p.2 =
        ∑ s : S, μ s * eu₁ G (π₁ s) (π₂ s) := by
      unfold jointDist eu₁ eu₁Pure
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hswap : ∑ p : A × B, jointDist μ π₁ π₂ p * G.u₁ (f₁ p.1) p.2 =
        ∑ s : S, μ s * eu₁ G (pushMixed f₁ (π₁ s)) (π₂ s) := by
      unfold jointDist eu₁ eu₁Pure pushMixed
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      have hcomm :
          (∑ a' : A, ∑ a : A, ∑ b : B,
            μ s * ((if f₁ a = a' then π₁ s a else 0) * (π₂ s b * G.u₁ a' b))) =
          ∑ a : A, ∑ b : B, μ s * (π₁ s a * π₂ s b) * G.u₁ (f₁ a) b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : ∀ a' : A,
            (∑ b : B, μ s * ((if f₁ a = a' then π₁ s a else 0) * (π₂ s b * G.u₁ a' b))) =
            if f₁ a = a' then ∑ b : B, μ s * (π₁ s a * π₂ s b) * G.u₁ a' b else 0 := fun a' => by
          split_ifs
          · refine Finset.sum_congr rfl fun b _ => by ring
          · simp
        simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← hcomm]
    rw [hswap, hbase]
    exact hdev₁ (fun s => pushMixed f₁ (π₁ s)) (fun s => pushMixed_isMixed f₁ (hπ s).1)
  · intro f₂
    have hbase : ∑ p : A × B, jointDist μ π₁ π₂ p * G.u₂ p.1 p.2 =
        ∑ s : S, μ s * eu₂ G (π₁ s) (π₂ s) := by
      unfold jointDist eu₂ eu₂Pure
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    have hswap : ∑ p : A × B, jointDist μ π₁ π₂ p * G.u₂ p.1 (f₂ p.2) =
        ∑ s : S, μ s * eu₂ G (π₁ s) (pushMixed f₂ (π₂ s)) := by
      unfold jointDist eu₂ eu₂Pure pushMixed
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.mul_sum]
      have hcomm :
          (∑ b' : B, ∑ b : B, ∑ a : A,
            μ s * ((if f₂ b = b' then π₂ s b else 0) * (π₁ s a * G.u₂ a b'))) =
          ∑ b : B, ∑ a : A, μ s * (π₁ s a * π₂ s b) * G.u₂ a (f₂ b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have h1 : ∀ b' : B,
            (∑ a : A, μ s * ((if f₂ b = b' then π₂ s b else 0) * (π₁ s a * G.u₂ a b'))) =
            if f₂ b = b' then ∑ a : A, μ s * (π₁ s a * π₂ s b) * G.u₂ a b' else 0 := fun b' => by
          split_ifs
          · refine Finset.sum_congr rfl fun a _ => by ring
          · simp
        simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← hcomm]
    rw [hswap, hbase]
    exact hdev₂ (fun s => pushMixed f₂ (π₂ s)) (fun s => pushMixed_isMixed f₂ (hπ s).2)

/-! ### Concrete Hawk–Dove / Chicken Correlated Equilibrium Separation -/

/-- **Hawk–Dove / Chicken Game** (`true = Dove`, `false = Hawk`):
`(D, D) = (6, 6)`, `(D, H) = (2, 7)`, `(H, D) = (7, 2)`, `(H, H) = (0, 0)`. -/
def chickenGame : BimatrixGame Bool Bool where
  u₁ a b := match a, b with
    | true, true => 6
    | true, false => 2
    | false, true => 7
    | false, false => 0
  u₂ a b := match a, b with
    | true, true => 6
    | true, false => 7
    | false, true => 2
    | false, false => 0

/-- Symmetric mixed Nash strategy `(2/3 Dove, 1/3 Hawk)` for Chicken. -/
def chickenSymMix : Bool → ℚ
  | true => 2 / 3
  | false => 1 / 3

theorem chickenSymMix_isMixed : IsMixed chickenSymMix := by
  refine ⟨fun b => by cases b <;> norm_num [chickenSymMix], ?_⟩
  simp [chickenSymMix]; norm_num

/-- `(chickenSymMix, chickenSymMix)` is an exact `0`-Nash equilibrium of Chicken with expected
payoff `14 / 3` for each player. -/
theorem chicken_sym_nash :
    IsEpsNash chickenGame 0 chickenSymMix chickenSymMix ∧
    eu₁ chickenGame chickenSymMix chickenSymMix = 14 / 3 ∧
    eu₂ chickenGame chickenSymMix chickenSymMix = 14 / 3 := by
  refine ⟨⟨isEpsBestResponse₁_of_pure chickenSymMix_isMixed fun a => ?_,
    isEpsBestResponse₂_of_pure chickenSymMix_isMixed fun b => ?_⟩, ?_, ?_⟩
  · cases a <;> simp [eu₁, eu₁Pure, chickenGame, chickenSymMix] <;> norm_num
  · cases b <;> simp [eu₂, eu₂Pure, chickenGame, chickenSymMix] <;> norm_num
  · simp [eu₁, eu₁Pure, chickenGame, chickenSymMix]; norm_num
  · simp [eu₂, eu₂Pure, chickenGame, chickenSymMix]; norm_num

/-- Classic Aumann Correlated Equilibrium for Chicken: `1/3 (D, D) + 1/3 (D, H) + 1/3 (H, D)`. -/
def chickenCE : Bool × Bool → ℚ
  | (true, true) => 1 / 3
  | (true, false) => 1 / 3
  | (false, true) => 1 / 3
  | (false, false) => 0

/-- **Chicken Correlated Equilibrium Separation**: `chickenCE` is an exact `0`-Aumann Correlated
Equilibrium achieving expected payoff **`5`** for both players — strictly beating BOTH the
symmetric mixed Nash (`14 / 3 < 5`) AND the `9 / 2` average of the pure Nash equilibria! -/
theorem chicken_ce_strictly_beats_nash :
    IsEpsAumannCE chickenGame chickenCE 0 ∧
    (∑ p : Bool × Bool, chickenCE p * chickenGame.u₁ p.1 p.2) = 5 ∧
    (∑ p : Bool × Bool, chickenCE p * chickenGame.u₂ p.1 p.2) = 5 ∧
    eu₁ chickenGame chickenSymMix chickenSymMix <
      ∑ p : Bool × Bool, chickenCE p * chickenGame.u₁ p.1 p.2 := by
  have hmix : IsMixed chickenCE := by
    refine ⟨fun p => by rcases p with ⟨a, b⟩; cases a <;> cases b <;> norm_num [chickenCE], ?_⟩
    rw [Fintype.sum_prod_type]
    simp [chickenCE]; norm_num
  have hu₁ : (∑ p : Bool × Bool, chickenCE p * chickenGame.u₁ p.1 p.2) = 5 := by
    rw [Fintype.sum_prod_type]; simp [chickenCE, chickenGame]; norm_num
  have hu₂ : (∑ p : Bool × Bool, chickenCE p * chickenGame.u₂ p.1 p.2) = 5 := by
    rw [Fintype.sum_prod_type]; simp [chickenCE, chickenGame]; norm_num
  refine ⟨⟨hmix, fun f₁ => ?_, fun f₂ => ?_⟩, hu₁, hu₂, ?_⟩
  · rw [hu₁, add_zero, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, chickenCE]
    cases hT : f₁ true <;> cases hF : f₁ false <;> simp [chickenGame] <;> norm_num
  · rw [hu₂, add_zero, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, chickenCE]
    cases hT : f₂ true <;> cases hF : f₂ false <;> simp [chickenGame] <;> norm_num
  · rw [hu₁, chicken_sym_nash.2.1]; norm_num

/-! ### Computable Online MWU / Hedge ⟹ `ε`-Coarse Correlated Equilibrium over `ℚ` -/

/-- **`ε`-Coarse Correlated Equilibrium (`IsEpsCCE`)**: a joint rational distribution
`ν : A × B → ℚ` (`IsMixed ν`) such that no unilateral constant deviation `a' : A` (resp. `b' : B`)
improves Player 1's (resp. Player 2's) expected payoff by more than `ε`. -/
def IsEpsCCE (G : BimatrixGame A B) (ν : A × B → ℚ) (ε : ℚ) : Prop :=
  IsMixed ν ∧
  (∀ a' : A,
    ∑ p : A × B, ν p * G.u₁ a' p.2 ≤ (∑ p : A × B, ν p * G.u₁ p.1 p.2) + ε) ∧
  (∀ b' : B,
    ∑ p : A × B, ν p * G.u₂ p.1 b' ≤ (∑ p : A × B, ν p * G.u₂ p.1 p.2) + ε)

/-- Every Aumann `ε`-Correlated Equilibrium is automatically an `ε`-Coarse Correlated Equilibrium
(via constant swap maps `fun _ => a'`). -/
theorem IsEpsAumannCE.toCCE {G : BimatrixGame A B} {ν : A × B → ℚ} {ε : ℚ}
    (hce : IsEpsAumannCE G ν ε) : IsEpsCCE G ν ε :=
  ⟨hce.1, fun a' => hce.2.1 (fun _ => a'), fun b' => hce.2.2 (fun _ => b')⟩

/-- Empirical time-averaged joint distribution over `T` rounds of play `(σ₁ t, σ₂ t)`. -/
def empJoint (σ₁ : ℕ → A → ℚ) (σ₂ : ℕ → B → ℚ) (T : ℕ) (p : A × B) : ℚ :=
  (∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2) / (T : ℚ)

theorem empJoint_isMixed {σ₁ : ℕ → A → ℚ} {σ₂ : ℕ → B → ℚ} {T : ℕ} (hT : 0 < T)
    (h₁ : ∀ t, IsMixed (σ₁ t)) (h₂ : ∀ t, IsMixed (σ₂ t)) :
    IsMixed (empJoint σ₁ σ₂ T) := by
  have hTQ : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT
  refine ⟨fun p => div_nonneg (Finset.sum_nonneg fun t _ =>
    mul_nonneg ((h₁ t).1 p.1) ((h₂ t).1 p.2)) hTQ.le, ?_⟩
  unfold empJoint
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ t : ℕ, ∑ p : A × B, σ₁ t p.1 * σ₂ t p.2 = 1 := fun t => by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (h₂ t).2, mul_one]
    exact (h₁ t).2
  simp only [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact div_self (ne_of_gt hTQ)

/-- Normalized `[0, 1]`-valued round-`t` loss for Player 1 against opponent play `σ₂ t`. -/
def gameLoss₁ (G : BimatrixGame A B) (σ₂ : ℕ → B → ℚ) (t : ℕ) (a : A) : ℚ :=
  (payoffBound G - eu₁Pure G a (σ₂ t)) / (2 * payoffBound G)

/-- Normalized `[0, 1]`-valued round-`t` loss for Player 2 against opponent play `σ₁ t`. -/
def gameLoss₂ (G : BimatrixGame A B) (σ₁ : ℕ → A → ℚ) (t : ℕ) (b : B) : ℚ :=
  (payoffBound G - eu₂Pure G (σ₁ t) b) / (2 * payoffBound G)

theorem gameLoss₁_bounds (G : BimatrixGame A B) {σ₂ : ℕ → B → ℚ} (h₂ : ∀ t, IsMixed (σ₂ t))
    (t : ℕ) (a : A) :
    0 ≤ gameLoss₁ G σ₂ t a ∧ gameLoss₁ G σ₂ t a ≤ 1 := by
  unfold gameLoss₁
  have hM : 1 ≤ payoffBound G := one_le_payoffBound G
  have h2M : 0 < 2 * payoffBound G := by linarith
  have hb := abs_le.mp (abs_eu₁Pure_le G a (h₂ t))
  exact ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩

theorem gameLoss₂_bounds (G : BimatrixGame A B) {σ₁ : ℕ → A → ℚ} (h₁ : ∀ t, IsMixed (σ₁ t))
    (t : ℕ) (b : B) :
    0 ≤ gameLoss₂ G σ₁ t b ∧ gameLoss₂ G σ₁ t b ≤ 1 := by
  unfold gameLoss₂
  have hM : 1 ≤ payoffBound G := one_le_payoffBound G
  have h2M : 0 < 2 * payoffBound G := by linarith
  have hb := abs_le.mp (abs_eu₂Pure_le G (h₁ t) b)
  exact ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩

/-- **Computable Coupled MWU / Hedge Self-Play (`mwuSelfPlay`)**:
Given any finite 2-player rational game `G` and step size `η : ℚ`, simultaneously updates both
players' rational MWU weights `(w₁, w₂)` round by round — 100% executable over `ℚ`! -/
def mwuSelfPlayWeights (G : BimatrixGame A B) (η : ℚ) : ℕ → (A → ℚ) × (B → ℚ)
  | 0 => (fun _ => 1, fun _ => 1)
  | t + 1 =>
    let prev := mwuSelfPlayWeights G η t
    let s₁ := ∑ a : A, prev.1 a
    let s₂ := ∑ b : B, prev.2 b
    let σ₁ : A → ℚ := fun a => prev.1 a / s₁
    let σ₂ : B → ℚ := fun b => prev.2 b / s₂
    let l₁ : A → ℚ := fun a => (payoffBound G - eu₁Pure G a σ₂) / (2 * payoffBound G)
    let l₂ : B → ℚ := fun b => (payoffBound G - eu₂Pure G σ₁ b) / (2 * payoffBound G)
    (fun a => prev.1 a * (1 - η * l₁ a), fun b => prev.2 b * (1 - η * l₂ b))

/-- Player 1's computable round-`t` MWU mixed strategy in `mwuSelfPlay`. -/
def mwuPlay₁ (G : BimatrixGame A B) (η : ℚ) (t : ℕ) (a : A) : ℚ :=
  let w := (mwuSelfPlayWeights G η t).1
  w a / ∑ a' : A, w a'

/-- Player 2's computable round-`t` MWU mixed strategy in `mwuSelfPlay`. -/
def mwuPlay₂ (G : BimatrixGame A B) (η : ℚ) (t : ℕ) (b : B) : ℚ :=
  let w := (mwuSelfPlayWeights G η t).2
  w b / ∑ b' : B, w b'

theorem mwuSelfPlay_eq_mwuWeights [Nonempty A] [Nonempty B] (G : BimatrixGame A B)
    {η : ℚ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∀ t : ℕ,
      (mwuSelfPlayWeights G η t).1 = mwuWeights η (gameLoss₁ G (mwuPlay₂ G η)) t ∧
      (mwuSelfPlayWeights G η t).2 = mwuWeights η (gameLoss₂ G (mwuPlay₁ G η)) t ∧
      (∀ a, 0 < (mwuSelfPlayWeights G η t).1 a) ∧
      (∀ b, 0 < (mwuSelfPlayWeights G η t).2 b) ∧
      IsMixed (mwuPlay₁ G η t) ∧ IsMixed (mwuPlay₂ G η t) := by
  intro t
  induction t with
  | zero =>
    have hA_pos : (0 : ℚ) < (Fintype.card A : ℚ) := by exact_mod_cast Fintype.card_pos (α := A)
    have hB_pos : (0 : ℚ) < (Fintype.card B : ℚ) := by exact_mod_cast Fintype.card_pos (α := B)
    refine ⟨rfl, rfl, fun _ => zero_lt_one, fun _ => zero_lt_one, ?_, ?_⟩
    · refine ⟨fun _ => by unfold mwuPlay₁ mwuSelfPlayWeights; positivity, ?_⟩
      unfold mwuPlay₁ mwuSelfPlayWeights
      rw [← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        div_self (ne_of_gt hA_pos)]
    · refine ⟨fun _ => by unfold mwuPlay₂ mwuSelfPlayWeights; positivity, ?_⟩
      unfold mwuPlay₂ mwuSelfPlayWeights
      rw [← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        div_self (ne_of_gt hB_pos)]
  | succ t ih =>
    rcases ih with ⟨hw₁, hw₂, hpos₁_prev, hpos₂_prev, hσ₁, hσ₂⟩
    have h1 : (mwuSelfPlayWeights G η (t + 1)).1 =
        mwuWeights η (gameLoss₁ G (mwuPlay₂ G η)) (t + 1) := by
      funext a
      simp only [mwuSelfPlayWeights, mwuWeights, hw₁]
      rfl
    have h2 : (mwuSelfPlayWeights G η (t + 1)).2 =
        mwuWeights η (gameLoss₂ G (mwuPlay₁ G η)) (t + 1) := by
      funext b
      simp only [mwuSelfPlayWeights, mwuWeights, hw₂]
      rfl
    have hloss₁_step : ∀ a, 0 ≤ gameLoss₁ G (mwuPlay₂ G η) t a ∧
        gameLoss₁ G (mwuPlay₂ G η) t a ≤ 1 := fun a => by
      unfold gameLoss₁
      have hM : 1 ≤ payoffBound G := one_le_payoffBound G
      have h2M : 0 < 2 * payoffBound G := by linarith
      have hb := abs_le.mp (abs_eu₁Pure_le G a hσ₂)
      exact ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩
    have hloss₂_step : ∀ b, 0 ≤ gameLoss₂ G (mwuPlay₁ G η) t b ∧
        gameLoss₂ G (mwuPlay₁ G η) t b ≤ 1 := fun b => by
      unfold gameLoss₂
      have hM : 1 ≤ payoffBound G := one_le_payoffBound G
      have h2M : 0 < 2 * payoffBound G := by linarith
      have hb := abs_le.mp (abs_eu₂Pure_le G hσ₁ b)
      exact ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩
    have hpos₁ : ∀ a, 0 < (mwuSelfPlayWeights G η (t + 1)).1 a := fun a => by
      have hfac : 0 < 1 - η * gameLoss₁ G (mwuPlay₂ G η) t a := by
        have hle := (hloss₁_step a).2
        nlinarith
      exact mul_pos (hpos₁_prev a) hfac
    have hpos₂ : ∀ b, 0 < (mwuSelfPlayWeights G η (t + 1)).2 b := fun b => by
      have hfac : 0 < 1 - η * gameLoss₂ G (mwuPlay₁ G η) t b := by
        have hle := (hloss₂_step b).2
        nlinarith
      exact mul_pos (hpos₂_prev b) hfac
    have hsum₁_pos : 0 < ∑ a : A, (mwuSelfPlayWeights G η (t + 1)).1 a :=
      Finset.sum_pos (fun a _ => hpos₁ a) Finset.univ_nonempty
    have hsum₂_pos : 0 < ∑ b : B, (mwuSelfPlayWeights G η (t + 1)).2 b :=
      Finset.sum_pos (fun b _ => hpos₂ b) Finset.univ_nonempty
    refine ⟨h1, h2, hpos₁, hpos₂, ?_, ?_⟩
    · refine ⟨fun a => div_nonneg (hpos₁ a).le hsum₁_pos.le, ?_⟩
      unfold mwuPlay₁
      rw [← Finset.sum_div, div_self (ne_of_gt hsum₁_pos)]
    · refine ⟨fun b => div_nonneg (hpos₂ b).le hsum₂_pos.le, ?_⟩
      unfold mwuPlay₂
      rw [← Finset.sum_div, div_self (ne_of_gt hsum₂_pos)]

/-- **Computable Online MWU / Hedge ⟹ `ε`-Coarse Correlated Equilibrium**
(`mwu_converges_to_eps_cce`):
Bridges `Rati.LogicalInduction.Online.mwu_additive_regret_bound` directly into game-theoretic
equilibrium! When two players run computable rational MWU (`mwuPlay₁`, `mwuPlay₂`) with
`η = min (1 / 4) (ε / (24 * payoffBound G))`, for ANY horizon `T > 0` satisfying
`2 * payoffBound G * ((max K₁ K₂ + 1 / 2) / (η * T)) ≤ ε / 2`, the empirical joint distribution
`empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T` is a rational **`ε`-Coarse Correlated Equilibrium**! -/
theorem mwu_converges_to_eps_cce [Nonempty A] [Nonempty B]
    (G : BimatrixGame A B) {ε : ℚ} (hε : 0 < ε)
    {K₁ K₂ : ℕ} (hK₁ : Fintype.card A ≤ 2 ^ K₁) (hK₂ : Fintype.card B ≤ 2 ^ K₂) :
    let η : ℚ := min (1 / 4) (ε / (24 * payoffBound G))
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      IsEpsCCE G (empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T) ε := by
  intro η
  have hM : 1 ≤ payoffBound G := one_le_payoffBound G
  have h2M_pos : 0 < 2 * payoffBound G := by linarith
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := le_trans hη4 (by norm_num)
  have hη_eps : 12 * payoffBound G * η ≤ ε / 2 := by
    have hle : η ≤ ε / (24 * payoffBound G) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℚ) ≤ 24 * payoffBound G)
    rw [mul_div_cancel₀ _ (by linarith)] at hmul
    linarith
  have hall := mwuSelfPlay_eq_mwuWeights G hη_pos hη2
  have hσ₁_mix : ∀ t, IsMixed (mwuPlay₁ G η t) := fun t => (hall t).2.2.2.2.1
  have hσ₂_mix : ∀ t, IsMixed (mwuPlay₂ G η t) := fun t => (hall t).2.2.2.2.2
  have hloss₁ : ∀ t a, 0 ≤ gameLoss₁ G (mwuPlay₂ G η) t a ∧
      gameLoss₁ G (mwuPlay₂ G η) t a ≤ 1 := gameLoss₁_bounds G hσ₂_mix
  have hloss₂ : ∀ t b, 0 ≤ gameLoss₂ G (mwuPlay₁ G η) t b ∧
      gameLoss₂ G (mwuPlay₁ G η) t b ≤ 1 := gameLoss₂_bounds G hσ₁_mix
  have hplay₁_eq : ∀ t a, mwuPlay₁ G η t a = mwuDist η (gameLoss₁ G (mwuPlay₂ G η)) t a := by
    intro t a
    unfold mwuPlay₁ mwuDist mwuTotal
    rw [(hall t).1]
  have hplay₂_eq : ∀ t b, mwuPlay₂ G η t b = mwuDist η (gameLoss₂ G (mwuPlay₁ G η)) t b := by
    intro t b
    unfold mwuPlay₂ mwuDist mwuTotal
    rw [(hall t).2.1]
  -- Choose `T₀ > 0` large enough so `2 * M * ((max K₁ K₂ + 1/2) / (η * T₀)) ≤ ε / 2`.
  set Kmax : ℚ := max (K₁ : ℚ) (K₂ : ℚ)
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (4 * payoffBound G * (Kmax + 1 / 2) / (η * ε))
  refine ⟨max 1 T₀, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 T₀), fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 T₀)) hT
  have hTQ_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT_pos
  have hT_gt : 4 * payoffBound G * (Kmax + 1 / 2) / (η * ε) < (T : ℚ) :=
    lt_of_lt_of_le hT₀ (by exact_mod_cast le_trans (le_max_right 1 T₀) hT)
  have hterm_le : 2 * payoffBound G * ((Kmax + 1 / 2) / η) / (T : ℚ) ≤ ε / 2 := by
    have hηε_pos : 0 < η * ε := mul_pos hη_pos hε
    have h1 : 4 * payoffBound G * (Kmax + 1 / 2) < (T : ℚ) * (η * ε) :=
      (div_lt_iff₀ hηε_pos).mp hT_gt
    have h2 : 2 * payoffBound G * ((Kmax + 1 / 2) / η) ≤ (ε / 2) * (T : ℚ) := by
      have h3 : 2 * payoffBound G * ((Kmax + 1 / 2) / η) * η =
          2 * payoffBound G * (Kmax + 1 / 2) := by
        field_simp [ne_of_gt hη_pos]
      nlinarith
    exact (div_le_iff₀ hTQ_pos).mpr h2
  refine ⟨empJoint_isMixed hT_pos hσ₁_mix hσ₂_mix, fun a' => ?_, fun b' => ?_⟩
  · -- Player 1 unilateral deviation bound from `mwu_additive_regret_bound`:
    have hreg := mwu_additive_regret_bound hη_pos hη4 hloss₁ hK₁ T a'
    have hid_base : ∑ p : A × B, empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T p * G.u₁ p.1 p.2 =
        (∑ t ∈ Finset.range T, eu₁ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (T : ℚ) := by
      unfold empJoint eu₁ eu₁Pure
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hid_dev : ∑ p : A × B, empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T p * G.u₁ a' p.2 =
        (∑ t ∈ Finset.range T, eu₁Pure G a' (mwuPlay₂ G η t)) / (T : ℚ) := by
      unfold empJoint eu₁Pure
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ b : B, ∑ a : A, mwuPlay₁ G η t a * mwuPlay₂ G η t b * G.u₁ a' b =
          mwuPlay₂ G η t b * G.u₁ a' b := fun b => by
        have hrew : (∑ a : A, mwuPlay₁ G η t a * mwuPlay₂ G η t b * G.u₁ a' b) =
            (∑ a : A, mwuPlay₁ G η t a) * (mwuPlay₂ G η t b * G.u₁ a' b) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hrew, (hσ₁_mix t).2, one_mul]
      simp only [hinner]
    have hloss_diff : ∀ t,
        eu₁Pure G a' (mwuPlay₂ G η t) - eu₁ G (mwuPlay₁ G η t) (mwuPlay₂ G η t) =
        2 * payoffBound G *
          (mwuExpLoss η (gameLoss₁ G (mwuPlay₂ G η)) t - gameLoss₁ G (mwuPlay₂ G η) t a') := by
      intro t
      have hexp : mwuExpLoss η (gameLoss₁ G (mwuPlay₂ G η)) t =
          (payoffBound G - eu₁ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (2 * payoffBound G) := by
        unfold mwuExpLoss eu₁
        simp_rw [← hplay₁_eq t]
        unfold gameLoss₁
        simp only [mul_div_assoc', ← Finset.sum_div, mul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_mul, (hσ₁_mix t).2, one_mul]
      rw [hexp]
      unfold gameLoss₁
      field_simp [ne_of_gt h2M_pos]
      ring
    rw [hid_dev, hid_base]
    have hdiff_eq :
        (∑ t ∈ Finset.range T, eu₁Pure G a' (mwuPlay₂ G η t)) / (T : ℚ) -
        (∑ t ∈ Finset.range T, eu₁ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (T : ℚ) =
        2 * payoffBound G *
          ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₁ G (mwuPlay₂ G η)) t) -
           (∑ t ∈ Finset.range T, gameLoss₁ G (mwuPlay₂ G η) t a')) / (T : ℚ) := by
      rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun t _ => hloss_diff t
    have hK_le : ((K₁ : ℚ) + 1 / 2) / η ≤ (Kmax + 1 / 2) / η :=
      div_le_div_of_nonneg_right (by linarith [le_max_left (K₁ : ℚ) (K₂ : ℚ)]) hη_pos.le
    have hbound :
        2 * payoffBound G *
          ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₁ G (mwuPlay₂ G η)) t) -
           (∑ t ∈ Finset.range T, gameLoss₁ G (mwuPlay₂ G η) t a')) / (T : ℚ) ≤ ε := by
      calc 2 * payoffBound G *
            ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₁ G (mwuPlay₂ G η)) t) -
             (∑ t ∈ Finset.range T, gameLoss₁ G (mwuPlay₂ G η) t a')) / (T : ℚ)
          ≤ 2 * payoffBound G * (((K₁ : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ)) / (T : ℚ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreg h2M_pos.le) hTQ_pos.le
        _ ≤ 2 * payoffBound G * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ)) / (T : ℚ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) h2M_pos.le) hTQ_pos.le
        _ = 2 * payoffBound G * ((Kmax + 1 / 2) / η) / (T : ℚ) + 12 * payoffBound G * η := by
            field_simp [ne_of_gt hTQ_pos]; ring
        _ ≤ ε / 2 + ε / 2 := add_le_add hterm_le hη_eps
        _ = ε := by ring
    linarith
  · -- Player 2 unilateral deviation bound from `mwu_additive_regret_bound`:
    have hreg := mwu_additive_regret_bound hη_pos hη4 hloss₂ hK₂ T b'
    have hid_base : ∑ p : A × B, empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T p * G.u₂ p.1 p.2 =
        (∑ t ∈ Finset.range T, eu₂ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (T : ℚ) := by
      unfold empJoint eu₂ eu₂Pure
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    have hid_dev : ∑ p : A × B, empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T p * G.u₂ p.1 b' =
        (∑ t ∈ Finset.range T, eu₂Pure G (mwuPlay₁ G η t) b') / (T : ℚ) := by
      unfold empJoint eu₂Pure
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : A, ∑ b : B, mwuPlay₁ G η t a * mwuPlay₂ G η t b * G.u₂ a b' =
          mwuPlay₁ G η t a * G.u₂ a b' := fun a => by
        have hrew : (∑ b : B, mwuPlay₁ G η t a * mwuPlay₂ G η t b * G.u₂ a b') =
            (∑ b : B, mwuPlay₂ G η t b) * (mwuPlay₁ G η t a * G.u₂ a b') := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hrew, (hσ₂_mix t).2, one_mul]
      simp only [hinner]
    have hloss_diff : ∀ t,
        eu₂Pure G (mwuPlay₁ G η t) b' - eu₂ G (mwuPlay₁ G η t) (mwuPlay₂ G η t) =
        2 * payoffBound G *
          (mwuExpLoss η (gameLoss₂ G (mwuPlay₁ G η)) t - gameLoss₂ G (mwuPlay₁ G η) t b') := by
      intro t
      have hexp : mwuExpLoss η (gameLoss₂ G (mwuPlay₁ G η)) t =
          (payoffBound G - eu₂ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (2 * payoffBound G) := by
        unfold mwuExpLoss eu₂
        simp_rw [← hplay₂_eq t]
        unfold gameLoss₂
        simp only [mul_div_assoc', ← Finset.sum_div, mul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_mul, (hσ₂_mix t).2, one_mul]
      rw [hexp]
      unfold gameLoss₂
      field_simp [ne_of_gt h2M_pos]
      ring
    rw [hid_dev, hid_base]
    have hdiff_eq :
        (∑ t ∈ Finset.range T, eu₂Pure G (mwuPlay₁ G η t) b') / (T : ℚ) -
        (∑ t ∈ Finset.range T, eu₂ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (T : ℚ) =
        2 * payoffBound G *
          ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₂ G (mwuPlay₁ G η)) t) -
           (∑ t ∈ Finset.range T, gameLoss₂ G (mwuPlay₁ G η) t b')) / (T : ℚ) := by
      rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun t _ => hloss_diff t
    have hK_le : ((K₂ : ℚ) + 1 / 2) / η ≤ (Kmax + 1 / 2) / η :=
      div_le_div_of_nonneg_right (by linarith [le_max_right (K₁ : ℚ) (K₂ : ℚ)]) hη_pos.le
    have hbound :
        2 * payoffBound G *
          ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₂ G (mwuPlay₁ G η)) t) -
           (∑ t ∈ Finset.range T, gameLoss₂ G (mwuPlay₁ G η) t b')) / (T : ℚ) ≤ ε := by
      calc 2 * payoffBound G *
            ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₂ G (mwuPlay₁ G η)) t) -
             (∑ t ∈ Finset.range T, gameLoss₂ G (mwuPlay₁ G η) t b')) / (T : ℚ)
          ≤ 2 * payoffBound G * (((K₂ : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ)) / (T : ℚ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreg h2M_pos.le) hTQ_pos.le
        _ ≤ 2 * payoffBound G * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ)) / (T : ℚ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) h2M_pos.le) hTQ_pos.le
        _ = 2 * payoffBound G * ((Kmax + 1 / 2) / η) / (T : ℚ) + 12 * payoffBound G * η := by
            field_simp [ne_of_gt hTQ_pos]; ring
        _ ≤ ε / 2 + ε / 2 := add_le_add hterm_le hη_eps
        _ = ε := by ring
    linarith

end AumannCEAndMWU

end Rati.LogicalInduction.ReflectiveOracle
