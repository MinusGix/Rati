/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Foundations
import Rati.LogicalInduction.EquilibriumDynamics

/-!
# Constructive `ℝ`-Free Approximate Kakutani Fixed-Point Theorem & Applications over `ℚ`

This module implements **#3** of the post-§2.6 roadmap: a **100% `ℝ`-free constructive approximate
Kakutani Fixed-Point Theorem over `ℚ`** via tent-kernel partitions of unity on finite simplex and
hypercube grids, together with its three flagship economic / game-theoretic applications:

## Main Results

1. **§1 Tent-Kernel Partition of Unity & Approximate Kakutani on `Δ^d`**:
   * `linfDist x y` (`L∞` rational metric on `Fin m → ℚ`) and
     `tentWeight r v x := max 0 (r - linfDist x v)`.
   * Exact cumulative-sum simplex rounding `roundToSimplexGrid`: for EVERY `x ∈ Δ^d`, rounds `x`
     onto the finite `(N + 1)`-simplex grid within `L∞`-distance `≤ 1 / (N + 1)`
     (`linfDist_roundToSimplexGrid_le`).
   * `simplexMollify`: rational tent-kernel convex mollification of ANY correspondence selection
     `g : Δ^d → Δ^d`, proving `simplexMollify_inSimplex`, `simplexMollify_lip`, and exact
     neighborhood support (`w_v(x) > 0 ⟹ ‖gridPoint N v - x‖_∞ < 2 / (N + 1)`).
   * **`approx_kakutani_simplex_rat`**: For ANY correspondence `F` on `Δ^d` with nonempty
     `Δ^d`-valued images and ANY `δ, ε > 0`, there exist `x* ∈ Δ^d`, a finite index type `Fin m`,
     convex weights `α : Fin m → ℚ`, nearby points `v_i ∈ Δ^d` with `‖v_i - x*‖_∞ ≤ δ`, and
     selections `y_i ∈ F(v_i)` such that `‖(∑ α_i • y_i) - x*‖_∞ ≤ ε`!
   * **`approx_kakutani_uhc_simplex_rat`**: When `F` is convex-valued and uniformly `δ`-UHC,
     yields **`∃ x* ∈ Δ^d, ∃ z* ∈ F x*, ‖z* - x*‖_∞ ≤ ε`**!

2. **§2 Approximate Kakutani on the Hypercube `[0, 1]^d` (`approx_kakutani_cube_rat`)**:
   * Exact counterpart on `[0, 1]^d` via `roundToCubeGrid` + `cubeMollify` +
     `approx_brouwer_cube_rat`, with both general convex-hull (`approx_kakutani_cube_rat`) and
     uniform-UHC (`approx_kakutani_uhc_cube_rat`) versions.

3. **§3 Set-Valued Arrow–Debreu / Gale–Nikaido–Debreu (`set_valued_gale_nikaido_debreu_rat`)**:
   * Upgrades `Foundations.gale_nikaido_debreu_rat` from single-valued Lipschitz excess demand to
     **arbitrary set-valued bounded excess-demand correspondences** `Z(p) ⊆ ℚ^{d+1}` satisfying
     Walras' Law (`∀ p ∈ Δ^d, ∀ z ∈ Z p, ∑ p_j z_j ≤ 0`): proves `∃ p* ∈ Δ^d` and a finite convex
     combination `z* = ∑ α_i • z_i` (`z_i ∈ Z(p_i)`, `‖p_i - p*‖_∞ ≤ δ`) such that **every market
     clears approximately (`∀ j, z* j ≤ ε`)**!

4. **§4 Debreu's Generalized Nash Equilibrium (`approx_generalized_nash_rat`)**:
   * Two-player game with coupled feasible mixed-strategy sets `X₁(σ₂) ⊆ Δ_A`, `X₂(σ₁) ⊆ Δ_B`
     (nonempty, convex, uniformly Hausdorff-continuous in opponent strategy): proves existence of a
     rational `ε`-feasible, `ε`-optimal Generalized Nash Equilibrium `(σ₁*, σ₂*)` via
     `approx_kakutani_cube_rat` and `exists_eps_argmax_rat` (zero compactness / zero `ℝ`)!
-/

namespace Rati.LogicalInduction.Kakutani

open scoped BigOperators
open Rati.Math Rati.Math.Sperner Rati.LogicalInduction.ReflectiveOracle
open Rati.LogicalInduction.Foundations

/-! ## §0 Rational `L∞` Metric & Tent-Kernel Weight Primitives -/

section LInfTent

/-- `L∞` distance `max_{j : Fin m} |x j - y j|` over `ℚ` (returns `0` when `m = 0`). -/
def linfDist {m : ℕ} (x y : Fin m → ℚ) : ℚ :=
  Finset.univ.fold max 0 fun j : Fin m => |x j - y j|

theorem linfDist_nonneg {m : ℕ} (x y : Fin m → ℚ) : 0 ≤ linfDist x y := by
  unfold linfDist
  have haux : ∀ (s : Finset (Fin m)), 0 ≤ s.fold max (0 : ℚ) fun j => |x j - y j| := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_trans ih (le_max_right _ _)
  exact haux Finset.univ

theorem abs_sub_le_linfDist {m : ℕ} (x y : Fin m → ℚ) (j : Fin m) :
    |x j - y j| ≤ linfDist x y := by
  unfold linfDist
  have haux : ∀ (s : Finset (Fin m)), j ∈ s →
      |x j - y j| ≤ s.fold max (0 : ℚ) fun i => |x i - y i| := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => cases hs
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact le_max_left _ _
      · exact le_trans (ih hs') (le_max_right _ _)
  exact haux Finset.univ (Finset.mem_univ j)

theorem linfDist_le_of_forall {m : ℕ} {x y : Fin m → ℚ} {r : ℚ} (hr : 0 ≤ r)
    (h : ∀ j : Fin m, |x j - y j| ≤ r) : linfDist x y ≤ r := by
  unfold linfDist
  have haux : ∀ (s : Finset (Fin m)),
      (s.fold max (0 : ℚ) fun j => |x j - y j|) ≤ r := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hr
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (h a) ih
  exact haux Finset.univ

theorem linfDist_triangle {m : ℕ} (x y z : Fin m → ℚ) :
    linfDist x z ≤ linfDist x y + linfDist y z := by
  refine linfDist_le_of_forall (add_nonneg (linfDist_nonneg x y) (linfDist_nonneg y z)) fun j => ?_
  calc |x j - z j| = |(x j - y j) + (y j - z j)| := by ring_nf
    _ ≤ |x j - y j| + |y j - z j| := abs_add_le _ _
    _ ≤ linfDist x y + linfDist y z :=
        add_le_add (abs_sub_le_linfDist x y j) (abs_sub_le_linfDist y z j)

theorem linfDist_comm {m : ℕ} (x y : Fin m → ℚ) : linfDist x y = linfDist y x := by
  unfold linfDist
  congr 1
  funext j
  exact abs_sub_comm (x j) (y j)

/-- `|linfDist x₁ v - linfDist x₂ v| ≤ linfDist x₁ x₂` (1-Lipschitzness of `linfDist`). -/
theorem abs_linfDist_sub_le {m : ℕ} (x₁ x₂ v : Fin m → ℚ) :
    |linfDist x₁ v - linfDist x₂ v| ≤ linfDist x₁ x₂ := by
  rw [abs_le]
  have h1 := linfDist_triangle x₁ x₂ v
  have h2 := linfDist_triangle x₂ x₁ v
  rw [linfDist_comm x₂ x₁] at h2
  constructor <;> linarith

/-- Tent-kernel weight `max 0 (r - linfDist x v)` centered at `v` with radius `r`. -/
def tentWeight {m : ℕ} (r : ℚ) (v x : Fin m → ℚ) : ℚ :=
  max 0 (r - linfDist x v)

theorem tentWeight_nonneg {m : ℕ} (r : ℚ) (v x : Fin m → ℚ) :
    0 ≤ tentWeight r v x :=
  le_max_left 0 _

theorem tentWeight_pos_imp_linfDist_lt {m : ℕ} {r : ℚ} {v x : Fin m → ℚ}
    (h : 0 < tentWeight r v x) : linfDist x v < r := by
  unfold tentWeight at h
  by_contra hge
  push Not at hge
  rw [max_eq_left (by linarith)] at h
  linarith

/-- `tentWeight r v` is **1-Lipschitz** in `linfDist`! -/
theorem abs_tentWeight_sub_le {m : ℕ} (r : ℚ) (v x₁ x₂ : Fin m → ℚ) :
    |tentWeight r v x₁ - tentWeight r v x₂| ≤ linfDist x₁ x₂ := by
  unfold tentWeight
  have hmax : ∀ a b : ℚ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  calc |max 0 (r - linfDist x₁ v) - max 0 (r - linfDist x₂ v)|
      ≤ |(r - linfDist x₁ v) - (r - linfDist x₂ v)| := hmax _ _
    _ = |linfDist x₂ v - linfDist x₁ v| := by ring_nf
    _ = |linfDist x₁ v - linfDist x₂ v| := abs_sub_comm _ _
    _ ≤ linfDist x₁ x₂ := abs_linfDist_sub_le x₁ x₂ v

/-- Quotient Lipschitz helper for weighted averages `∑ w_i(x) y_i / ∑ w_i(x)` when `0 ≤ y_i ≤ 1`,
`0 ≤ w_i(x)`, `|w_i(x₁) - w_i(x₂)| ≤ δ`, and `W(x) = ∑ w_i(x) ≥ c > 0`! -/
theorem abs_weighted_avg_sub_le {ι : Type*} (s : Finset ι)
    (w₁ w₂ y : ι → ℚ) {c δ : ℚ} (hc : 0 < c)
    (hw₂ : ∀ i ∈ s, 0 ≤ w₂ i)
    (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1)
    (hW₁ : c ≤ ∑ i ∈ s, w₁ i) (hW₂ : c ≤ ∑ i ∈ s, w₂ i)
    (hdiff : ∀ i ∈ s, |w₁ i - w₂ i| ≤ δ) :
    |(∑ i ∈ s, w₁ i * y i) / (∑ i ∈ s, w₁ i) - (∑ i ∈ s, w₂ i * y i) / (∑ i ∈ s, w₂ i)| ≤
      (2 * (s.card : ℚ) / c) * δ := by
  set W₁ := ∑ i ∈ s, w₁ i
  set W₂ := ∑ i ∈ s, w₂ i
  set N₁ := ∑ i ∈ s, w₁ i * y i
  set N₂ := ∑ i ∈ s, w₂ i * y i
  have hW₁_pos : 0 < W₁ := lt_of_lt_of_le hc hW₁
  have hW₂_pos : 0 < W₂ := lt_of_lt_of_le hc hW₂
  have hN₂_le : N₂ ≤ W₂ :=
    Finset.sum_le_sum fun i hi => by nlinarith [hw₂ i hi, (hy i hi).2]
  have hN₂_nn : 0 ≤ N₂ :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw₂ i hi) (hy i hi).1
  have hsub : N₁ / W₁ - N₂ / W₂ = ((N₁ - N₂) - (N₂ / W₂) * (W₁ - W₂)) / W₁ := by
    field_simp [ne_of_gt hW₁_pos, ne_of_gt hW₂_pos]; ring
  rw [hsub, abs_div, abs_of_pos hW₁_pos]
  have hNdiff : |N₁ - N₂| ≤ (s.card : ℚ) * δ := by
    calc |N₁ - N₂| = |∑ i ∈ s, (w₁ i - w₂ i) * y i| := by
          dsimp [N₁, N₂]; rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ s, |(w₁ i - w₂ i) * y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, δ := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (hy i hi).1]
          have h1 := hdiff i hi
          have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) h1
          nlinarith [(hy i hi).1, (hy i hi).2]
      _ = (s.card : ℚ) * δ := by simp
  have hWdiff : |W₁ - W₂| ≤ (s.card : ℚ) * δ := by
    calc |W₁ - W₂| = |∑ i ∈ s, (w₁ i - w₂ i)| := by
          dsimp [W₁, W₂]; rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ s, |w₁ i - w₂ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, δ := Finset.sum_le_sum fun i hi => hdiff i hi
      _ = (s.card : ℚ) * δ := by simp
  have hratio : |N₂ / W₂| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hN₂_nn hW₂_pos.le), div_le_one hW₂_pos]
    exact hN₂_le
  have hnum : |(N₁ - N₂) - (N₂ / W₂) * (W₁ - W₂)| ≤ 2 * (s.card : ℚ) * δ := by
    calc |(N₁ - N₂) - (N₂ / W₂) * (W₁ - W₂)|
        ≤ |N₁ - N₂| + |(N₂ / W₂) * (W₁ - W₂)| := abs_sub _ _
      _ = |N₁ - N₂| + |N₂ / W₂| * |W₁ - W₂| := by rw [abs_mul]
      _ ≤ (s.card : ℚ) * δ + 1 * ((s.card : ℚ) * δ) := by
          have hmul : |N₂ / W₂| * |W₁ - W₂| ≤ 1 * ((s.card : ℚ) * δ) :=
            mul_le_mul hratio hWdiff (abs_nonneg _) zero_le_one
          linarith
      _ = 2 * (s.card : ℚ) * δ := by ring
  calc |(N₁ - N₂) - (N₂ / W₂) * (W₁ - W₂)| / W₁
      ≤ (2 * (s.card : ℚ) * δ) / W₁ := div_le_div_of_nonneg_right hnum hW₁_pos.le
    _ ≤ (2 * (s.card : ℚ) * δ) / c := by
        have hnn : 0 ≤ 2 * (s.card : ℚ) * δ := by
          by_cases hs : s.Nonempty
          · rcases hs with ⟨i₀, hi₀⟩
            have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hdiff i₀ hi₀)
            positivity
          · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
        exact div_le_div_of_nonneg_left hnn hc hW₁
    _ = (2 * (s.card : ℚ) / c) * δ := by ring

end LInfTent

/-! ## §1 Constructive `ℝ`-Free Approximate Kakutani on `Δ^d` over `ℚ` -/

section KakutaniSimplex

/-- Finite index set of all monotone grid vectors `v : Fin d → Fin (N + 2)` representing vertices
of the `(N + 1)`-triangulated simplex `Δ^d`. -/
def simplexGrid (d N : ℕ) : Finset (Fin d → Fin (N + 2)) :=
  Finset.univ.filter fun v =>
    ∀ (i : Fin d) (hi : i.val + 1 < d), (v i).val ≤ (v ⟨i.val + 1, hi⟩).val

/-- Embed a grid vector `v : Fin d → Fin (N + 2)` into `Δ^d` via `Sperner.gridPoint`. -/
def simplexGridPt {d N : ℕ} (v : Fin d → Fin (N + 2)) : Fin (d + 1) → ℚ :=
  gridPoint N (fun i => (v i).val)

theorem simplexGridPt_inSimplex {d N : ℕ} {v : Fin d → Fin (N + 2)}
    (hv : v ∈ simplexGrid d N) : InSimplex (simplexGridPt v) :=
  gridPoint_inSimplex (fun i => Nat.le_of_lt_succ (v i).isLt) (Finset.mem_filter.mp hv).2

/-- Cumulative sum `∑_{j < m} x j` for `x : Fin (d + 1) → ℚ`. -/
def prefixSum {d : ℕ} (x : Fin (d + 1) → ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => j.val < m), x j

theorem prefixSum_zero {d : ℕ} (x : Fin (d + 1) → ℚ) : prefixSum x 0 = 0 := by
  simp [prefixSum]

theorem prefixSum_succ {d : ℕ} (x : Fin (d + 1) → ℚ) (j : Fin (d + 1)) :
    prefixSum x (j.val + 1) = prefixSum x j.val + x j := by
  unfold prefixSum
  have hset : Finset.univ.filter (fun i : Fin (d + 1) => i.val < j.val + 1) =
      insert j (Finset.univ.filter (fun i : Fin (d + 1) => i.val < j.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  ring

theorem prefixSum_top {d : ℕ} {x : Fin (d + 1) → ℚ} (hx : InSimplex x) :
    prefixSum x (d + 1) = 1 := by
  unfold prefixSum
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt), hx.2]

theorem prefixSum_bounds {d : ℕ} {x : Fin (d + 1) → ℚ} (hx : InSimplex x) (m : ℕ) :
    0 ≤ prefixSum x m ∧ prefixSum x m ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun j _ => hx.1 j, ?_⟩
  calc prefixSum x m ≤ ∑ j : Fin (d + 1), x j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hx.1 j
    _ = 1 := hx.2

theorem prefixSum_mono {d : ℕ} {x : Fin (d + 1) → ℚ} (hx : InSimplex x) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) : prefixSum x m₁ ≤ prefixSum x m₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hm⟩)
    fun j _ _ => hx.1 j

/-- Exact cumulative-sum rounding of any `x ∈ Δ^d` onto `simplexGrid d N`:
`v i := min (N + 1) ⌊(N + 1) * prefixSum x (i + 1)⌋`! -/
def roundToSimplexGrid (d N : ℕ) (x : Fin (d + 1) → ℚ) : Fin d → Fin (N + 2) :=
  fun i =>
    ⟨min (N + 1) ⌊(N + 1 : ℚ) * prefixSum x (i.val + 1)⌋₊,
      Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

theorem roundToSimplexGrid_mem {d N : ℕ} {x : Fin (d + 1) → ℚ} (hx : InSimplex x) :
    roundToSimplexGrid d N x ∈ simplexGrid d N := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
  simp only [roundToSimplexGrid]
  refine min_le_min_left (N + 1) (Nat.floor_mono ?_)
  exact mul_le_mul_of_nonneg_left (prefixSum_mono hx (by omega)) (by positivity)

/-- **Uniform `1 / (N + 1)` Simplex Grid Rounding Bound (`linfDist_roundToSimplexGrid_le`)**:
For EVERY `x ∈ Δ^d`, `linfDist x (simplexGridPt (roundToSimplexGrid d N x)) ≤ 1 / (N + 1)`! -/
theorem linfDist_roundToSimplexGrid_le {d N : ℕ} {x : Fin (d + 1) → ℚ} (hx : InSimplex x) :
    linfDist x (simplexGridPt (roundToSimplexGrid d N x)) ≤ 1 / (N + 1 : ℚ) := by
  have hN_pos : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  let v : Fin d → ℕ := fun i => (roundToSimplexGrid d N x i).val
  have hv_eq : ∀ i : Fin d, v i = ⌊(N + 1 : ℚ) * prefixSum x (i.val + 1)⌋₊ := fun i => by
    dsimp [v, roundToSimplexGrid]
    have hle : ⌊(N + 1 : ℚ) * prefixSum x (i.val + 1)⌋₊ ≤ N + 1 := by
      have h1 : (N + 1 : ℚ) * prefixSum x (i.val + 1) ≤ (N + 1 : ℚ) := by
        nlinarith [(prefixSum_bounds hx (i.val + 1)).2]
      exact Nat.floor_le_of_le (by exact_mod_cast h1)
    exact Nat.min_eq_right hle
  -- Check `extCoord N v m` approximates `(N + 1) * prefixSum x m` within `[0, 1)` for `m ≤ d + 1`!
  have hext : ∀ m : ℕ, m ≤ d + 1 →
      (N + 1 : ℚ) * prefixSum x m - 1 < (KuhnSimplex.extCoord N v m : ℚ) ∧
      (KuhnSimplex.extCoord N v m : ℚ) ≤ (N + 1 : ℚ) * prefixSum x m := by
    intro m hm
    cases m with
    | zero =>
      simp only [KuhnSimplex.extCoord, prefixSum_zero, mul_zero, Nat.cast_zero]
      exact ⟨by linarith, le_rfl⟩
    | succ k =>
      by_cases hkd : k < d
      · simp only [KuhnSimplex.extCoord, hkd, ↓reduceDIte, hv_eq ⟨k, hkd⟩]
        have hnn : 0 ≤ (N + 1 : ℚ) * prefixSum x (k + 1) :=
          mul_nonneg hN_pos.le (prefixSum_bounds hx (k + 1)).1
        exact ⟨by linarith [Nat.lt_floor_add_one ((N + 1 : ℚ) * prefixSum x (k + 1))],
          Nat.floor_le hnn⟩
      · have hkeq : k = d := by omega
        subst hkeq
        simp only [KuhnSimplex.extCoord, lt_irrefl, ↓reduceDIte, prefixSum_top hx, mul_one,
          Nat.cast_add, Nat.cast_one]
        exact ⟨by linarith, le_rfl⟩
  have hmono : ∀ (i : Fin d) (hi : i.val + 1 < d), v i ≤ v ⟨i.val + 1, hi⟩ :=
    (Finset.mem_filter.mp (roundToSimplexGrid_mem (N := N) hx)).2
  have hle : ∀ i : Fin d, v i ≤ N + 1 :=
    fun i => Nat.le_of_lt_succ (roundToSimplexGrid d N x i).isLt
  refine linfDist_le_of_forall (div_nonneg zero_le_one hN_pos.le) fun j => ?_
  have h1 := hext j.val (Nat.le_of_lt j.isLt)
  have h2 := hext (j.val + 1) j.isLt
  have hmono_j := KuhnSimplex.extCoord_mono hle hmono j
  have hbary_cast : (KuhnSimplex.bary N v j : ℚ) =
      (KuhnSimplex.extCoord N v (j.val + 1) : ℚ) - (KuhnSimplex.extCoord N v j.val : ℚ) := by
    unfold KuhnSimplex.bary
    exact Nat.cast_sub hmono_j
  have hpt : simplexGridPt (roundToSimplexGrid d N x) j =
      (KuhnSimplex.bary N v j : ℚ) / (N + 1 : ℚ) := rfl
  rw [hpt, abs_le]
  have hdiff_eq : (N + 1 : ℚ) * x j =
      (N + 1 : ℚ) * prefixSum x (j.val + 1) - (N + 1 : ℚ) * prefixSum x j.val := by
    rw [prefixSum_succ]; ring
  have hbound : -1 ≤ (N + 1 : ℚ) * x j - (KuhnSimplex.bary N v j : ℚ) ∧
      (N + 1 : ℚ) * x j - (KuhnSimplex.bary N v j : ℚ) ≤ 1 := by
    rw [hbary_cast, hdiff_eq]
    constructor <;> linarith
  have hsub : x j - (KuhnSimplex.bary N v j : ℚ) / (N + 1 : ℚ) =
      ((N + 1 : ℚ) * x j - (KuhnSimplex.bary N v j : ℚ)) / (N + 1 : ℚ) := by
    field_simp [ne_of_gt hN_pos]
  rw [hsub]
  constructor
  · have : -(1 : ℚ) / (N + 1 : ℚ) = -(1 / (N + 1 : ℚ)) := by ring
    rw [← this]
    exact div_le_div_of_nonneg_right hbound.1 hN_pos.le
  · exact div_le_div_of_nonneg_right hbound.2 hN_pos.le

/-- Tent-kernel convex mollification of a grid selection `g` over `simplexGrid d N` with radius
`2 / (N + 1)`. -/
def simplexMollify (d N : ℕ) (g : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ))
    (x : Fin (d + 1) → ℚ) (j : Fin (d + 1)) : ℚ :=
  let r : ℚ := 2 / (N + 1 : ℚ)
  let W : ℚ := ∑ v ∈ simplexGrid d N, tentWeight r (simplexGridPt v) x
  (∑ v ∈ simplexGrid d N, tentWeight r (simplexGridPt v) x * g (simplexGridPt v) j) / W

theorem simplexMollify_denom_ge {d N : ℕ} {x : Fin (d + 1) → ℚ} (hx : InSimplex x) :
    1 / (N + 1 : ℚ) ≤
      ∑ v ∈ simplexGrid d N, tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x := by
  let v₀ := roundToSimplexGrid d N x
  have hv₀_mem : v₀ ∈ simplexGrid d N := roundToSimplexGrid_mem hx
  have hd_le := linfDist_roundToSimplexGrid_le (N := N) hx
  have hw₀ : 1 / (N + 1 : ℚ) ≤ tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v₀) x := by
    unfold tentWeight
    have h21 : 2 / (N + 1 : ℚ) - 1 / (N + 1 : ℚ) = 1 / (N + 1 : ℚ) := by ring
    have : 2 / (N + 1 : ℚ) - linfDist x (simplexGridPt v₀) ≤
        max 0 (2 / (N + 1 : ℚ) - linfDist x (simplexGridPt v₀)) := le_max_right _ _
    linarith
  exact le_trans hw₀ (Finset.single_le_sum (fun v _ => tentWeight_nonneg _ _ _) hv₀_mem)

theorem simplexMollify_inSimplex {d N : ℕ}
    {g : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ)}
    (hg : ∀ y, InSimplex y → InSimplex (g y))
    {x : Fin (d + 1) → ℚ} (hx : InSimplex x) :
    InSimplex (simplexMollify d N g x) := by
  have hW_pos : 0 < ∑ v ∈ simplexGrid d N, tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x :=
    lt_of_lt_of_le (by positivity) (simplexMollify_denom_ge hx)
  refine ⟨fun j => div_nonneg (Finset.sum_nonneg fun v hv =>
    mul_nonneg (tentWeight_nonneg _ _ _) ((hg _ (simplexGridPt_inSimplex hv)).1 j)) hW_pos.le, ?_⟩
  unfold simplexMollify
  rw [← Finset.sum_div, Finset.sum_comm]
  calc (∑ v ∈ simplexGrid d N, ∑ j : Fin (d + 1),
          tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x * g (simplexGridPt v) j) /
        (∑ v ∈ simplexGrid d N, tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x)
      = (∑ v ∈ simplexGrid d N, tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x *
          ∑ j : Fin (d + 1), g (simplexGridPt v) j) /
        (∑ v ∈ simplexGrid d N, tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x) := by
        congr 1; exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum ..).symm
    _ = (∑ v ∈ simplexGrid d N, tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x) /
        (∑ v ∈ simplexGrid d N, tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x) := by
        congr 1; refine Finset.sum_congr rfl fun v hv => ?_
        rw [(hg _ (simplexGridPt_inSimplex hv)).2, mul_one]
    _ = 1 := div_self (ne_of_gt hW_pos)

theorem simplexMollify_lip {d N : ℕ}
    {g : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ)}
    (hg : ∀ y, InSimplex y → InSimplex (g y))
    {x₁ x₂ : Fin (d + 1) → ℚ} (hx₁ : InSimplex x₁) (hx₂ : InSimplex x₂)
    {η : ℚ} (hη : ∀ i, |x₁ i - x₂ i| ≤ η) (j : Fin (d + 1)) :
    |simplexMollify d N g x₁ j - simplexMollify d N g x₂ j| ≤
      (2 * ((simplexGrid d N).card : ℚ) * (N + 1 : ℚ)) * η := by
  have hη_nn : 0 ≤ η := le_trans (abs_nonneg _) (hη 0)
  have hlinf : linfDist x₁ x₂ ≤ η := linfDist_le_of_forall hη_nn hη
  have hN_pos : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  have hc_pos : (0 : ℚ) < 1 / (N + 1 : ℚ) := by positivity
  have hbound := abs_weighted_avg_sub_le (simplexGrid d N)
    (fun v => tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x₁)
    (fun v => tentWeight (2 / (N + 1 : ℚ)) (simplexGridPt v) x₂)
    (fun v => g (simplexGridPt v) j) hc_pos
    (fun v _ => tentWeight_nonneg _ _ _)
    (fun v hv => by
      have hg_in := hg _ (simplexGridPt_inSimplex hv)
      refine ⟨hg_in.1 j, ?_⟩
      calc g (simplexGridPt v) j ≤ ∑ i : Fin (d + 1), g (simplexGridPt v) i :=
            Finset.single_le_sum (fun i _ => hg_in.1 i) (Finset.mem_univ j)
        _ = 1 := hg_in.2)
    (simplexMollify_denom_ge hx₁)
    (simplexMollify_denom_ge hx₂)
    (fun v _ => le_trans (abs_tentWeight_sub_le _ _ _ _) hlinf)
  have hconst : 2 * ((simplexGrid d N).card : ℚ) / (1 / (N + 1 : ℚ)) =
      2 * ((simplexGrid d N).card : ℚ) * (N + 1 : ℚ) := by
    field_simp [ne_of_gt hN_pos]
  rw [hconst] at hbound
  exact hbound

/-- **FLAGSHIP CONSTRUCTIVE `ℝ`-FREE APPROXIMATE KAKUTANI ON `Δ^d` OVER `ℚ`**:
For **ANY** set-valued correspondence `F : (Fin (d + 1) → ℚ) → Set (Fin (d + 1) → ℚ)` with
nonempty `Δ^d`-valued images on `Δ^d`, and ANY rational tolerances `δ > 0`, `ε > 0`, there exist:
* a rational point `x* ∈ Δ^d`,
* a finite family `(v_k, y_k, α_k)` indexed by `k : Fin m` with convex weights `α_k ≥ 0`,
  `∑ α_k = 1`,
* EVERY `v_k ∈ Δ^d` within `L∞`-distance `≤ δ` of `x*`,
* EVERY `y_k ∈ F (v_k)` with `y_k ∈ Δ^d`, and
* the convex combination `y* = ∑ α_k • y_k` satisfies `∀ j, |y* j - x* j| ≤ ε`!
ZERO continuity assumptions on `F` are needed for this finite-grid convex-hull form! -/
theorem approx_kakutani_simplex_rat (d : ℕ)
    (F : (Fin (d + 1) → ℚ) → Set (Fin (d + 1) → ℚ))
    (hF : ∀ x, InSimplex x → ∃ y ∈ F x, InSimplex y)
    {δ ε : ℚ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (xStar : Fin (d + 1) → ℚ) (m : ℕ) (α : Fin m → ℚ)
      (v y : Fin m → Fin (d + 1) → ℚ),
      InSimplex xStar ∧
      (∀ k, 0 ≤ α k) ∧
      (∑ k : Fin m, α k = 1) ∧
      (∀ k, InSimplex (v k) ∧ (∀ j, |v k j - xStar j| ≤ δ) ∧
        y k ∈ F (v k) ∧ InSimplex (y k)) ∧
      (∀ j, |(∑ k : Fin m, α k * y k j) - xStar j| ≤ ε) := by
  -- Choose grid resolution `N` so that `2 / (N + 1) ≤ δ`:
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hN_pos : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  have hrad_le : 2 / (N + 1 : ℚ) ≤ δ := by
    have h1 : 2 < (N : ℚ) * δ := (div_lt_iff₀ hδ).mp hN
    exact (div_le_iff₀ hN_pos).mpr (by nlinarith)
  -- Pick an arbitrary selection `g x ∈ F x` on `Δ^d`:
  have hsel : ∀ x, ∃ y, InSimplex x → y ∈ F x ∧ InSimplex y := fun x => by
    by_cases hx : InSimplex x
    · obtain ⟨y, hyF, hyS⟩ := hF x hx; exact ⟨y, fun _ => ⟨hyF, hyS⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose g hg using hsel
  have hg_in : ∀ x, InSimplex x → InSimplex (g x) := fun x hx => (hg x hx).2
  -- Apply `approx_brouwer_simplex_rat` to `simplexMollify d N g`!
  let L : ℚ := 2 * ((simplexGrid d N).card : ℚ) * (N + 1 : ℚ)
  have hL_nn : 0 ≤ L := by positivity
  obtain ⟨xStar, hxStar, hfix⟩ :=
    approx_brouwer_simplex_rat d (simplexMollify d N g)
      (fun x hx => simplexMollify_inSimplex hg_in hx) L hL_nn
      (fun x₁ x₂ hx₁ hx₂ η hη j => simplexMollify_lip hg_in hx₁ hx₂ hη j) ε hε
  -- Extract active grid vertices `S := {v ∈ simplexGrid d N | tentWeight > 0}`!
  let r : ℚ := 2 / (N + 1 : ℚ)
  let S := (simplexGrid d N).filter fun v => 0 < tentWeight r (simplexGridPt v) xStar
  let W : ℚ := ∑ v ∈ simplexGrid d N, tentWeight r (simplexGridPt v) xStar
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) (simplexMollify_denom_ge hxStar)
  have hW_eq : ∑ v ∈ S, tentWeight r (simplexGridPt v) xStar = W := by
    dsimp [S, W]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hpos
    · rfl
    · exact (le_antisymm (not_lt.mp hpos) (tentWeight_nonneg _ _ _)).symm
  -- Re-index `S` by `Fin S.card` via `S.equivFin`:
  let e := S.equivFin
  refine ⟨xStar, S.card,
    fun k => tentWeight r (simplexGridPt (e.symm k).1) xStar / W,
    fun k => simplexGridPt (e.symm k).1,
    fun k => g (simplexGridPt (e.symm k).1),
    hxStar,
    fun k => div_nonneg (tentWeight_nonneg _ _ _) hW_pos.le,
    ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    have hsum : ∑ k : Fin S.card, tentWeight r (simplexGridPt (e.symm k).1) xStar =
        ∑ v ∈ S, tentWeight r (simplexGridPt v) xStar := by
      rw [← Finset.sum_attach S (fun v => tentWeight r (simplexGridPt v) xStar)]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hsum, hW_eq, div_self (ne_of_gt hW_pos)]
  · intro k
    have hk_mem : (e.symm k).1 ∈ S := (e.symm k).2
    have hv_grid : (e.symm k).1 ∈ simplexGrid d N := (Finset.mem_filter.mp hk_mem).1
    have hw_pos : 0 < tentWeight r (simplexGridPt (e.symm k).1) xStar :=
      (Finset.mem_filter.mp hk_mem).2
    have hdist_lt : linfDist xStar (simplexGridPt (e.symm k).1) < r :=
      tentWeight_pos_imp_linfDist_lt hw_pos
    have hv_in : InSimplex (simplexGridPt (e.symm k).1) := simplexGridPt_inSimplex hv_grid
    refine ⟨hv_in, fun j => ?_, (hg _ hv_in).1, (hg _ hv_in).2⟩
    rw [abs_sub_comm]
    exact le_trans (abs_sub_le_linfDist xStar _ j) (le_trans hdist_lt.le hrad_le)
  · intro j
    have hsum_eq :
        ∑ k : Fin S.card, (tentWeight r (simplexGridPt (e.symm k).1) xStar / W) *
            g (simplexGridPt (e.symm k).1) j =
          simplexMollify d N g xStar j := by
      unfold simplexMollify
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      have h1 : ∑ k : Fin S.card,
            tentWeight r (simplexGridPt (e.symm k).1) xStar * g (simplexGridPt (e.symm k).1) j =
          ∑ v ∈ S, tentWeight r (simplexGridPt v) xStar * g (simplexGridPt v) j := by
        rw [← Finset.sum_attach S]
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [h1]
      dsimp [S]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hpos
      · rfl
      · have h0 : tentWeight r (simplexGridPt v) xStar = 0 :=
          le_antisymm (not_lt.mp hpos) (tentWeight_nonneg _ _ _)
        rw [h0, zero_mul]
    rw [hsum_eq]
    exact hfix j

/-- **Uniform Upper-Hemicontinuous Convex-Valued Kakutani on `Δ^d` over `ℚ`**:
When `F` has convex values on `Δ^d` and is uniformly `δ`-upper-hemicontinuous (`‖v - x‖_∞ ≤ δ →
∀ y ∈ F v, ∃ z ∈ F x, ‖y - z‖_∞ ≤ ε / 2`), there exist **`x* ∈ Δ^d` AND `z* ∈ F x*`** with
`∀ j, |z* j - x* j| ≤ ε`! -/
theorem approx_kakutani_uhc_simplex_rat (d : ℕ)
    (F : (Fin (d + 1) → ℚ) → Set (Fin (d + 1) → ℚ))
    (hF_ne : ∀ x, InSimplex x → ∃ y ∈ F x, InSimplex y)
    (hF_conv : ∀ x, InSimplex x → ∀ (m : ℕ) (α : Fin m → ℚ) (z : Fin m → Fin (d + 1) → ℚ),
      (∀ k, 0 ≤ α k) → (∑ k, α k = 1) → (∀ k, z k ∈ F x) →
      (fun j => ∑ k, α k * z k j) ∈ F x)
    {δ ε : ℚ} (hδ : 0 < δ) (hε : 0 < ε)
    (hF_uhc : ∀ x v, InSimplex x → InSimplex v → (∀ j, |v j - x j| ≤ δ) →
      ∀ y ∈ F v, ∃ z ∈ F x, ∀ j, |y j - z j| ≤ ε / 2) :
    ∃ xStar zStar : Fin (d + 1) → ℚ,
      InSimplex xStar ∧ zStar ∈ F xStar ∧ ∀ j, |zStar j - xStar j| ≤ ε := by
  obtain ⟨xStar, m, α, v, y, hxStar, hα0, hα1, hvy, hfix⟩ :=
    approx_kakutani_simplex_rat d F hF_ne hδ (by linarith : (0 : ℚ) < ε / 2)
  have happrox : ∀ k : Fin m, ∃ z ∈ F xStar, ∀ j, |y k j - z j| ≤ ε / 2 := fun k =>
    hF_uhc xStar (v k) hxStar (hvy k).1 (hvy k).2.1 (y k) (hvy k).2.2.1
  choose z hzF hzdist using happrox
  let zStar : Fin (d + 1) → ℚ := fun j => ∑ k : Fin m, α k * z k j
  refine ⟨xStar, zStar, hxStar, hF_conv xStar hxStar m α z hα0 hα1 hzF, fun j => ?_⟩
  have hdiff : |zStar j - ∑ k : Fin m, α k * y k j| ≤ ε / 2 := by
    calc |zStar j - ∑ k : Fin m, α k * y k j|
        = |∑ k : Fin m, α k * (z k j - y k j)| := by
          dsimp [zStar]; rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : Fin m, |α k * (z k j - y k j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, α k * (ε / 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hα0 k), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hzdist k j) (hα0 k)
      _ = ε / 2 := by rw [← Finset.sum_mul, hα1, one_mul]
  calc |zStar j - xStar j|
      = |(zStar j - ∑ k : Fin m, α k * y k j) + ((∑ k : Fin m, α k * y k j) - xStar j)| := by
        ring_nf
    _ ≤ |zStar j - ∑ k : Fin m, α k * y k j| + |(∑ k : Fin m, α k * y k j) - xStar j| :=
        abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hdiff (hfix j)
    _ = ε := by ring

end KakutaniSimplex

/-! ## §2 Constructive `ℝ`-Free Approximate Kakutani on the Hypercube `[0, 1]^d` -/

section KakutaniCube

/-- Rational point of `(Fin d → Fin (N + 2))` inside the unit hypercube `[0, 1]^d`. -/
def cubeGridPt {d N : ℕ} (v : Fin d → Fin (N + 2)) (i : Fin d) : ℚ :=
  ((v i).val : ℚ) / (N + 1 : ℚ)

theorem cubeGridPt_inCube {d N : ℕ} (v : Fin d → Fin (N + 2)) : InCube (cubeGridPt v) := by
  have hN_pos : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  intro i
  refine ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ (v i).isLt

/-- Coordinatewise rounding of `x ∈ [0, 1]^d` onto `(Fin d → Fin (N + 2))`. -/
def roundToCubeGrid (d N : ℕ) (x : Fin d → ℚ) : Fin d → Fin (N + 2) :=
  fun i => ⟨min (N + 1) ⌊(N + 1 : ℚ) * x i⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

theorem linfDist_roundToCubeGrid_le {d N : ℕ} {x : Fin d → ℚ} (hx : InCube x) :
    linfDist x (cubeGridPt (roundToCubeGrid d N x)) ≤ 1 / (N + 1 : ℚ) := by
  have hN_pos : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  refine linfDist_le_of_forall (div_nonneg zero_le_one hN_pos.le) fun i => ?_
  have hle : ⌊(N + 1 : ℚ) * x i⌋₊ ≤ N + 1 := by
    have h1 : (N + 1 : ℚ) * x i ≤ (N + 1 : ℚ) := by nlinarith [(hx i).2]
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hv : (roundToCubeGrid d N x i).val = ⌊(N + 1 : ℚ) * x i⌋₊ := Nat.min_eq_right hle
  unfold cubeGridPt
  rw [hv]
  have hnn : 0 ≤ (N + 1 : ℚ) * x i := mul_nonneg hN_pos.le (hx i).1
  have hfl1 : (⌊(N + 1 : ℚ) * x i⌋₊ : ℚ) ≤ (N + 1 : ℚ) * x i := Nat.floor_le hnn
  have hfl2 : (N + 1 : ℚ) * x i < (⌊(N + 1 : ℚ) * x i⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one _
  have hsub : x i - (⌊(N + 1 : ℚ) * x i⌋₊ : ℚ) / (N + 1 : ℚ) =
      ((N + 1 : ℚ) * x i - (⌊(N + 1 : ℚ) * x i⌋₊ : ℚ)) / (N + 1 : ℚ) := by
    field_simp [ne_of_gt hN_pos]
  rw [hsub, abs_div, abs_of_pos hN_pos]
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  rw [abs_le]; constructor <;> linarith

/-- Tent-kernel convex mollification over the hypercube grid `Fin d → Fin (N + 2)`. -/
def cubeMollify (d N : ℕ) (g : (Fin d → ℚ) → (Fin d → ℚ))
    (x : Fin d → ℚ) (i : Fin d) : ℚ :=
  let r : ℚ := 2 / (N + 1 : ℚ)
  let W : ℚ := ∑ v : Fin d → Fin (N + 2), tentWeight r (cubeGridPt v) x
  (∑ v : Fin d → Fin (N + 2), tentWeight r (cubeGridPt v) x * g (cubeGridPt v) i) / W

theorem cubeMollify_denom_ge {d N : ℕ} {x : Fin d → ℚ} (hx : InCube x) :
    1 / (N + 1 : ℚ) ≤
      ∑ v : Fin d → Fin (N + 2), tentWeight (2 / (N + 1 : ℚ)) (cubeGridPt v) x := by
  let v₀ := roundToCubeGrid d N x
  have hd_le := linfDist_roundToCubeGrid_le (N := N) hx
  have hw₀ : 1 / (N + 1 : ℚ) ≤ tentWeight (2 / (N + 1 : ℚ)) (cubeGridPt v₀) x := by
    unfold tentWeight
    have h21 : 2 / (N + 1 : ℚ) - 1 / (N + 1 : ℚ) = 1 / (N + 1 : ℚ) := by ring
    have : 2 / (N + 1 : ℚ) - linfDist x (cubeGridPt v₀) ≤
        max 0 (2 / (N + 1 : ℚ) - linfDist x (cubeGridPt v₀)) := le_max_right _ _
    linarith
  exact le_trans hw₀
    (Finset.single_le_sum (fun v _ => tentWeight_nonneg _ _ _) (Finset.mem_univ v₀))

theorem cubeMollify_inCube {d N : ℕ} {g : (Fin d → ℚ) → (Fin d → ℚ)}
    (hg : ∀ x, InCube x → InCube (g x)) {x : Fin d → ℚ} (hx : InCube x) :
    InCube (cubeMollify d N g x) := by
  have hW_pos : 0 < ∑ v : Fin d → Fin (N + 2), tentWeight (2 / (N + 1 : ℚ)) (cubeGridPt v) x :=
    lt_of_lt_of_le (by positivity) (cubeMollify_denom_ge hx)
  intro i
  refine ⟨div_nonneg (Finset.sum_nonneg fun v _ =>
    mul_nonneg (tentWeight_nonneg _ _ _) ((hg _ (cubeGridPt_inCube v) i).1)) hW_pos.le,
    (div_le_one hW_pos).mpr (Finset.sum_le_sum fun v _ => ?_)⟩
  nlinarith [tentWeight_nonneg (2 / (N + 1 : ℚ)) (cubeGridPt v) x, (hg _ (cubeGridPt_inCube v) i).2]

theorem cubeMollify_lip {d N : ℕ} {g : (Fin d → ℚ) → (Fin d → ℚ)}
    (hg : ∀ x, InCube x → InCube (g x))
    {x₁ x₂ : Fin d → ℚ} (hx₁ : InCube x₁) (hx₂ : InCube x₂)
    {η : ℚ} (hη : ∀ i, |x₁ i - x₂ i| ≤ η) (i : Fin d) :
    |cubeMollify d N g x₁ i - cubeMollify d N g x₂ i| ≤
      (2 * ((Finset.univ : Finset (Fin d → Fin (N + 2))).card : ℚ) * (N + 1 : ℚ)) * η := by
  have hη_nn : 0 ≤ η := le_trans (abs_nonneg _) (hη i)
  have hlinf : linfDist x₁ x₂ ≤ η := linfDist_le_of_forall hη_nn hη
  have hN_pos : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  have hc_pos : (0 : ℚ) < 1 / (N + 1 : ℚ) := by positivity
  have hbound := abs_weighted_avg_sub_le (Finset.univ : Finset (Fin d → Fin (N + 2)))
    (fun v => tentWeight (2 / (N + 1 : ℚ)) (cubeGridPt v) x₁)
    (fun v => tentWeight (2 / (N + 1 : ℚ)) (cubeGridPt v) x₂)
    (fun v => g (cubeGridPt v) i) hc_pos
    (fun v _ => tentWeight_nonneg _ _ _)
    (fun v _ => hg _ (cubeGridPt_inCube v) i)
    (cubeMollify_denom_ge hx₁)
    (cubeMollify_denom_ge hx₂)
    (fun v _ => le_trans (abs_tentWeight_sub_le _ _ _ _) hlinf)
  have hconst : 2 * ((Finset.univ : Finset (Fin d → Fin (N + 2))).card : ℚ) / (1 / (N + 1 : ℚ)) =
      2 * ((Finset.univ : Finset (Fin d → Fin (N + 2))).card : ℚ) * (N + 1 : ℚ) := by
    field_simp [ne_of_gt hN_pos]
  rw [hconst] at hbound
  exact hbound

/-- **Constructive `ℝ`-Free Approximate Kakutani Fixed-Point Theorem on `[0, 1]^d` over `ℚ`**. -/
theorem approx_kakutani_cube_rat (d : ℕ)
    (F : (Fin d → ℚ) → Set (Fin d → ℚ))
    (hF : ∀ x, InCube x → ∃ y ∈ F x, InCube y)
    {δ ε : ℚ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (xStar : Fin d → ℚ) (m : ℕ) (α : Fin m → ℚ)
      (v y : Fin m → Fin d → ℚ),
      InCube xStar ∧
      (∀ k, 0 ≤ α k) ∧
      (∑ k : Fin m, α k = 1) ∧
      (∀ k, InCube (v k) ∧ (∀ i, |v k i - xStar i| ≤ δ) ∧
        y k ∈ F (v k) ∧ InCube (y k)) ∧
      (∀ i, |(∑ k : Fin m, α k * y k i) - xStar i| ≤ ε) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hN_pos : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  have hrad_le : 2 / (N + 1 : ℚ) ≤ δ := by
    have h1 : 2 < (N : ℚ) * δ := (div_lt_iff₀ hδ).mp hN
    exact (div_le_iff₀ hN_pos).mpr (by nlinarith)
  have hsel : ∀ x, ∃ y, InCube x → y ∈ F x ∧ InCube y := fun x => by
    by_cases hx : InCube x
    · obtain ⟨y, hyF, hyC⟩ := hF x hx; exact ⟨y, fun _ => ⟨hyF, hyC⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose g hg using hsel
  have hg_in : ∀ x, InCube x → InCube (g x) := fun x hx => (hg x hx).2
  let L : ℚ := 2 * ((Finset.univ : Finset (Fin d → Fin (N + 2))).card : ℚ) * (N + 1 : ℚ)
  have hL_nn : 0 ≤ L := by positivity
  obtain ⟨xStar, hxStar, hfix⟩ :=
    approx_brouwer_cube_rat d (cubeMollify d N g)
      (fun x hx => cubeMollify_inCube hg_in hx) L hL_nn
      (fun x₁ x₂ hx₁ hx₂ η hη i => cubeMollify_lip hg_in hx₁ hx₂ hη i) ε hε
  let r : ℚ := 2 / (N + 1 : ℚ)
  let S := (Finset.univ : Finset (Fin d → Fin (N + 2))).filter fun v =>
    0 < tentWeight r (cubeGridPt v) xStar
  let W : ℚ := ∑ v : Fin d → Fin (N + 2), tentWeight r (cubeGridPt v) xStar
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) (cubeMollify_denom_ge hxStar)
  have hW_eq : ∑ v ∈ S, tentWeight r (cubeGridPt v) xStar = W := by
    dsimp [S, W]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hpos
    · rfl
    · exact (le_antisymm (not_lt.mp hpos) (tentWeight_nonneg _ _ _)).symm
  let e := S.equivFin
  refine ⟨xStar, S.card,
    fun k => tentWeight r (cubeGridPt (e.symm k).1) xStar / W,
    fun k => cubeGridPt (e.symm k).1,
    fun k => g (cubeGridPt (e.symm k).1),
    hxStar,
    fun k => div_nonneg (tentWeight_nonneg _ _ _) hW_pos.le,
    ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    have hsum : ∑ k : Fin S.card, tentWeight r (cubeGridPt (e.symm k).1) xStar =
        ∑ v ∈ S, tentWeight r (cubeGridPt v) xStar := by
      rw [← Finset.sum_attach S (fun v => tentWeight r (cubeGridPt v) xStar)]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hsum, hW_eq, div_self (ne_of_gt hW_pos)]
  · intro k
    have hk_mem : (e.symm k).1 ∈ S := (e.symm k).2
    have hw_pos : 0 < tentWeight r (cubeGridPt (e.symm k).1) xStar :=
      (Finset.mem_filter.mp hk_mem).2
    have hdist_lt : linfDist xStar (cubeGridPt (e.symm k).1) < r :=
      tentWeight_pos_imp_linfDist_lt hw_pos
    have hv_in : InCube (cubeGridPt (e.symm k).1) := cubeGridPt_inCube (e.symm k).1
    refine ⟨hv_in, fun i => ?_, (hg _ hv_in).1, (hg _ hv_in).2⟩
    rw [abs_sub_comm]
    exact le_trans (abs_sub_le_linfDist xStar _ i) (le_trans hdist_lt.le hrad_le)
  · intro i
    have hsum_eq :
        ∑ k : Fin S.card, (tentWeight r (cubeGridPt (e.symm k).1) xStar / W) *
            g (cubeGridPt (e.symm k).1) i =
          cubeMollify d N g xStar i := by
      unfold cubeMollify
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      have h1 : ∑ k : Fin S.card,
            tentWeight r (cubeGridPt (e.symm k).1) xStar * g (cubeGridPt (e.symm k).1) i =
          ∑ v ∈ S, tentWeight r (cubeGridPt v) xStar * g (cubeGridPt v) i := by
        rw [← Finset.sum_attach S]
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [h1]
      dsimp [S]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hpos
      · rfl
      · have h0 : tentWeight r (cubeGridPt v) xStar = 0 :=
          le_antisymm (not_lt.mp hpos) (tentWeight_nonneg _ _ _)
        rw [h0, zero_mul]
    rw [hsum_eq]
    exact hfix i

/-- Uniform UHC convex-valued Kakutani on `[0, 1]^d` over `ℚ`. -/
theorem approx_kakutani_uhc_cube_rat (d : ℕ)
    (F : (Fin d → ℚ) → Set (Fin d → ℚ))
    (hF_ne : ∀ x, InCube x → ∃ y ∈ F x, InCube y)
    (hF_conv : ∀ x, InCube x → ∀ (m : ℕ) (α : Fin m → ℚ) (z : Fin m → Fin d → ℚ),
      (∀ k, 0 ≤ α k) → (∑ k, α k = 1) → (∀ k, z k ∈ F x) →
      (fun i => ∑ k, α k * z k i) ∈ F x)
    {δ ε : ℚ} (hδ : 0 < δ) (hε : 0 < ε)
    (hF_uhc : ∀ x v, InCube x → InCube v → (∀ i, |v i - x i| ≤ δ) →
      ∀ y ∈ F v, ∃ z ∈ F x, ∀ i, |y i - z i| ≤ ε / 2) :
    ∃ xStar zStar : Fin d → ℚ,
      InCube xStar ∧ zStar ∈ F xStar ∧ ∀ i, |zStar i - xStar i| ≤ ε := by
  obtain ⟨xStar, m, α, v, y, hxStar, hα0, hα1, hvy, hfix⟩ :=
    approx_kakutani_cube_rat d F hF_ne hδ (by linarith : (0 : ℚ) < ε / 2)
  have happrox : ∀ k : Fin m, ∃ z ∈ F xStar, ∀ i, |y k i - z i| ≤ ε / 2 := fun k =>
    hF_uhc xStar (v k) hxStar (hvy k).1 (hvy k).2.1 (y k) (hvy k).2.2.1
  choose z hzF hzdist using happrox
  let zStar : Fin d → ℚ := fun i => ∑ k : Fin m, α k * z k i
  refine ⟨xStar, zStar, hxStar, hF_conv xStar hxStar m α z hα0 hα1 hzF, fun i => ?_⟩
  have hdiff : |zStar i - ∑ k : Fin m, α k * y k i| ≤ ε / 2 := by
    calc |zStar i - ∑ k : Fin m, α k * y k i|
        = |∑ k : Fin m, α k * (z k i - y k i)| := by
          dsimp [zStar]; rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : Fin m, |α k * (z k i - y k i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, α k * (ε / 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hα0 k), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hzdist k i) (hα0 k)
      _ = ε / 2 := by rw [← Finset.sum_mul, hα1, one_mul]
  calc |zStar i - xStar i|
      = |(zStar i - ∑ k : Fin m, α k * y k i) + ((∑ k : Fin m, α k * y k i) - xStar i)| := by
        ring_nf
    _ ≤ |zStar i - ∑ k : Fin m, α k * y k i| + |(∑ k : Fin m, α k * y k i) - xStar i| :=
        abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hdiff (hfix i)
    _ = ε := by ring

end KakutaniCube

/-! ## §3 Set-Valued Arrow–Debreu / Gale–Nikaido–Debreu over `ℚ` -/

section SetValuedGND

/-- **SET-VALUED ARROW–DEBREU / GALE–NIKAIDO–DEBREU OVER `ℚ`
(`set_valued_gale_nikaido_debreu_rat`)**:
Upgrades `Foundations.gale_nikaido_debreu_rat` from single-valued Lipschitz excess demand to an
**arbitrary set-valued bounded excess-demand correspondence** `Z : Δ^d → Set (ℚ^{d+1})` satisfying
Walras' Law (`∀ p ∈ Δ^d, ∀ z ∈ Z p, ∑ j, p j * z j ≤ 0`)!
For ANY `δ > 0` and `ε > 0`, there exist a rational clearing price `p* ∈ Δ^d` and a finite convex
combination `(α_k, p_k, z_k)` (`z_k ∈ Z p_k`, `‖p_k - p*‖_∞ ≤ δ`) such that **every good `j`
clears approximately: `∑_k α_k * z_k j ≤ ε`**! -/
theorem set_valued_gale_nikaido_debreu_rat (d : ℕ)
    (Z : (Fin (d + 1) → ℚ) → Set (Fin (d + 1) → ℚ))
    (B : ℚ) (_hB : 0 ≤ B)
    (hZ_ne : ∀ p, InSimplex p → ∃ z ∈ Z p, ∀ j, |z j| ≤ B)
    (hwalras : ∀ p, InSimplex p → ∀ z ∈ Z p, ∑ j : Fin (d + 1), p j * z j ≤ 0)
    {δ ε : ℚ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (pStar : Fin (d + 1) → ℚ) (m : ℕ) (α : Fin m → ℚ)
      (p z : Fin m → Fin (d + 1) → ℚ),
      InSimplex pStar ∧
      (∀ k, 0 ≤ α k) ∧
      (∑ k : Fin m, α k = 1) ∧
      (∀ k, InSimplex (p k) ∧ (∀ j, |p k j - pStar j| ≤ δ) ∧ z k ∈ Z (p k)) ∧
      (∀ j, ∑ k : Fin m, α k * z k j ≤ ε) := by
  -- Apply `approx_kakutani_cube_rat` to the joint Gale–Nikaido–Debreu correspondence
  -- `(p, z) ↦ (argmax_{q ∈ Δ^d} ⟨q, z⟩, Z(p))` encoded on `[0, 1]^{2(d+1)}`.
  let B' : ℚ := max 1 B
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have hBB' : B ≤ B' := le_max_right 1 B
  have hZ_B' : ∀ p, InSimplex p → ∃ z ∈ Z p, ∀ j, |z j| ≤ B' := fun p hp => by
    obtain ⟨z, hz, hzb⟩ := hZ_ne p hp
    exact ⟨z, hz, fun j => le_trans (hzb j) hBB'⟩
  -- Encode `(p, z) ∈ Δ^d × [-B', B']^{d+1}` into `[0, 1]^{2*(d+1)}`:
  -- first `d + 1` coords: `p` (retracted to `Δ^d` via `retractSimplex`),
  -- last `d + 1` coords: `u j = (z j + B') / (2 * B') ∈ [0, 1]`.
  let mDim : ℕ := (d + 1) + (d + 1)
  let decP : (Fin mDim → ℚ) → (Fin (d + 1) → ℚ) := fun x =>
    retractSimplex (fun j : Fin (d + 1) => x ⟨j.val, by omega⟩)
  let decZ : (Fin mDim → ℚ) → (Fin (d + 1) → ℚ) := fun x j =>
    2 * B' * x ⟨(d + 1) + j.val, by omega⟩ - B'
  let enc : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ) → (Fin mDim → ℚ) := fun q w i =>
    if h : i.val < d + 1 then q ⟨i.val, h⟩
    else (w ⟨i.val - (d + 1), by omega⟩ + B') / (2 * B')
  -- For any `x ∈ [0, 1]^{2(d+1)}`, pick a maximizer `j*(decZ x)` and any `w ∈ Z (decP x)`:
  let F : (Fin mDim → ℚ) → Set (Fin mDim → ℚ) := fun x =>
    { y | ∃ (jMax : Fin (d + 1)) (w : Fin (d + 1) → ℚ),
        (∀ j, decZ x j ≤ decZ x jMax) ∧
        w ∈ Z (decP x) ∧ (∀ j, |w j| ≤ B') ∧
        y = enc (fun j => if j = jMax then 1 else 0) w }
  have hF_ne : ∀ x, InCube x → ∃ y ∈ F x, InCube y := by
    intro x hx
    obtain ⟨jMax, hjMax⟩ := finMax_exists (decZ x)
    have hP_in : InSimplex (decP x) := by
      have hsub : ∀ j : Fin (d + 1), 0 ≤ x ⟨j.val, by omega⟩ ∧ x ⟨j.val, by omega⟩ ≤ 1 :=
        fun j => hx ⟨j.val, by omega⟩
      exact retractSimplex_isMixed (fun j => (hsub j).1)
    obtain ⟨w, hwZ, hwB⟩ := hZ_B' (decP x) hP_in
    refine ⟨enc (fun j => if j = jMax then 1 else 0) w, ?_, ?_⟩
    · exact ⟨jMax, w, fun j => by rw [← hjMax]; exact le_finMax (decZ x) j, hwZ, hwB, rfl⟩
    · intro i
      dsimp only [enc]
      by_cases h : i.val < d + 1
      · simp only [h, ↓reduceDIte]
        split_ifs <;> norm_num
      · simp only [h, ↓reduceDIte]
        have hb := abs_le.mp (hwB ⟨i.val - (d + 1), by omega⟩)
        exact ⟨div_nonneg (by linarith) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith)⟩
  -- Choose tight tolerances `δ' = ε'` for `approx_kakutani_cube_rat`:
  let C : ℚ := ((d + 1 : ℚ) * (2 + (d + 1 : ℚ)) + 4) * B' + 1
  have hC_pos : 0 < C := by positivity
  let η : ℚ := min (δ / (2 * (2 + (d + 1 : ℚ)))) (ε / (2 * C))
  have hη_pos : 0 < η := lt_min (div_pos hδ (by positivity)) (div_pos hε (by positivity))
  obtain ⟨xStar, m, α, v, y, hxStar, hα0, hα1, hvy, hfix⟩ :=
    approx_kakutani_cube_rat mDim F hF_ne hη_pos hη_pos
  -- Unpack `(jMax k, w k)` from `y k ∈ F (v k)`:
  have hunpack : ∀ k : Fin m, ∃ (jMax : Fin (d + 1)) (w : Fin (d + 1) → ℚ),
      (∀ j, decZ (v k) j ≤ decZ (v k) jMax) ∧
      w ∈ Z (decP (v k)) ∧ (∀ j, |w j| ≤ B') ∧
      y k = enc (fun j => if j = jMax then 1 else 0) w :=
    fun k => (hvy k).2.2.1
  choose jMax w hjMax hwZ hwB hy_eq using hunpack
  -- Set `pStar := ∑ k, α k • e_{jMax k}` (EXACT simplex vector!) and `p k := decP (v k)`!
  let pStar : Fin (d + 1) → ℚ := fun j => ∑ k : Fin m, α k * (if j = jMax k then 1 else 0)
  have hpStar_in : InSimplex pStar := by
    refine ⟨fun j => Finset.sum_nonneg fun k _ =>
      mul_nonneg (hα0 k) (by split_ifs <;> norm_num), ?_⟩
    unfold pStar
    rw [Finset.sum_comm]
    calc ∑ k : Fin m, ∑ j : Fin (d + 1), α k * (if j = jMax k then 1 else 0)
        = ∑ k : Fin m, α k := Finset.sum_congr rfl fun k _ => by simp
      _ = 1 := hα1
  have hpStar_x : ∀ j : Fin (d + 1), |pStar j - xStar ⟨j.val, by omega⟩| ≤ η := fun j => by
    have hf := hfix ⟨j.val, by omega⟩
    have heq : (∑ k : Fin m, α k * y k ⟨j.val, by omega⟩) = pStar j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hy_eq k]
      dsimp only [enc]
      simp [j.isLt]
    rwa [heq] at hf
  have hdecP_close : ∀ k : Fin m, ∀ j : Fin (d + 1),
      |decP (v k) j - pStar j| ≤ (2 + (d + 1 : ℚ)) * (2 * η) := by
    intro k j
    rw [← retractSimplex_eq_self hpStar_in j]
    have hcoord : ∀ i : Fin (d + 1), |v k ⟨i.val, by omega⟩ - pStar i| ≤ 2 * η := fun i => by
      calc |v k ⟨i.val, by omega⟩ - pStar i|
          = |(v k ⟨i.val, by omega⟩ - xStar ⟨i.val, by omega⟩) +
              (xStar ⟨i.val, by omega⟩ - pStar i)| := by ring_nf
        _ ≤ |v k ⟨i.val, by omega⟩ - xStar ⟨i.val, by omega⟩| +
              |xStar ⟨i.val, by omega⟩ - pStar i| := abs_add_le _ _
        _ ≤ η + η := by
            rw [abs_sub_comm (xStar _) (pStar i)]
            exact add_le_add ((hvy k).2.1 ⟨i.val, by omega⟩) (hpStar_x i)
        _ = 2 * η := by ring
    have hlip := retractSimplex_lip (x := fun i : Fin (d + 1) => v k ⟨i.val, by omega⟩)
      (y := pStar) hpStar_in.1 hcoord j
    simpa [Fintype.card_fin] using hlip
  have hdecP_δ : ∀ k : Fin m, ∀ j : Fin (d + 1), |decP (v k) j - pStar j| ≤ δ := by
    intro k j
    have hη_le : η ≤ δ / (2 * (2 + (d + 1 : ℚ))) := min_le_left _ _
    have hden : 0 < 2 * (2 + (d + 1 : ℚ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hη_le hden.le
    rw [mul_div_cancel₀ _ (ne_of_gt hden)] at hmul
    linarith [hdecP_close k j]
  -- Aggregate excess demand `zStar j = ∑ k, α k * w k j`:
  let zStar : Fin (d + 1) → ℚ := fun j => ∑ k : Fin m, α k * w k j
  -- Show `|zStar j - decZ xStar j| ≤ 2 * B' * η`:
  have hzStar_x : ∀ j : Fin (d + 1), |zStar j - decZ xStar j| ≤ 2 * B' * η := by
    intro j
    have hf := hfix ⟨(d + 1) + j.val, by omega⟩
    have heq : (∑ k : Fin m, α k * y k ⟨(d + 1) + j.val, by omega⟩) =
        (zStar j + B') / (2 * B') := by
      have h1 : ∀ k : Fin m, y k ⟨(d + 1) + j.val, by omega⟩ = (w k j + B') / (2 * B') := by
        intro k
        rw [hy_eq k]
        simp only [enc, show ¬ (d + 1) + j.val < d + 1 by omega, ↓reduceDIte]
        have hidx : (⟨(d + 1) + j.val - (d + 1), by omega⟩ : Fin (d + 1)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
      simp only [h1, mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, hα1, one_mul]
      rfl
    rw [heq] at hf
    have hdiff : zStar j - decZ xStar j =
        2 * B' * ((zStar j + B') / (2 * B') - xStar ⟨(d + 1) + j.val, by omega⟩) := by
      dsimp [decZ]; field_simp [ne_of_gt hB'_pos]; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 * B')]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  -- Show `|decZ (v k) j - decZ xStar j| ≤ 2 * B' * η`:
  have hdecZ_close : ∀ k : Fin m, ∀ j : Fin (d + 1),
      |decZ (v k) j - decZ xStar j| ≤ 2 * B' * η := by
    intro k j
    have hsub : decZ (v k) j - decZ xStar j =
        2 * B' * (v k ⟨(d + 1) + j.val, by omega⟩ - xStar ⟨(d + 1) + j.val, by omega⟩) := by
      dsimp [decZ]; ring
    rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 * B')]
    exact mul_le_mul_of_nonneg_left ((hvy k).2.1 ⟨(d + 1) + j.val, by omega⟩) (by positivity)
  -- Upper bound on `∑ i, pStar i * zStar i` from Walras' Law on each `decP (v k)`:
  have hwalras_star : ∑ i : Fin (d + 1), pStar i * zStar i ≤
      (d + 1 : ℚ) * (2 + (d + 1 : ℚ)) * B' * (2 * η) := by
    have hrew : ∑ i : Fin (d + 1), pStar i * zStar i =
        ∑ k : Fin m, α k * ∑ i : Fin (d + 1), pStar i * w k i := by
      dsimp [zStar]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    have hper_k : ∀ k : Fin m,
        ∑ i : Fin (d + 1), pStar i * w k i ≤ (d + 1 : ℚ) * (2 + (d + 1 : ℚ)) * B' * (2 * η) := by
      intro k
      have hp_in : InSimplex (decP (v k)) :=
        retractSimplex_isMixed (fun i => ((hvy k).1 ⟨i.val, by omega⟩).1)
      have hw0 := hwalras (decP (v k)) hp_in (w k) (hwZ k)
      have hdiff : ∑ i : Fin (d + 1), (pStar i - decP (v k) i) * w k i ≤
          (d + 1 : ℚ) * (2 + (d + 1 : ℚ)) * B' * (2 * η) := by
        calc ∑ i : Fin (d + 1), (pStar i - decP (v k) i) * w k i
            ≤ ∑ i : Fin (d + 1), |(pStar i - decP (v k) i) * w k i| :=
              Finset.sum_le_sum fun i _ => le_abs_self _
          _ ≤ ∑ _i : Fin (d + 1), ((2 + (d + 1 : ℚ)) * (2 * η) * B') := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul (hdecP_close k i) (hwB k i) (abs_nonneg _) (by positivity)
          _ = (d + 1 : ℚ) * (2 + (d + 1 : ℚ)) * B' * (2 * η) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]; ring
      have hsplit : ∑ i : Fin (d + 1), pStar i * w k i =
          (∑ i : Fin (d + 1), decP (v k) i * w k i) +
          ∑ i : Fin (d + 1), (pStar i - decP (v k) i) * w k i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    calc ∑ k : Fin m, α k * ∑ i : Fin (d + 1), pStar i * w k i
        ≤ ∑ k : Fin m, α k * ((d + 1 : ℚ) * (2 + (d + 1 : ℚ)) * B' * (2 * η)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hper_k k) (hα0 k)
      _ = (d + 1 : ℚ) * (2 + (d + 1 : ℚ)) * B' * (2 * η) := by
          rw [← Finset.sum_mul, hα1, one_mul]
  -- Lower bound on `∑ i, pStar i * zStar i` from price-maximizer `jMax k`:
  have hmax_le : ∀ j : Fin (d + 1),
      zStar j ≤ (∑ i : Fin (d + 1), pStar i * zStar i) + 4 * B' * (2 * η) := by
    intro j
    have hper_k : ∀ k : Fin m, zStar j ≤ zStar (jMax k) + 4 * B' * (2 * η) := by
      intro k
      have h1 := (abs_le.mp (hzStar_x j)).2
      have h2 := (abs_le.mp (hzStar_x (jMax k))).1
      have h3 := (abs_le.mp (hdecZ_close k j)).1
      have h4 := (abs_le.mp (hdecZ_close k (jMax k))).2
      have h5 := hjMax k j
      linarith
    have havg : zStar j ≤ (∑ k : Fin m, α k * zStar (jMax k)) + 4 * B' * (2 * η) := by
      calc zStar j = ∑ k : Fin m, α k * zStar j := by rw [← Finset.sum_mul, hα1, one_mul]
        _ ≤ ∑ k : Fin m, α k * (zStar (jMax k) + 4 * B' * (2 * η)) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hper_k k) (hα0 k)
        _ = (∑ k : Fin m, α k * zStar (jMax k)) + 4 * B' * (2 * η) := by
            simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hα1, one_mul]
    have hpz_eq : ∑ i : Fin (d + 1), pStar i * zStar i = ∑ k : Fin m, α k * zStar (jMax k) := by
      dsimp [pStar]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    linarith
  refine ⟨pStar, m, α, fun k => decP (v k), w, hpStar_in, hα0, hα1, ?_, ?_⟩
  · intro k
    exact ⟨retractSimplex_isMixed (fun i => ((hvy k).1 ⟨i.val, by omega⟩).1),
      hdecP_δ k, hwZ k⟩
  · intro j
    have hη_ε : 2 * C * η ≤ ε := by
      have hle : η ≤ ε / (2 * C) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℚ) ≤ 2 * C)
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul
    have hcomb : zStar j ≤ ((d + 1 : ℚ) * (2 + (d + 1 : ℚ)) + 4) * B' * (2 * η) := by
      linarith [hmax_le j, hwalras_star]
    have hC_ge : ((d + 1 : ℚ) * (2 + (d + 1 : ℚ)) + 4) * B' * (2 * η) ≤ 2 * C * η := by
      dsimp [C]; nlinarith
    exact le_trans hcomb (le_trans hC_ge hη_ε)

end SetValuedGND

/-! ## §4 Debreu's Generalized Nash Equilibrium over `ℚ` (Coupled Feasible Sets) -/

section GeneralizedNash

/-- **Constructive `ℝ`-Free `ε`-Argmax Existence over `ℚ` (`exists_eps_argmax_rat`)**:
Over `ℚ`, a nonempty bounded set `S` need not attain its exact supremum, yet for EVERY `η > 0`
it ALWAYS contains an `η`-maximizer `x* ∈ S` (`∀ x ∈ S, f x ≤ f x* + η`) — zero compactness or
Dedekind completeness needed! -/
theorem exists_eps_argmax_rat {α : Type*} {S : Set α} (hS : S.Nonempty)
    (f : α → ℚ) {M : ℚ} (hM : ∀ x ∈ S, f x ≤ M) {η : ℚ} (hη : 0 < η) :
    ∃ xStar ∈ S, ∀ x ∈ S, f x ≤ f xStar + η := by
  by_contra hnot
  push Not at hnot
  rcases hS with ⟨x₀, hx₀⟩
  have hstep : ∀ n : ℕ, ∃ x ∈ S, f x₀ + (n : ℚ) * η ≤ f x := by
    intro n
    induction n with
    | zero => exact ⟨x₀, hx₀, by simp⟩
    | succ n ih =>
      rcases ih with ⟨x, hxS, hfx⟩
      obtain ⟨x', hx'S, hgt⟩ := hnot x hxS
      refine ⟨x', hx'S, ?_⟩
      push_cast; linarith
  obtain ⟨m, hm⟩ := Archimedean.arch (max (M - f x₀) 0 + 1) hη
  obtain ⟨x, hxS, hfx⟩ := hstep m
  have hm' : max (M - f x₀) 0 + 1 ≤ (m : ℚ) * η := by simpa [nsmul_eq_mul] using hm
  linarith [hM x hxS, le_max_left (M - f x₀) 0]

/-- **DEBREU'S GENERALIZED NASH EQUILIBRIUM OVER `ℚ` (`approx_generalized_nash_rat`)**:
In a 2-player finite game `G : BimatrixGame A B` where each player's feasible mixed-strategy set
`X₁(σ₂) ⊆ Δ_A` and `X₂(σ₁) ⊆ Δ_B` depends on the opponent's mixed strategy (nonempty, convex,
and uniformly Hausdorff-continuous in `L∞`), for EVERY `ε > 0` there exists a rational
**`ε`-feasible, `ε`-optimal Generalized Nash Equilibrium** `(σ₁*, σ₂*)`:
* `σ₁*` is within `ε` of `X₁ σ₂*` and `σ₂*` is within `ε` of `X₂ σ₁*` (the sharpest possible
  feasibility over `ℚ`, since `X₁(σ₂) = {σ₂}, X₂(σ₁) = {g(σ₁)}` can force an irrational fixed pt),
* neither player can gain more than `ε` by deviating anywhere in their feasible set! -/
theorem approx_generalized_nash_rat {A B : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : BimatrixGame A B)
    (X₁ : (B → ℚ) → Set (A → ℚ)) (X₂ : (A → ℚ) → Set (B → ℚ))
    (hX₁_ne : ∀ σ₂, IsMixed σ₂ → ∃ σ₁ ∈ X₁ σ₂, IsMixed σ₁)
    (hX₂_ne : ∀ σ₁, IsMixed σ₁ → ∃ σ₂ ∈ X₂ σ₁, IsMixed σ₂)
    (hX₁_sub : ∀ σ₂, IsMixed σ₂ → ∀ σ₁ ∈ X₁ σ₂, IsMixed σ₁)
    (hX₂_sub : ∀ σ₁, IsMixed σ₁ → ∀ σ₂ ∈ X₂ σ₁, IsMixed σ₂)
    (hX₁_conv : ∀ σ₂, IsMixed σ₂ → ∀ (m : ℕ) (α : Fin m → ℚ) (z : Fin m → A → ℚ),
      (∀ k, 0 ≤ α k) → (∑ k, α k = 1) → (∀ k, z k ∈ X₁ σ₂) →
      (fun a => ∑ k, α k * z k a) ∈ X₁ σ₂)
    (hX₂_conv : ∀ σ₁, IsMixed σ₁ → ∀ (m : ℕ) (α : Fin m → ℚ) (z : Fin m → B → ℚ),
      (∀ k, 0 ≤ α k) → (∑ k, α k = 1) → (∀ k, z k ∈ X₂ σ₁) →
      (fun b => ∑ k, α k * z k b) ∈ X₂ σ₁)
    (hX₁_cont : ∀ r > 0, ∃ δ > 0, ∀ σ₂ σ₂', IsMixed σ₂ → IsMixed σ₂' →
      (∀ b, |σ₂' b - σ₂ b| ≤ δ) →
      (∀ τ₁ ∈ X₁ σ₂', ∃ τ₁' ∈ X₁ σ₂, ∀ a, |τ₁ a - τ₁' a| ≤ r) ∧
      (∀ τ₁ ∈ X₁ σ₂, ∃ τ₁' ∈ X₁ σ₂', ∀ a, |τ₁ a - τ₁' a| ≤ r))
    (hX₂_cont : ∀ r > 0, ∃ δ > 0, ∀ σ₁ σ₁', IsMixed σ₁ → IsMixed σ₁' →
      (∀ a, |σ₁' a - σ₁ a| ≤ δ) →
      (∀ τ₂ ∈ X₂ σ₁', ∃ τ₂' ∈ X₂ σ₁, ∀ b, |τ₂ b - τ₂' b| ≤ r) ∧
      (∀ τ₂ ∈ X₂ σ₁, ∃ τ₂' ∈ X₂ σ₁', ∀ b, |τ₂ b - τ₂' b| ≤ r))
    {ε : ℚ} (hε : 0 < ε) :
    ∃ (σ₁Star : A → ℚ) (σ₂Star : B → ℚ),
      IsMixed σ₁Star ∧ IsMixed σ₂Star ∧
      (∃ σ₁' ∈ X₁ σ₂Star, ∀ a, |σ₁Star a - σ₁' a| ≤ ε) ∧
      (∃ σ₂' ∈ X₂ σ₁Star, ∀ b, |σ₂Star b - σ₂' b| ≤ ε) ∧
      (∀ τ₁ ∈ X₁ σ₂Star, eu₁ G τ₁ σ₂Star ≤ eu₁ G σ₁Star σ₂Star + ε) ∧
      (∀ τ₂ ∈ X₂ σ₁Star, eu₂ G σ₁Star τ₂ ≤ eu₂ G σ₁Star σ₂Star + ε) := by
  let eA := Fintype.equivFin A
  let eB := Fintype.equivFin B
  let nA := Fintype.card A
  let nB := Fintype.card B
  let M : ℚ := payoffBound G
  have hM : 1 ≤ M := one_le_payoffBound G
  have hM_pos : 0 < M := by linarith
  have hnA_pos : (0 : ℚ) < (nA : ℚ) := by exact_mod_cast Fintype.card_pos (α := A)
  have hnB_pos : (0 : ℚ) < (nB : ℚ) := by exact_mod_cast Fintype.card_pos (α := B)
  -- Bilinear payoff Lipschitz lemma:
  have heu₁_lip : ∀ (σ₁ σ₁' : A → ℚ) (σ₂ σ₂' : B → ℚ) {r₁ r₂ : ℚ},
      IsMixed σ₁ → IsMixed σ₂' →
      (∀ a, |σ₁ a - σ₁' a| ≤ r₁) → (∀ b, |σ₂ b - σ₂' b| ≤ r₂) →
      |eu₁ G σ₁ σ₂ - eu₁ G σ₁' σ₂'| ≤ M * ((nA : ℚ) * r₁ + (nB : ℚ) * r₂) := by
    intro σ₁ σ₁' σ₂ σ₂' r₁ r₂ hσ₁ hσ₂' hr₁ hr₂
    have hsplit : eu₁ G σ₁ σ₂ - eu₁ G σ₁' σ₂' =
        (∑ a : A, σ₁ a * ∑ b : B, (σ₂ b - σ₂' b) * G.u₁ a b) +
        (∑ a : A, (σ₁ a - σ₁' a) * ∑ b : B, σ₂' b * G.u₁ a b) := by
      unfold eu₁ eu₁Pure
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit]
    have hB1 : |∑ a : A, σ₁ a * ∑ b : B, (σ₂ b - σ₂' b) * G.u₁ a b| ≤ M * ((nB : ℚ) * r₂) := by
      calc |∑ a : A, σ₁ a * ∑ b : B, (σ₂ b - σ₂' b) * G.u₁ a b|
          ≤ ∑ a : A, |σ₁ a * ∑ b : B, (σ₂ b - σ₂' b) * G.u₁ a b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : A, σ₁ a * (M * ((nB : ℚ) * r₂)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (hσ₁.1 a)]
            refine mul_le_mul_of_nonneg_left ?_ (hσ₁.1 a)
            calc |∑ b : B, (σ₂ b - σ₂' b) * G.u₁ a b|
                ≤ ∑ b : B, |(σ₂ b - σ₂' b) * G.u₁ a b| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : B, (r₂ * M) := by
                  refine Finset.sum_le_sum fun b _ => ?_
                  rw [abs_mul]
                  exact mul_le_mul (hr₂ b) (abs_u₁_le_payoffBound G a b) (abs_nonneg _)
                    (le_trans (abs_nonneg _) (hr₂ b))
              _ = M * ((nB : ℚ) * r₂) := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nB]; ring
        _ = M * ((nB : ℚ) * r₂) := by rw [← Finset.sum_mul, hσ₁.2, one_mul]
    have hB2 : |∑ a : A, (σ₁ a - σ₁' a) * ∑ b : B, σ₂' b * G.u₁ a b| ≤ M * ((nA : ℚ) * r₁) := by
      calc |∑ a : A, (σ₁ a - σ₁' a) * ∑ b : B, σ₂' b * G.u₁ a b|
          ≤ ∑ a : A, |(σ₁ a - σ₁' a) * ∑ b : B, σ₂' b * G.u₁ a b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : A, (r₁ * M) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hr₁ a) (abs_eu₁Pure_le G a hσ₂') (abs_nonneg _)
              (le_trans (abs_nonneg _) (hr₁ a))
        _ = M * ((nA : ℚ) * r₁) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nA]; ring
    linarith [abs_add_le (∑ a : A, σ₁ a * ∑ b : B, (σ₂ b - σ₂' b) * G.u₁ a b)
      (∑ a : A, (σ₁ a - σ₁' a) * ∑ b : B, σ₂' b * G.u₁ a b)]
  have heu₂_lip : ∀ (σ₁ σ₁' : A → ℚ) (σ₂ σ₂' : B → ℚ) {r₁ r₂ : ℚ},
      IsMixed σ₁' → IsMixed σ₂ →
      (∀ a, |σ₁ a - σ₁' a| ≤ r₁) → (∀ b, |σ₂ b - σ₂' b| ≤ r₂) →
      |eu₂ G σ₁ σ₂ - eu₂ G σ₁' σ₂'| ≤ M * ((nA : ℚ) * r₁ + (nB : ℚ) * r₂) := by
    intro σ₁ σ₁' σ₂ σ₂' r₁ r₂ hσ₁' hσ₂ hr₁ hr₂
    have hsplit : eu₂ G σ₁ σ₂ - eu₂ G σ₁' σ₂' =
        (∑ b : B, σ₂ b * ∑ a : A, (σ₁ a - σ₁' a) * G.u₂ a b) +
        (∑ b : B, (σ₂ b - σ₂' b) * ∑ a : A, σ₁' a * G.u₂ a b) := by
      unfold eu₂ eu₂Pure
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit]
    have hB1 : |∑ b : B, σ₂ b * ∑ a : A, (σ₁ a - σ₁' a) * G.u₂ a b| ≤ M * ((nA : ℚ) * r₁) := by
      calc |∑ b : B, σ₂ b * ∑ a : A, (σ₁ a - σ₁' a) * G.u₂ a b|
          ≤ ∑ b : B, |σ₂ b * ∑ a : A, (σ₁ a - σ₁' a) * G.u₂ a b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b : B, σ₂ b * (M * ((nA : ℚ) * r₁)) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_of_nonneg (hσ₂.1 b)]
            refine mul_le_mul_of_nonneg_left ?_ (hσ₂.1 b)
            calc |∑ a : A, (σ₁ a - σ₁' a) * G.u₂ a b|
                ≤ ∑ a : A, |(σ₁ a - σ₁' a) * G.u₂ a b| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _a : A, (r₁ * M) := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  rw [abs_mul]
                  exact mul_le_mul (hr₁ a) (abs_u₂_le_payoffBound G a b) (abs_nonneg _)
                    (le_trans (abs_nonneg _) (hr₁ a))
              _ = M * ((nA : ℚ) * r₁) := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nA]; ring
        _ = M * ((nA : ℚ) * r₁) := by rw [← Finset.sum_mul, hσ₂.2, one_mul]
    have hB2 : |∑ b : B, (σ₂ b - σ₂' b) * ∑ a : A, σ₁' a * G.u₂ a b| ≤ M * ((nB : ℚ) * r₂) := by
      calc |∑ b : B, (σ₂ b - σ₂' b) * ∑ a : A, σ₁' a * G.u₂ a b|
          ≤ ∑ b : B, |(σ₂ b - σ₂' b) * ∑ a : A, σ₁' a * G.u₂ a b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : B, (r₂ * M) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hr₂ b) (abs_eu₂Pure_le G hσ₁' b) (abs_nonneg _)
              (le_trans (abs_nonneg _) (hr₂ b))
        _ = M * ((nB : ℚ) * r₂) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nB]; ring
    linarith [abs_add_le (∑ b : B, σ₂ b * ∑ a : A, (σ₁ a - σ₁' a) * G.u₂ a b)
      (∑ b : B, (σ₂ b - σ₂' b) * ∑ a : A, σ₁' a * G.u₂ a b)]
  -- Choose precision parameters (`r ≤ ε` and `C * r ≤ ε / 12`):
  let C : ℚ := M * ((nA : ℚ) + (nB : ℚ)) + 1
  have hC_pos : 0 < C := by positivity
  let r : ℚ := min ε (ε / (12 * C))
  have hr_pos : 0 < r := lt_min hε (div_pos hε (by positivity))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hX₁_cont r hr_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hX₂_cont r hr_pos
  let δ_ret : ℚ := min (min δ₁ δ₂) r
  have hδret_pos : 0 < δ_ret := lt_min (lt_min hδ₁_pos hδ₂_pos) hr_pos
  let lipR : ℚ := max (2 + (nA : ℚ)) (2 + (nB : ℚ))
  have hlipR_pos : 0 < lipR := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let η : ℚ := δ_ret / (2 * lipR)
  have hη_pos : 0 < η := div_pos hδret_pos (by positivity)
  -- Product cube `[0, 1]^{nA + nB}` encoding `(σ₁, σ₂)`:
  let d := nA + nB
  let dec₁ : (Fin d → ℚ) → (A → ℚ) := fun x =>
    retractSimplex (fun a : A => x ⟨(eA a).val, by omega⟩)
  let dec₂ : (Fin d → ℚ) → (B → ℚ) := fun x =>
    retractSimplex (fun b : B => x ⟨nA + (eB b).val, by omega⟩)
  let enc : (A → ℚ) → (B → ℚ) → (Fin d → ℚ) := fun σ₁ σ₂ i =>
    if h : i.val < nA then σ₁ (eA.symm ⟨i.val, h⟩)
    else σ₂ (eB.symm ⟨i.val - nA, by omega⟩)
  -- `(ε / 6)`-Best-Response correspondence inside `X₁(dec₂ x) × X₂(dec₁ x)`:
  let F : (Fin d → ℚ) → Set (Fin d → ℚ) := fun x =>
    { y | ∃ (τ₁ : A → ℚ) (τ₂ : B → ℚ),
        τ₁ ∈ X₁ (dec₂ x) ∧ (∀ s₁ ∈ X₁ (dec₂ x), eu₁ G s₁ (dec₂ x) ≤ eu₁ G τ₁ (dec₂ x) + ε / 6) ∧
        τ₂ ∈ X₂ (dec₁ x) ∧ (∀ s₂ ∈ X₂ (dec₁ x), eu₂ G (dec₁ x) s₂ ≤ eu₂ G (dec₁ x) τ₂ + ε / 6) ∧
        y = enc τ₁ τ₂ }
  have hF_ne : ∀ x, InCube x → ∃ y ∈ F x, InCube y := by
    intro x hx
    have h1_mix : IsMixed (dec₁ x) :=
      retractSimplex_isMixed (fun a => (hx ⟨(eA a).val, by omega⟩).1)
    have h2_mix : IsMixed (dec₂ x) :=
      retractSimplex_isMixed (fun b => (hx ⟨nA + (eB b).val, by omega⟩).1)
    obtain ⟨σ₁₀, hσ₁₀, _⟩ := hX₁_ne (dec₂ x) h2_mix
    obtain ⟨σ₂₀, hσ₂₀, _⟩ := hX₂_ne (dec₁ x) h1_mix
    obtain ⟨τ₁, hτ₁, hτ₁_br⟩ := exists_eps_argmax_rat ⟨σ₁₀, hσ₁₀⟩
      (fun s₁ => eu₁ G s₁ (dec₂ x))
      (fun s₁ hs₁ => (abs_le.mp (abs_eu₁_le G (hX₁_sub _ h2_mix s₁ hs₁) h2_mix)).2)
      (by linarith : (0 : ℚ) < ε / 6)
    obtain ⟨τ₂, hτ₂, hτ₂_br⟩ := exists_eps_argmax_rat ⟨σ₂₀, hσ₂₀⟩
      (fun s₂ => eu₂ G (dec₁ x) s₂)
      (fun s₂ hs₂ => (abs_le.mp (abs_eu₂_le G h1_mix (hX₂_sub _ h1_mix s₂ hs₂))).2)
      (by linarith : (0 : ℚ) < ε / 6)
    refine ⟨enc τ₁ τ₂, ⟨τ₁, τ₂, hτ₁, hτ₁_br, hτ₂, hτ₂_br, rfl⟩, ?_⟩
    have hτ₁m := hX₁_sub _ h2_mix τ₁ hτ₁
    have hτ₂m := hX₂_sub _ h1_mix τ₂ hτ₂
    intro i; unfold enc; split_ifs with h
    · exact ⟨hτ₁m.1 _, hτ₁m.le_one _⟩
    · exact ⟨hτ₂m.1 _, hτ₂m.le_one _⟩
  -- Run `approx_kakutani_cube_rat` on `F` with `(δ := η, ε := η)`!
  obtain ⟨xStar, m, α, v, y, hxStar, hα0, hα1, hvy, hfix⟩ :=
    approx_kakutani_cube_rat d F hF_ne hη_pos hη_pos
  have hunpack : ∀ k : Fin m, ∃ (τ₁ : A → ℚ) (τ₂ : B → ℚ),
      τ₁ ∈ X₁ (dec₂ (v k)) ∧
      (∀ s₁ ∈ X₁ (dec₂ (v k)), eu₁ G s₁ (dec₂ (v k)) ≤ eu₁ G τ₁ (dec₂ (v k)) + ε / 6) ∧
      τ₂ ∈ X₂ (dec₁ (v k)) ∧
      (∀ s₂ ∈ X₂ (dec₁ (v k)), eu₂ G (dec₁ (v k)) s₂ ≤ eu₂ G (dec₁ (v k)) τ₂ + ε / 6) ∧
      y k = enc τ₁ τ₂ := fun k => (hvy k).2.2.1
  choose τ₁ τ₂ hτ₁X hτ₁BR hτ₂X hτ₂BR hy_eq using hunpack
  -- Average `σ̄₁ = ∑ α_k τ₁ k` and `σ̄₂ = ∑ α_k τ₂ k` (exact mixed strategies!):
  let σbar₁ : A → ℚ := fun a => ∑ k : Fin m, α k * τ₁ k a
  let σbar₂ : B → ℚ := fun b => ∑ k : Fin m, α k * τ₂ k b
  have hτ₁_mix : ∀ k, IsMixed (τ₁ k) := fun k =>
    hX₁_sub _ (retractSimplex_isMixed
      (fun b => ((hvy k).1 ⟨nA + (eB b).val, by omega⟩).1)) _ (hτ₁X k)
  have hτ₂_mix : ∀ k, IsMixed (τ₂ k) := fun k =>
    hX₂_sub _ (retractSimplex_isMixed
      (fun a => ((hvy k).1 ⟨(eA a).val, by omega⟩).1)) _ (hτ₂X k)
  have hσbar₁_mix : IsMixed σbar₁ := by
    refine ⟨fun a => Finset.sum_nonneg fun k _ => mul_nonneg (hα0 k) ((hτ₁_mix k).1 a), ?_⟩
    dsimp [σbar₁]; rw [Finset.sum_comm]
    calc ∑ k : Fin m, ∑ a : A, α k * τ₁ k a
        = ∑ k : Fin m, α k * ∑ a : A, τ₁ k a :=
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ = 1 := by simp_rw [fun k => (hτ₁_mix k).2, mul_one]; exact hα1
  have hσbar₂_mix : IsMixed σbar₂ := by
    refine ⟨fun b => Finset.sum_nonneg fun k _ => mul_nonneg (hα0 k) ((hτ₂_mix k).1 b), ?_⟩
    dsimp [σbar₂]; rw [Finset.sum_comm]
    calc ∑ k : Fin m, ∑ b : B, α k * τ₂ k b
        = ∑ k : Fin m, α k * ∑ b : B, τ₂ k b :=
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ = 1 := by simp_rw [fun k => (hτ₂_mix k).2, mul_one]; exact hα1
  -- Show `dec₁ (v k)` is within `δ_ret` of `σbar₁` and `dec₂ (v k)` is within `δ_ret` of `σbar₂`!
  have hdec₁_close : ∀ k : Fin m, ∀ a : A, |dec₁ (v k) a - σbar₁ a| ≤ δ_ret := by
    intro k a
    rw [← retractSimplex_eq_self hσbar₁_mix a]
    have hcoord : ∀ a' : A, |v k ⟨(eA a').val, by omega⟩ - σbar₁ a'| ≤ 2 * η := fun a' => by
      have hf := hfix ⟨(eA a').val, by omega⟩
      have heq : (∑ j : Fin m, α j * y j ⟨(eA a').val, by omega⟩) = σbar₁ a' := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy_eq j]
        dsimp only [enc]
        have hlt : (eA a').val < nA := (eA a').isLt
        simp only [hlt, ↓reduceDIte]
        have hidx : (⟨(eA a').val, hlt⟩ : Fin nA) = eA a' := rfl
        rw [hidx, Equiv.symm_apply_apply]
      rw [heq] at hf
      calc |v k ⟨(eA a').val, by omega⟩ - σbar₁ a'|
          = |(v k ⟨(eA a').val, by omega⟩ - xStar ⟨(eA a').val, by omega⟩) +
              (xStar ⟨(eA a').val, by omega⟩ - σbar₁ a')| := by ring_nf
        _ ≤ η + η := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_sub_comm (xStar _) (σbar₁ a')]
            exact add_le_add ((hvy k).2.1 ⟨(eA a').val, by omega⟩) hf
        _ = 2 * η := by ring
    have hlip := retractSimplex_lip hσbar₁_mix.1 hcoord a
    have hle1 : (2 + (nA : ℚ)) ≤ lipR := le_max_left _ _
    have h2 : lipR * (2 * η) = δ_ret := by dsimp [η]; field_simp [ne_of_gt hlipR_pos]
    nlinarith
  have hdec₂_close : ∀ k : Fin m, ∀ b : B, |dec₂ (v k) b - σbar₂ b| ≤ δ_ret := by
    intro k b
    rw [← retractSimplex_eq_self hσbar₂_mix b]
    have hcoord : ∀ b' : B, |v k ⟨nA + (eB b').val, by omega⟩ - σbar₂ b'| ≤ 2 * η := fun b' => by
      have hf := hfix ⟨nA + (eB b').val, by omega⟩
      have heq : (∑ j : Fin m, α j * y j ⟨nA + (eB b').val, by omega⟩) = σbar₂ b' := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy_eq j]
        dsimp only [enc]
        simp only [show ¬ nA + (eB b').val < nA by omega, ↓reduceDIte]
        have hidx : (⟨nA + (eB b').val - nA, by omega⟩ : Fin nB) = eB b' :=
          Fin.ext (by dsimp; omega)
        rw [hidx, Equiv.symm_apply_apply]
      rw [heq] at hf
      calc |v k ⟨nA + (eB b').val, by omega⟩ - σbar₂ b'|
          = |(v k ⟨nA + (eB b').val, by omega⟩ - xStar ⟨nA + (eB b').val, by omega⟩) +
              (xStar ⟨nA + (eB b').val, by omega⟩ - σbar₂ b')| := by ring_nf
        _ ≤ η + η := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_sub_comm (xStar _) (σbar₂ b')]
            exact add_le_add ((hvy k).2.1 ⟨nA + (eB b').val, by omega⟩) hf
        _ = 2 * η := by ring
    have hlip := retractSimplex_lip hσbar₂_mix.1 hcoord b
    have hle1 : (2 + (nB : ℚ)) ≤ lipR := le_max_right _ _
    have h2 : lipR * (2 * η) = δ_ret := by dsimp [η]; field_simp [ne_of_gt hlipR_pos]
    nlinarith
  -- Show `(σbar₁, σbar₂)` is `r`-feasible (`≤ ε`) AND `ε`-optimal for BOTH players!
  have hr_ε : r ≤ ε := min_le_left _ _
  have hCr_le : M * ((nA : ℚ) + (nB : ℚ)) * r ≤ ε / 12 := by
    have h1 : r ≤ ε / (12 * C) := min_le_right _ _
    have h2 : 12 * C * r ≤ ε := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ 12 * C)
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul
    dsimp [C] at h2
    nlinarith
  have hδret_r : δ_ret ≤ r := min_le_right _ _
  have hδret_δ₁ : δ_ret ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδret_δ₂ : δ_ret ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hdec₁_mix : ∀ k, IsMixed (dec₁ (v k)) := fun k =>
    retractSimplex_isMixed (fun a => ((hvy k).1 ⟨(eA a).val, by omega⟩).1)
  have hdec₂_mix : ∀ k, IsMixed (dec₂ (v k)) := fun k =>
    retractSimplex_isMixed (fun b => ((hvy k).1 ⟨nA + (eB b).val, by omega⟩).1)
  refine ⟨σbar₁, σbar₂, hσbar₁_mix, hσbar₂_mix, ?_, ?_, ?_, ?_⟩
  · -- Player 1 `ε`-feasibility: project each `τ₁ k ∈ X₁ (dec₂ (v k))` onto `X₁ σbar₂` and average!
    have hproj : ∀ k : Fin m, ∃ τ₁' ∈ X₁ σbar₂, ∀ a, |τ₁ k a - τ₁' a| ≤ r := fun k =>
      (hδ₁ σbar₂ (dec₂ (v k)) hσbar₂_mix (hdec₂_mix k)
        (fun b => le_trans (hdec₂_close k b) hδret_δ₁)).1 (τ₁ k) (hτ₁X k)
    choose τ₁' hτ₁'X hτ₁'d using hproj
    refine ⟨fun a => ∑ k : Fin m, α k * τ₁' k a, hX₁_conv σbar₂ hσbar₂_mix m α τ₁' hα0 hα1 hτ₁'X,
      fun a => ?_⟩
    calc |σbar₁ a - ∑ k : Fin m, α k * τ₁' k a|
        = |∑ k : Fin m, α k * (τ₁ k a - τ₁' k a)| := by
          dsimp [σbar₁]; rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : Fin m, |α k * (τ₁ k a - τ₁' k a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, α k * r := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hα0 k)]
          exact mul_le_mul_of_nonneg_left (hτ₁'d k a) (hα0 k)
      _ = r := by rw [← Finset.sum_mul, hα1, one_mul]
      _ ≤ ε := hr_ε
  · -- Player 2 `ε`-feasibility: project each `τ₂ k ∈ X₂ (dec₁ (v k))` onto `X₂ σbar₁` and average!
    have hproj : ∀ k : Fin m, ∃ τ₂' ∈ X₂ σbar₁, ∀ b, |τ₂ k b - τ₂' b| ≤ r := fun k =>
      (hδ₂ σbar₁ (dec₁ (v k)) hσbar₁_mix (hdec₁_mix k)
        (fun a => le_trans (hdec₁_close k a) hδret_δ₂)).1 (τ₂ k) (hτ₂X k)
    choose τ₂' hτ₂'X hτ₂'d using hproj
    refine ⟨fun b => ∑ k : Fin m, α k * τ₂' k b, hX₂_conv σbar₁ hσbar₁_mix m α τ₂' hα0 hα1 hτ₂'X,
      fun b => ?_⟩
    calc |σbar₂ b - ∑ k : Fin m, α k * τ₂' k b|
        = |∑ k : Fin m, α k * (τ₂ k b - τ₂' k b)| := by
          dsimp [σbar₂]; rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : Fin m, |α k * (τ₂ k b - τ₂' k b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, α k * r := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hα0 k)]
          exact mul_le_mul_of_nonneg_left (hτ₂'d k b) (hα0 k)
      _ = r := by rw [← Finset.sum_mul, hα1, one_mul]
      _ ≤ ε := hr_ε
  · -- Player 1 `ε`-optimality:
    intro s₁ hs₁
    have hs₁_mix : IsMixed s₁ := hX₁_sub σbar₂ hσbar₂_mix s₁ hs₁
    have hper_k : ∀ k : Fin m, eu₁ G s₁ σbar₂ ≤ eu₁ G (τ₁ k) σbar₂ + ε := by
      intro k
      obtain ⟨s₁', hs₁'X, hs₁'d⟩ := (hδ₁ σbar₂ (dec₂ (v k)) hσbar₂_mix (hdec₂_mix k)
        (fun b => le_trans (hdec₂_close k b) hδret_δ₁)).2 s₁ hs₁
      have hbr := hτ₁BR k s₁' hs₁'X
      have h1 := (abs_le.mp (heu₁_lip s₁ s₁' σbar₂ (dec₂ (v k)) hs₁_mix (hdec₂_mix k)
        hs₁'d (fun b => by rw [abs_sub_comm]; exact le_trans (hdec₂_close k b) hδret_r))).2
      have h2 := (abs_le.mp (heu₁_lip (τ₁ k) (τ₁ k) (dec₂ (v k)) σbar₂ (r₁ := r) (r₂ := r)
        (hτ₁_mix k) hσbar₂_mix (fun a => by simp [hr_pos.le])
        (fun b => le_trans (hdec₂_close k b) hδret_r))).2
      nlinarith
    have heu_avg : eu₁ G σbar₁ σbar₂ = ∑ k : Fin m, α k * eu₁ G (τ₁ k) σbar₂ := by
      unfold eu₁ σbar₁
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    rw [heu_avg]
    calc eu₁ G s₁ σbar₂ = ∑ k : Fin m, α k * eu₁ G s₁ σbar₂ := by
          rw [← Finset.sum_mul, hα1, one_mul]
      _ ≤ ∑ k : Fin m, α k * (eu₁ G (τ₁ k) σbar₂ + ε) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hper_k k) (hα0 k)
      _ = (∑ k : Fin m, α k * eu₁ G (τ₁ k) σbar₂) + ε := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hα1, one_mul]
  · -- Player 2 `ε`-optimality:
    intro s₂ hs₂
    have hs₂_mix : IsMixed s₂ := hX₂_sub σbar₁ hσbar₁_mix s₂ hs₂
    have hper_k : ∀ k : Fin m, eu₂ G σbar₁ s₂ ≤ eu₂ G σbar₁ (τ₂ k) + ε := by
      intro k
      obtain ⟨s₂', hs₂'X, hs₂'d⟩ := (hδ₂ σbar₁ (dec₁ (v k)) hσbar₁_mix (hdec₁_mix k)
        (fun a => le_trans (hdec₁_close k a) hδret_δ₂)).2 s₂ hs₂
      have hbr := hτ₂BR k s₂' hs₂'X
      have h1 := (abs_le.mp (heu₂_lip σbar₁ (dec₁ (v k)) s₂ s₂' (hdec₁_mix k) hs₂_mix
        (fun a => by rw [abs_sub_comm]; exact le_trans (hdec₁_close k a) hδret_r) hs₂'d)).2
      have h2 := (abs_le.mp (heu₂_lip (dec₁ (v k)) σbar₁ (τ₂ k) (τ₂ k) (r₁ := r) (r₂ := r)
        hσbar₁_mix (hτ₂_mix k) (fun a => le_trans (hdec₁_close k a) hδret_r)
        (fun b => by simp [hr_pos.le]))).2
      nlinarith
    have heu_avg : eu₂ G σbar₁ σbar₂ = ∑ k : Fin m, α k * eu₂ G σbar₁ (τ₂ k) := by
      unfold eu₂
      dsimp only [σbar₂]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [heu_avg]
    calc eu₂ G σbar₁ s₂ = ∑ k : Fin m, α k * eu₂ G σbar₁ s₂ := by
          rw [← Finset.sum_mul, hα1, one_mul]
      _ ≤ ∑ k : Fin m, α k * (eu₂ G σbar₁ (τ₂ k) + ε) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hper_k k) (hα0 k)
      _ = (∑ k : Fin m, α k * eu₂ G σbar₁ (τ₂ k)) + ε := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hα1, one_mul]

end GeneralizedNash

end Rati.LogicalInduction.Kakutani
