/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The one condition behind geometric rationality

Garrabrant's sequence maximizes a weighted product `∏ u i ^ w i` in many places. Here `i` may be a
person (Nash bargaining), a horse that may win (Kelly betting), or a hypothesis (Thompson sampling).
In every case the best point `u` is marked by one condition, `Balanced`: no available `v` beats it
*on average, in ratio*.

* `balanced_iff_best`: over a convex set this is the same as having the largest weighted product.
* `proportional`: dividing one unit among bets, votes, arms or money gives each its weight.
* `no_team_objects`: no team would do better by taking its share of the time and deciding alone.
* `copies`: whether one person counts as one or as several identical ones makes no difference.
* `units`: how strongly somebody wants things does not count, only what they prefer.
-/

namespace Rati.Bargaining.Geometric

open Finset

variable {ι κ A : Type*} [Fintype ι]

/-- `u` is available and positive, and nothing available is better on average, in ratio to `u`. -/
def Balanced (w : ι → ℝ) (F : Set (ι → ℝ)) (u : ι → ℝ) : Prop :=
  u ∈ F ∧ (∀ i, 0 < u i) ∧ ∀ v ∈ F, ∑ i, w i * (v i / u i) ≤ 1

/-- **One condition.** Over a convex set, `Balanced` marks exactly the points with the largest
weighted sum of logarithms, which is the largest weighted product. -/
theorem balanced_iff_best {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {F : Set (ι → ℝ)} (hF : Convex ℝ F) {u : ι → ℝ} (hu : u ∈ F) (hpos : ∀ i, 0 < u i) :
    Balanced w F u ↔ ∀ v ∈ F, (∀ i, 0 < v i) →
      ∑ i, w i * Real.log (v i) ≤ ∑ i, w i * Real.log (u i) := by
  constructor
  · rintro ⟨-, -, h⟩ v hv hv0
    have : ∑ i, w i * (Real.log (v i) - Real.log (u i)) ≤ ∑ i, w i * (v i / u i - 1) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
        rw [← Real.log_div (hv0 i).ne' (hpos i).ne']
        exact Real.log_le_sub_one_of_pos (div_pos (hv0 i) (hpos i))) (hw i)
    simp only [mul_sub, sum_sub_distrib, mul_one, h1] at this
    linarith [h v hv]
  · refine fun h => ⟨hu, hpos, fun v hv => ?_⟩
    by_contra hlt
    push Not at hlt
    set r : ι → ℝ := fun i => v i / u i - 1 with hr
    set S := ∑ i, w i * r i with hS
    have hSpos : 0 < S := by
      have : S = ∑ i, w i * (v i / u i) - 1 := by
        simp only [hS, hr, mul_sub, sum_sub_distrib, mul_one, h1]
      linarith
    set M := ∑ i, |r i| with hM
    have hM0 : 0 ≤ M := sum_nonneg fun i _ => abs_nonneg _
    set C := ∑ i, w i * r i ^ 2 with hC
    have hC0 : 0 ≤ C := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    set t := min (1 / (2 * (M + 1))) (S / (2 * C + 1)) with ht
    have ht0 : 0 < t := lt_min (by positivity) (by positivity)
    have htM : t * (2 * (M + 1)) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_left _ _
    have htC : t * (2 * C + 1) ≤ S := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have hx : ∀ i, -(1 / 2) ≤ t * r i := fun i => by
      have h1 : |r i| ≤ M := single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _)
        (mem_univ i)
      nlinarith [neg_abs_le (r i), abs_nonneg (r i)]
    have hmem : (fun i => u i * (1 + t * r i)) ∈ F := by
      have := hF hu hv (a := 1 - t) (b := t) (by nlinarith) ht0.le (by ring)
      convert this using 1
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
      field_simp [(hpos i).ne']
      ring
    have hb := h _ hmem fun i => mul_pos (hpos i) (by linarith [hx i])
    have hlog : ∀ i, t * r i - 2 * (t * r i) ^ 2 ≤ Real.log (1 + t * r i) := fun i => by
      have hp : 0 < 1 + t * r i := by linarith [hx i]
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
      have : 1 - (1 + t * r i)⁻¹ = t * r i / (1 + t * r i) := by field_simp; ring
      rw [this, le_div_iff₀ hp]
      nlinarith [hx i, sq_nonneg (t * r i), mul_nonneg (sq_nonneg (t * r i))
        (by linarith [hx i] : 0 ≤ 1 + 2 * (t * r i))]
    have hsum : ∑ i, w i * (t * r i - 2 * (t * r i) ^ 2) = t * S - 2 * t ^ 2 * C := by
      rw [hS, hC, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hle : ∑ i, w i * (t * r i - 2 * (t * r i) ^ 2) ≤ 0 := by
      refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlog i) (hw i)).trans ?_
      have : ∑ i, w i * Real.log (u i * (1 + t * r i)) =
          ∑ i, w i * Real.log (u i) + ∑ i, w i * Real.log (1 + t * r i) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [Real.log_mul (hpos i).ne' (by linarith [hx i] : (0 : ℝ) < 1 + t * r i).ne', mul_add]
      linarith
    rw [hsum] at hle
    nlinarith [mul_pos ht0 ht0]

/-- **One unit to divide.** Give `x a` to option `a`. Case `i` has weight `w i`, is served by option
`f i`, and gets `o i` for each unit there. The balanced division gives every option the total weight
of the cases it serves. The numbers `o` do not matter.

* *Kelly*: `i` is the winning horse, `o` the odds. Bet your beliefs.
* *Votes and time*: `i` is a person, `f i` their favorite.
* *Thompson sampling*: `i` is a hypothesis, `f i` the arm that is best if it is true.
* *Money*: `f i = i`. Everybody gets a fixed share. -/
theorem proportional [Fintype A] [DecidableEq A] {w o : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h1 : ∑ i, w i = 1) (ho : ∀ i, 0 < o i) (f : ι → A) :
    Balanced w {v | ∃ x : A → ℝ, (∀ a, 0 ≤ x a) ∧ ∑ a, x a ≤ 1 ∧ v = fun i => o i * x (f i)}
      fun i => o i * ∑ j with f j = f i, w j := by
  have hx : ∀ i, 0 < ∑ j with f j = f i, w j := fun i =>
    sum_pos (fun j _ => hw j) ⟨i, by simp⟩
  refine ⟨⟨fun a => ∑ j with f j = a, w j, fun a => sum_nonneg fun j _ => (hw j).le, ?_, rfl⟩,
    fun i => mul_pos (ho i) (hx i), ?_⟩
  · rw [sum_fiberwise, h1]
  · rintro v ⟨y, hy, hy1, rfl⟩
    refine le_trans ?_ hy1
    rw [← sum_fiberwise univ f]
    refine sum_le_sum fun a _ => ?_
    have : ∀ i ∈ univ.filter (fun i => f i = a),
        w i * (o i * y (f i) / (o i * ∑ j with f j = f i, w j)) =
          w i * (y a / ∑ j with f j = a, w j) := fun i hi => by
      rw [(mem_filter.mp hi).2, mul_div_mul_left _ _ (ho i).ne']
    rw [sum_congr rfl this, ← sum_mul]
    by_cases h0 : ∑ j with f j = a, w j = 0
    · rw [h0, zero_mul]; exact hy a
    · rw [mul_div_cancel₀ _ h0]

/-- **No team objects.** Let a team take the part of the time that equals its weight and decide alone
in it, while nobody is ever below zero. It cannot make all of its members better off that way. -/
theorem no_team_objects {w : ι → ℝ} (hw : ∀ i, 0 < w i) {F : Set (ι → ℝ)}
    (h0 : ∀ v ∈ F, ∀ i, 0 ≤ v i) {u : ι → ℝ} (hu : Balanced w F u) {T : Finset ι}
    (hT : T.Nonempty) {v : ι → ℝ} (hv : v ∈ F) : ∃ i ∈ T, (∑ j ∈ T, w j) * v i ≤ u i := by
  by_contra h
  push Not at h
  have hW : 0 < ∑ j ∈ T, w j := sum_pos (fun j _ => hw j) hT
  have h2 : ∑ i ∈ T, w i * (∑ j ∈ T, w j)⁻¹ < ∑ i ∈ T, w i * (v i / u i) :=
    sum_lt_sum_of_nonempty hT fun i hi => mul_lt_mul_of_pos_left (by
      rw [lt_div_iff₀ (hu.2.1 i), inv_mul_lt_iff₀ hW]; exact h i hi) (hw i)
  rw [← sum_mul, mul_inv_cancel₀ hW.ne'] at h2
  have h3 : ∑ i ∈ T, w i * (v i / u i) ≤ ∑ i, w i * (v i / u i) :=
    sum_le_univ_sum_of_nonneg fun i =>
      mul_nonneg (hw i).le (div_nonneg (h0 v hv i) (hu.2.1 i).le)
  linarith [hu.2.2 v hv]

/-- **Copies.** Counting one person as several who want the same, with the same weight in all, makes
no difference. -/
theorem copies [Fintype κ] [DecidableEq κ] {w : ι → ℝ} {f : ι → κ} (hf : Function.Surjective f)
    {F : Set (κ → ℝ)} {u : κ → ℝ} :
    Balanced w ((fun v => v ∘ f) '' F) (u ∘ f) ↔ Balanced (fun k => ∑ i with f i = k, w i) F u := by
  have key : ∀ v : κ → ℝ, ∑ i, w i * ((v ∘ f) i / (u ∘ f) i) =
      ∑ k, (∑ i with f i = k, w i) * (v k / u k) := fun v => by
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by simp only [Function.comp, (mem_filter.mp hi).2]
  refine and_congr ⟨?_, fun h => ⟨u, h, rfl⟩⟩ (and_congr ⟨fun h k => ?_, fun h i => h (f i)⟩ ?_)
  · rintro ⟨v, hv, h⟩
    rwa [← hf.injective_comp_right h]
  · obtain ⟨i, rfl⟩ := hf k; exact h i
  · simp only [Set.forall_mem_image, key]

/-- **Strength of want does not count.** Multiplying everything somebody gets by a positive number,
however small, does not move the balanced point. A hair of interest counts for a full weight. -/
theorem units {w o : ι → ℝ} (ho : ∀ i, 0 < o i) {F : Set (ι → ℝ)} {u : ι → ℝ} :
    Balanced w ((fun v i => o i * v i) '' F) (fun i => o i * u i) ↔ Balanced w F u := by
  have inj : ∀ v v' : ι → ℝ, (fun i => o i * v i) = (fun i => o i * v' i) → v = v' := fun v v' h =>
    funext fun i => mul_left_cancel₀ (ho i).ne' (congrFun h i)
  refine and_congr ⟨?_, fun h => ⟨u, h, rfl⟩⟩ (and_congr
    (forall_congr' fun i => mul_pos_iff_of_pos_left (ho i)) ?_)
  · rintro ⟨v, hv, h⟩
    rwa [← inj v u h]
  · simp only [Set.forall_mem_image, fun (v : ι → ℝ) i => mul_div_mul_left (v i) (u i) (ho i).ne']

end Rati.Bargaining.Geometric
