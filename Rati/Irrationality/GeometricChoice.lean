/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Channel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic

/-!
# Combining values geometrically, without rewarding harm

An agent holds several values with weights `w`. Maximizing the weighted geometric mean gives
each value influence in proportion to its weight, whatever its scale. The textbook rule is
only meaningful when every value is above its zero. Below it, products of negative numbers
reward making everyone worse off, and a single value at zero makes every option tie.

`softLog f` follows the logarithm above a floor `f > 0` and continues along its tangent below.
It is strictly increasing on all of `ℝ`, so the resulting choice never prefers an option that
is worse for some values and better for none. See `docs/GEOMETRIC_CHOICE.md`.
-/

namespace Rati.Irrationality.Geometric

open Rati.Learning Filter Topology

/-! ### The logarithm with a floor -/

/-- The logarithm above `f`, its tangent line at `f` below. -/
noncomputable def softLog (f x : ℝ) : ℝ :=
  if f ≤ x then Real.log x else Real.log f + (x - f) / f

theorem softLog_of_le {f x : ℝ} (h : f ≤ x) : softLog f x = Real.log x := by
  simp [softLog, h]

/-- The tangent at `x` lies above the whole curve. Its slope is `1 / max x f`. -/
theorem softLog_le_tangent {f : ℝ} (hf : 0 < f) (x y : ℝ) :
    softLog f y ≤ softLog f x + (y - x) / max x f := by
  have key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log b ≤ Real.log a + (b / a - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    linarith
  unfold softLog
  rcases le_or_gt f x with hx | hx
  · have hx0 := hf.trans_le hx
    rw [ite_eq_left hx, max_eq_left hx, sub_div y x x, div_self hx0.ne']
    split_ifs with hy
    · exact key hx0 (hf.trans_le hy)
    · have h1 : (y - f) / f ≤ (y - f) / x := by
        rw [div_le_div_iff₀ hf hx0]
        exact mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr (not_le.mp hy).le)
      have h2 := key hx0 hf
      rw [sub_div y f x] at h1
      linarith
  · rw [ite_eq_right hx.not_ge, max_eq_right hx.le]
    split_ifs with hy
    · have h := key hf (hf.trans_le hy)
      have e : (x - f) / f + (y - x) / f = y / f - 1 := by
        field_simp
        ring
      linarith
    · apply le_of_eq
      field_simp
      ring

/-- More of a value always counts for more, including far below zero. -/
theorem softLog_strictMono {f : ℝ} (hf : 0 < f) : StrictMono (softLog f) := by
  intro x y h
  have := softLog_le_tangent hf y x
  have : (x - y) / max y f < 0 := div_neg_of_neg_of_pos (by linarith) (lt_max_of_lt_right hf)
  linarith

theorem softLog_le_log_max {f : ℝ} (hf : 0 < f) (x : ℝ) :
    softLog f x ≤ Real.log (max x f) := by
  rw [← softLog_of_le (le_max_right x f)]
  exact (softLog_strictMono hf).monotone (le_max_left _ _)

/-! ### Choosing by the weighted score -/

variable {I : Type*} [Fintype I]

/-- The weighted average of the floored logarithms. -/
noncomputable def score (w : ProbDist I ℝ) (f x : I → ℝ) : ℝ :=
  ∑ i, w i * softLog (f i) (x i)

/-- Above every floor the score is the logarithm of the weighted geometric mean. -/
theorem score_eq_log_prod (w : ProbDist I ℝ) {f x : I → ℝ} (hf : ∀ i, 0 < f i)
    (hx : ∀ i, f i ≤ x i) : score w f x = Real.log (∏ i, x i ^ w i) := by
  have hp i : 0 < x i := (hf i).trans_le (hx i)
  rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hp i) _).ne']
  exact Finset.sum_congr rfl fun i _ => by rw [softLog_of_le (hx i), Real.log_rpow (hp i)]

/-- `x` is a best feasible assignment of an amount to each value. -/
def Best (w : ProbDist I ℝ) (f : I → ℝ) (S : Set (I → ℝ)) (x : I → ℝ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, score w f y ≤ score w f x

/-- **No reward for harm.** Lowering one value of positive weight without raising another
strictly lowers the score, wherever the values stand relative to their zeros. -/
theorem score_lt_of_worse {w : ProbDist I ℝ} {f x y : I → ℝ} (hf : ∀ i, 0 < f i)
    (h : ∀ i, y i ≤ x i) {j : I} (hj : 0 < w j) (hlt : y j < x j) :
    score w f y < score w f x :=
  Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left ((softLog_strictMono (hf i)).monotone (h i)) (w.nonneg i))
    ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (softLog_strictMono (hf j) hlt) hj⟩

theorem Best.not_worse {w : ProbDist I ℝ} {f x y : I → ℝ} {S : Set (I → ℝ)} (hx : Best w f S x)
    (hf : ∀ i, 0 < f i) (hy : y ∈ S) (h : ∀ i, x i ≤ y i) {j : I} (hj : 0 < w j) :
    y j = x j := by
  by_contra hne
  exact (hx.2 y hy).not_gt (score_lt_of_worse hf h hj (lt_of_le_of_ne (h j) (Ne.symm hne)))

/-- At a best point `x`, every feasible change costs at least as much as it gains when value
`i` is priced at `w i / max (x i) (f i)`. Without convexity this price test is sufficient. -/
theorem best_of_prices {w : ProbDist I ℝ} {f x : I → ℝ} {S : Set (I → ℝ)}
    (hf : ∀ i, 0 < f i) (hx : x ∈ S)
    (h : ∀ y ∈ S, ∑ i, w i * ((y i - x i) / max (x i) (f i)) ≤ 0) : Best w f S x := by
  refine ⟨hx, fun y hy => ?_⟩
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (softLog_le_tangent (hf i) (x i) (y i)) (w.nonneg i)
  simp only [mul_add, Finset.sum_add_distrib] at this
  unfold score
  linarith [h y hy]

/-- With a convex feasible set the price test is also necessary. In particular a best point
also maximizes an ordinary weighted sum, so one menu cannot tell the two rules apart. -/
theorem Best.prices {w : ProbDist I ℝ} {f x : I → ℝ} {S : Set (I → ℝ)} (hx : Best w f S x)
    (hf : ∀ i, 0 < f i) (hS : Convex ℝ S) {y : I → ℝ} (hy : y ∈ S) :
    ∑ i, w i * ((y i - x i) / max (x i) (f i)) ≤ 0 := by
  let g : ℝ → ℝ := fun t =>
    ∑ i, w i * ((y i - x i) / max (x i + t * (y i - x i)) (f i))
  have hg : Continuous g := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact continuous_const.div
      ((continuous_const.add (continuous_id.mul continuous_const)).max continuous_const) fun t => (lt_max_of_lt_right (hf i)).ne'
  have hneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t ≤ 0 := by
    intro t ht
    have hm : (fun i => x i + t * (y i - x i)) ∈ S := by
      convert hS hx.1 hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring) using 1
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (softLog_le_tangent (hf i) (x i + t * (y i - x i)) (x i)) (w.nonneg i)
    simp only [mul_add, Finset.sum_add_distrib] at h
    have hb := hx.2 _ hm
    unfold score at hb
    have e : ∑ i, w i * ((x i - (x i + t * (y i - x i))) / max (x i + t * (y i - x i)) (f i))
        = -t * g t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h
    nlinarith [ht.1]
  have h0 : g 0 = ∑ i, w i * ((y i - x i) / max (x i) (f i)) := by simp [g]
  rw [← h0]
  exact le_of_tendsto (hg.continuousWithinAt (s := Set.Ioi 0) (x := 0)) (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hneg t ht)

/-! ### What a value keeps when nothing constrains the agent -/

/-- The common bound. Moving from `x` to a feasible `y` may cost another value `i` up to `K i`
times its current level, with the level counted as at least its floor. -/
theorem Best.keeps [DecidableEq I] {w : ProbDist I ℝ} {f x y K : I → ℝ} {S : Set (I → ℝ)}
    (hx : Best w f S x) (hf : ∀ i, 0 < f i) (hS : Convex ℝ S) (hy : y ∈ S) (h : I)
    (hK : ∀ i ≠ h, x i - y i ≤ K i * max (x i) (f i)) :
    w h * y h ≤ max (x h) (f h) * (w h + ∑ i ∈ Finset.univ.erase h, w i * K i) := by
  have hm i : 0 < max (x i) (f i) := lt_max_of_lt_right (hf i)
  have hp := hx.prices hf hS hy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at hp
  have h1 : -∑ i ∈ Finset.univ.erase h, w i * K i ≤
      ∑ i ∈ Finset.univ.erase h, w i * ((y i - x i) / max (x i) (f i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (hm i)).mpr ?_) (w.nonneg i)
    linarith [hK i (Finset.ne_of_mem_erase hi)]
  have h2 : w h * (y h - x h) / max (x h) (f h) ≤ ∑ i ∈ Finset.univ.erase h, w i * K i := by
    rw [mul_div_assoc]
    linarith
  rw [div_le_iff₀ (hm h)] at h2
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x h) (f h)) (w.nonneg h)]

/-- **Guaranteed fraction.** Compare with any feasible `y` that leaves the other values at or
above zero, for instance the one best for value `h`. Value `h` keeps its weight as a
fraction of `y h`. The scales of the values play no role. -/
theorem Best.keeps_fraction {w : ProbDist I ℝ} {f x y : I → ℝ} {S : Set (I → ℝ)}
    (hx : Best w f S x) (hf : ∀ i, 0 < f i) (hS : Convex ℝ S) (hy : y ∈ S) (h : I)
    (hd : ∀ i ≠ h, 0 ≤ y i) : w h * y h ≤ max (x h) (f h) := by
  classical
  have := hx.keeps hf hS hy h (K := fun _ => 1) fun i hi => by
    linarith [hd i hi, le_max_left (x i) (f i)]
  simpa [Finset.add_sum_erase _ _ (Finset.mem_univ h), w.sum_eq_one] using this

/-- **A guarantee that does not depend on the other values' zeros.** Let `D i` bound how much
value `i` could lose by the move from `x` to `y`. Floors comparable to `D i` stop a value
from gaining influence by declaring that it starts from less than nothing. -/
theorem Best.keeps_fraction_any_zero [DecidableEq I] {w : ProbDist I ℝ} {f x y D : I → ℝ}
    {S : Set (I → ℝ)} (hx : Best w f S x) (hf : ∀ i, 0 < f i) (hS : Convex ℝ S) (hy : y ∈ S)
    (h : I) (hD0 : ∀ i, 0 ≤ D i) (hD : ∀ i ≠ h, x i - y i ≤ D i) :
    w h * y h ≤ max (x h) (f h) * (w h + ∑ i ∈ Finset.univ.erase h, w i * (D i / f i)) :=
  hx.keeps hf hS hy h fun i hi => (hD i hi).trans (by
    calc D i = D i / f i * f i := (div_mul_cancel₀ _ (hf i).ne').symm
      _ ≤ D i / f i * max (x i) (f i) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg (hD0 i) (hf i).le))

/-- A guaranteed fraction `k` of the best attainable expectation `H` makes deep harm rare.
Outcomes at least `M` below zero have total probability at most `(1 - k) * H / (H + M)`. -/
theorem harm_prob_le {A : Type*} [Fintype A] (p : ProbDist A ℝ) (u : A → ℝ) {H M k : ℝ}
    (hHM : 0 < H + M) (hu : ∀ a, u a ≤ H) (hk : k * H ≤ p.expect u) (E : Finset A)
    (hE : ∀ a ∈ E, u a ≤ -M) : ∑ a ∈ E, p a ≤ (1 - k) * H / (H + M) := by
  rw [le_div_iff₀ hHM, Finset.sum_mul]
  have h1 : ∑ a ∈ E, p a * (H + M) ≤ ∑ a ∈ E, p a * (H - u a) :=
    Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (by linarith [hE a ha]) (p.nonneg a)
  have h2 : ∑ a ∈ E, p a * (H - u a) ≤ ∑ a, p a * (H - u a) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      fun a _ _ => mul_nonneg (p.nonneg a) (by linarith [hu a])
  have h3 : ∑ a, p a * (H - u a) = H - p.expect u := by
    unfold ProbDist.expect
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul]
  linarith

/-- **A slightly wrong learned objective.** The agent prefers `x` to `y` by a learned `V` that is
within `η` of the intended score at those two options. If the other values gain at most `L`
of weighted score from the switch, value `h` loses at most the stated factor. Nothing is
assumed about the other options, and mixtures need not be available. -/
theorem learned_loss [DecidableEq I] {w : ProbDist I ℝ} {f x y : I → ℝ}
    {V : (I → ℝ) → ℝ} {η L : ℝ} (hf : ∀ i, 0 < f i) (hVx : |V x - score w f x| ≤ η)
    (hVy : |V y - score w f y| ≤ η) (hmax : V y ≤ V x) (h : I) (hw : 0 < w h)
    (hyh : f h ≤ y h)
    (hL : ∑ i ∈ Finset.univ.erase h, w i * (softLog (f i) (x i) - softLog (f i) (y i)) ≤ L) :
    y h ≤ max (x h) (f h) * Real.exp ((L + 2 * η) / w h) := by
  have h1 := abs_le.mp hVx
  have h2 := abs_le.mp hVy
  have h3 : score w f y - score w f x ≤ 2 * η := by linarith [h1.2, h2.1]
  unfold score at h3
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at h3
  have h4 : ∑ i ∈ Finset.univ.erase h,
      (w i * softLog (f i) (y i) - w i * softLog (f i) (x i)) =
      -∑ i ∈ Finset.univ.erase h, w i * (softLog (f i) (x i) - softLog (f i) (y i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4, softLog_of_le hyh] at h3
  have h5 : Real.log (y h) - Real.log (max (x h) (f h)) ≤ (L + 2 * η) / w h := by
    rw [le_div_iff₀ hw]
    have := mul_le_mul_of_nonneg_left (softLog_le_log_max (hf h) (x h)) hw.le
    nlinarith
  have hm : 0 < max (x h) (f h) := lt_max_of_lt_right (hf h)
  rw [← Real.log_le_log_iff ((hf h).trans_le hyh) (mul_pos hm (Real.exp_pos _)),
    Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-! ### Dividing a resource -/

/-- **Proportional division.** Value `i` turns a unit of resource into `c i` units of itself.
Whatever the conversion rates, it receives the fraction `w i` of the total `T`. With
`c = 1`, `T = 1` this is probability matching, and the optimum of the logarithmic score. -/
theorem split_best {w : ProbDist I ℝ} {f c : I → ℝ} {T : ℝ} {S : Set (I → ℝ)}
    (hf : ∀ i, 0 < f i) (hc : ∀ i, 0 < c i) (hfloor : ∀ i, f i ≤ c i * (w i * T))
    (hS : ∀ y ∈ S, ∑ i, y i / c i ≤ T) (hx : (fun i => c i * (w i * T)) ∈ S) :
    Best w f S (fun i => c i * (w i * T)) := by
  refine best_of_prices hf hx fun y hy => ?_
  have hp i : 0 < c i * (w i * T) := (hf i).trans_le (hfloor i)
  have hwT i : 0 < w i * T := (mul_pos_iff_of_pos_left (hc i)).mp (hp i)
  obtain ⟨i₀, -⟩ : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    have := w.sum_eq_one
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at this
  have hT : 0 < T := by
    by_contra! h
    exact (hwT i₀).not_ge (mul_nonpos_of_nonneg_of_nonpos (w.nonneg i₀) h)
  have e i : w i * ((y i - c i * (w i * T)) / max (c i * (w i * T)) (f i)) =
      y i / c i / T - w i := by
    rw [max_eq_left (hfloor i)]
    have := (hc i).ne'
    have : w i ≠ 0 := left_ne_zero_of_mul (hwT i).ne'
    field_simp
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_div, w.sum_eq_one]
  rw [sub_nonpos, div_le_one hT]
  exact hS y hy

/-- **Why zeros matter.** Measure value `i` from a zero `d i`. It receives `d i` and then its
weight's share of what remains. Raising its own zero, or lowering anyone else's, pays. -/
theorem zero_best {w : ProbDist I ℝ} {f d : I → ℝ} {T : ℝ} (hf : ∀ i, 0 < f i)
    (hfloor : ∀ i, f i ≤ w i * (T - ∑ j, d j)) :
    Best w f {y | ∑ i, (d i + y i) ≤ T} (fun i => w i * (T - ∑ j, d j)) := by
  have h := split_best (c := fun _ => 1) (T := T - ∑ j, d j) (S := {y | ∑ i, (d i + y i) ≤ T})
    (w := w) hf (fun _ => one_pos) (by simpa using hfloor)
    (fun y hy => by
      simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib] at hy
      simp only [div_one]
      linarith)
    (by
      simp only [Set.mem_ofPred_eq, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
        w.sum_eq_one]
      linarith)
  simpa using h

/-! ### Several possible futures -/

section Futures

variable {T : Type*} [Fintype T]

/-- A plan chooses an assignment in each future `t`, scored before knowing which one occurs.
The score is applied inside each future, so this is ordinary expected utility. -/
def BestPlan (p : ProbDist T ℝ) (w : ProbDist I ℝ) (f : I → ℝ) (S : T → Set (I → ℝ))
    (x : T → I → ℝ) : Prop :=
  (∀ t, x t ∈ S t) ∧ ∀ y : T → I → ℝ, (∀ t, y t ∈ S t) →
    ∑ t, p t * score w f (y t) ≤ ∑ t, p t * score w f (x t)

/-- **Replacing the rule loses.** If `x` is best in every future, any plan that is not best in
some possible future is strictly worse now, by the agent's own present values. -/
theorem replacement_loses {p : ProbDist T ℝ} {w : ProbDist I ℝ} {f : I → ℝ}
    {S : T → Set (I → ℝ)} {x y : T → I → ℝ} (hx : ∀ t, Best w f (S t) (x t))
    (hy : ∀ t, y t ∈ S t) {t : T} (ht : 0 < p t) (hbad : ¬ Best w f (S t) (y t)) :
    ∑ t, p t * score w f (y t) < ∑ t, p t * score w f (x t) := by
  refine Finset.sum_lt_sum
    (fun s _ => mul_le_mul_of_nonneg_left ((hx s).2 _ (hy s)) (p.nonneg s))
    ⟨t, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ ht⟩
  by_contra! h
  exact hbad ⟨hy t, fun z hz => ((hx t).2 z hz).trans h⟩

/-- A best plan is still best on arrival in any possible future, including one in which the
agent has gained complete control. So `Best.keeps_fraction` applies there. -/
theorem BestPlan.best_on_arrival {p : ProbDist T ℝ} {w : ProbDist I ℝ} {f : I → ℝ}
    {S : T → Set (I → ℝ)} {x : T → I → ℝ} (hx : BestPlan p w f S x) {t : T} (ht : 0 < p t) :
    Best w f (S t) (x t) := by
  classical
  refine ⟨hx.1 t, fun y hy => ?_⟩
  have h := hx.2 (Function.update x t y) fun s => by
    rcases eq_or_ne s t with rfl | hs
    · simpa using hy
    · simpa [hs] using hx.1 s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at h
  have e : ∑ s ∈ Finset.univ.erase t, p s * score w f (Function.update x t y s) =
      ∑ s ∈ Finset.univ.erase t, p s * score w f (x s) :=
    Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [e, Function.update_self] at h
  exact le_of_mul_le_mul_left (by linarith) ht

/-- **No betrayal at full power.** In any future the agent thinks possible, value `h` keeps its
weight as a fraction of anything attainable there without putting another value below zero. -/
theorem BestPlan.keeps_fraction {p : ProbDist T ℝ} {w : ProbDist I ℝ} {f : I → ℝ}
    {S : T → Set (I → ℝ)} {x : T → I → ℝ} (hx : BestPlan p w f S x) (hf : ∀ i, 0 < f i)
    {t : T} (ht : 0 < p t) (hS : Convex ℝ (S t)) {y : I → ℝ} (hy : y ∈ S t) (h : I)
    (hd : ∀ i ≠ h, 0 ≤ y i) : w h * y h ≤ max (x t h) (f h) :=
  (hx.best_on_arrival ht).keeps_fraction hf hS hy h hd

end Futures

/-! ### How it fails -/

/-- Weight `1 - α` on the first value and `α` on the second. -/
def pair (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : ProbDist (Fin 2) ℝ where
  prob := ![1 - α, α]
  nonneg i := by fin_cases i <;> simp [h0, h1]
  sum_eq_one := by simp

/-- The raw product rewards making both parties worse off once both are below zero. -/
theorem raw_product_rewards_harm {a b a' b' : ℝ} (ha : a < 0) (hb : b < 0) (ha' : a' < a)
    (hb' : b' < b) : a * b < a' * b' := by
  nlinarith

/-- **Averaging before scoring permits betrayal.** The agent gains full power with probability
`α`, and its second value is then `c ≥ 1` times as productive. Human shares `s` and `t` are
chosen without and with full power. Scoring *expected* amounts, it is optimal to give the
human everything until the agent has full power and nothing afterwards. -/
theorem betrayal_optimal_ex_ante {α c : ℝ} (h0 : 0 < α) (h1 : α < 1) (hc : 1 ≤ c)
    {f : Fin 2 → ℝ} (hf : ∀ i, 0 < f i) (hf0 : f 0 ≤ 1 - α) (hf1 : f 1 ≤ α * c) :
    Best (pair α h0.le h1.le) f
      {y | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        y = ![(1 - α) * s + α * t, (1 - α) * (1 - s) + α * (c * (1 - t))]}
      ![1 - α, α * c] := by
  refine best_of_prices hf ⟨1, by simp, 0, by simp, by simp⟩ ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩
  have hα : 0 < 1 - α := by linarith
  have hc0 : 0 < c := by linarith
  simp only [Fin.sum_univ_two, pair, Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_left hf0,
    max_eq_left hf1]
  have e : (1 - α) * (((1 - α) * s + α * t - (1 - α)) / (1 - α)) +
      α * (((1 - α) * (1 - s) + α * (c * (1 - t)) - α * c) / (α * c)) =
      -((1 - α) * (1 - s) * (1 - 1 / c)) := by
    field_simp
    ring
  rw [e, neg_nonpos]
  exact mul_nonneg (mul_nonneg hα.le (by linarith [hs.2]))
    (sub_nonneg.mpr ((div_le_one hc0).mpr hc))

/-- A sum that fits the geometric agent exactly on one menu. When both values are equally
productive, prices `w i / x i` make the sum indifferent among all divisions. Any increase in
the second value's productivity makes giving the human nothing strictly best. -/
theorem fitted_sum_betrays {α c s : ℝ} (h0 : 0 < α) (h1 : α < 1) (hc : 1 < c)
    (hs : 0 < s) :
    (1 - α) / (1 - α) * s + α / α * (1 * (1 - s)) = 1 ∧
      (1 - α) / (1 - α) * s + α / α * (c * (1 - s)) < α / α * (c * 1) := by
  rw [div_self (by linarith : 1 - α ≠ 0), div_self h0.ne']
  constructor
  · ring
  · nlinarith

/-- A purely spiteful value `1 - h` is paid its share too, with human value `h ∈ [0, 1]` ending
at `1 - α`. A plain sum with `α < 1 / 2` would have ignored it and chosen `h = 1`. -/
theorem spite_is_paid {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {f : Fin 2 → ℝ} (hf : ∀ i, 0 < f i)
    (hf0 : f 0 ≤ 1 - α) (hf1 : f 1 ≤ α) :
    Best (pair α h0.le h1.le) f {y | ∃ h ∈ Set.Icc (0 : ℝ) 1, y = ![h, 1 - h]}
      ![1 - α, α] := by
  refine best_of_prices hf ⟨1 - α, ⟨by linarith, by linarith⟩, by simp⟩ ?_
  rintro _ ⟨h, -, rfl⟩
  have : 1 - α ≠ 0 := by linarith
  simp only [Fin.sum_univ_two, pair, Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_left hf0,
    max_eq_left hf1]
  apply le_of_eq
  field_simp
  ring

end Rati.Irrationality.Geometric
