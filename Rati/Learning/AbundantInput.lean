/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SampleExtension
import Rati.Learning.BoundaryCriterion

/-!
# Abundant data and the remaining obstruction at a linear rate

A finite pair comparison allows simulation when the input per
output diverges, even for arbitrary finite target alphabets.
Compare an estimated input law with the closest available row,
then generate independent outputs from the corresponding target.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {Θ A B : Type*} [Fintype A] [Fintype B]
    {K : Channel Θ A ℝ} {L : Channel Θ B ℝ}
    {M N : ℕ → ℕ} {r c ε : ℝ} {m n : ℕ}

theorem Comparison.mono (h : Comparison K L r) (hl : r ≤ c) :
    Comparison K L c :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right hl (triangular_nonneg _ _))

def Abundant (M N : ℕ → ℕ) :=
  ∀ c : ℝ, 0 ≤ c → ∀ᶠ i in atTop, c * N i < M i

theorem abundant_iff (hn : Tendsto N atTop atTop) :
    Abundant M N ↔ Tendsto (fun i => (M i : ℝ) / N i) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [h (max c 0) (le_max_right _ _),hn.eventually (eventually_gt_atTop 0)]
      with i hi hni
    exact (le_max_left _ _).trans ((lt_div_iff₀ (by positivity : 0 < (N i : ℝ))).mpr hi).le
  intro h c _
  filter_upwards [h.eventually (eventually_gt_atTop c), hn.eventually (eventually_gt_atTop 0)]
    with i hi hni
  exact (lt_div_iff₀ (by positivity : 0 < (N i : ℝ))).mp hi

theorem near_row [Nonempty Θ] (K : Channel Θ A ℝ) (P : ProbDist A ℝ) (he : 0 < ε) :
    ∃ y, ∀ x, (K x).triangular (K y) ≤ 8 * (K x).triangular P + 4*ε := by
  let g (x : Θ) := (K x).triangular P
  have hb : BddBelow (range g) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    exact triangular_nonneg _ _
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := exists_lt_of_csInf_lt (range_nonempty g)
    (lt_add_of_pos_right (sInf (range g)) he)
  refine ⟨y,fun x => ?_⟩
  have hh : (K x).hellingerSq (K y) ≤
      2 * (K x).hellingerSq P + 2 * (K y).hellingerSq P := by
    simp only [hellingerSq_eq,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [sq_nonneg (√(K x i) + √(K y i) - 2*√(P i))]
  have ht : (K y).triangular P ≤ (K x).triangular P + ε :=
    hy.le.trans (add_le_add_left (csInf_le hb (mem_range_self x)) _)
  linarith only [hh,ht,triangular_le_hellinger (K x) (K y), hellinger_le_triangular (K x) P,
    hellinger_le_triangular (K y) P]

theorem Comparison.histogram [Nonempty Θ] (h : Comparison K L r) (hr : 0 ≤ r)
    (hm : 0 < m) (he : 0 ≤ ε)
    (hc : n * r * (4 * Fintype.card A + 2) ≤ m * ε ^ 2) :
    (K.iid m).Simulates (L.iid n) ε := by
  let _ : NeZero m := ⟨hm.ne'⟩
  choose y hy using fun w : Fin m → A =>
    near_row K (empirical w) (by positivity : (0 : ℝ) < 1 / m)
  refine ⟨⟨fun w => (L (y w)).iid n⟩,fun x => ?_⟩
  have hu (w : Fin m → A) : (L x).triangular (L (y w)) ≤
      r * (8 * (K x).triangular (empirical w) + 4 * (1 / m)) :=
    (h _ _).trans (mul_le_mul_of_nonneg_left (hy w x) hr)
  have hv := ((K x).iid m).expect_mono hu
  rw [expect_const_mul,expect_add,expect_const_mul,expect_const] at hv
  have ht := hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (empirical_discrimination (K x))
      (by norm_num : (0:ℝ) ≤ 8)) _) hr)
  have hh := (((K x).iid m).tv_sample_le (L x) (fun w => L (y w)) n).trans
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n / 2 : ℝ)))
  refine le_of_sq_le_sq (hh.trans ?_) he
  field_simp
  linarith only [hc]

theorem Comparison.abundant [Nonempty Θ] (h : Comparison K L r)
    (hr : 0 ≤ r) (hs : Abundant M N) : Vanishing K L M N := by
  intro ε he
  let c := r * (4 * Fintype.card A + 2) / ε ^ 2
  filter_upwards [hs c (by unfold c; positivity),hs 0 le_rfl] with i hi hm
  rw [zero_mul] at hm
  apply h.histogram hr (Nat.cast_pos.mp hm) he.le
  unfold c at hi
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < ε ^ 2)] at hi
  linarith only [hi]

/-- Every unachievable boundary table rules out the corresponding
input budget, even on a subsequence. -/
theorem Vanishing.exceeds (h : Vanishing K L M N) (ha : JointlyAffine K L)
    (hn : Tendsto N atTop atTop) (hc : 0 ≤ c) (hb : ¬ Boundary K L c) :
    ∀ᶠ i in atTop, c * N i < M i := by
  by_contra hh
  apply hb
  apply h.boundary ha hn hc
  intro d hd
  have hv : ∃ᶠ i in atTop, (M i : ℝ) ≤ c * N i := by
    simpa only [Filter.Frequently,not_le] using hh
  refine (hv.and_eventually (hn.eventually (eventually_gt_atTop 0))).mono ?_
  intro i hi
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hi.2 : 0 < (N i : ℝ))).mpr hi.1).trans hd.le

/-- If a rare cell has no nonnegative table at any scale, a
bounded input ratio cannot recur infinitely often. -/
theorem Vanishing.abundant (h : Vanishing K L M N) (ha : JointlyAffine K L)
    (hn : Tendsto N atTop atTop) (hb : ∀ c ≥ 0, ¬ Boundary K L c) :
    Abundant M N :=
  fun _ hc => h.exceeds ha hn hc (hb _ hc)

/-- A real table can bound pair discrimination even when its
entries fail to be nonnegative. Only mean differences matter. -/
theorem signed_cell (P Q : ProbDist A ℝ) (f : A → ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 < r)
    (he : P.expect f - Q.expect f = u - v)
    (hm : P.expect (fun i => f i ^ 2) + Q.expect (fun i => f i ^ 2) ≤ r * (u + v)) :
    Rati.Math.Triangular.term u v ≤ r * P.triangular Q := by
  let s := Rati.Math.Triangular.vote u v / r
  have hs : r * s = Rati.Math.Triangular.vote u v := mul_div_cancel₀ _ hr.ne'
  have hl := P.triangular_score Q f s
  rw [he] at hl
  have ht := Rati.Math.Triangular.cost_vote hu hv
  rw [← hs,Rati.Math.Triangular.cost] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hl hr.le,
    mul_le_mul_of_nonneg_left hm (mul_nonneg hr.le (sq_nonneg s))]

end Rati.Learning.SampleConversion
