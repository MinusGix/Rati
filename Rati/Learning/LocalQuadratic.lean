/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinConversion
import Rati.Learning.MixtureBudget

/-!
# Testing directions near a common background

A comparison on every pair in a mixture family implies a
weighted quadratic comparison on every direction. The anchor
only needs to see every output that is possible somewhere.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget

variable {Θ A B : Type*} [Fintype A] [Fintype B]
    {K : Channel Θ A ℝ} {L : Channel Θ B ℝ} {r : ℝ}

def Comparison (K : Channel Θ A ℝ) (L : Channel Θ B ℝ) (r : ℝ) :=
  ∀ x y, (L x).triangular (L y) ≤ r * (K x).triangular (K y)

def Covers (K : Channel Θ A ℝ) (z : Θ) :=
  ∀ i, K z i = 0 → ∀ x, K x i = 0

def weight (Z P Q : ProbDist A ℝ) :=
  ∑ i, (P i - Q i) ^ 2 / Z i

def perturb (Z P Q : ProbDist A ℝ) (t : ℝ) :=
  ∑ i, (P i - Q i) ^ 2 / (2 * (1 - t) * Z i + t * (P i + Q i))

theorem perturb_eq (Z P Q X Y : ProbDist A ℝ) {t : ℝ}
    (hu : ∀ i, X i = (1 - t) * Z i + t * P i)
    (hv : ∀ i, Y i = (1 - t) * Z i + t * Q i) :
    X.triangular Y = t ^ 2 * perturb Z P Q t := by
  rw [ProbDist.triangular, perturb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rati.Math.Triangular.term,
    show X i - Y i = t * (P i - Q i) by rw [hu, hv]; ring,
    show X i + Y i = 2 * (1 - t) * Z i + t * (P i + Q i) by rw [hu, hv]; ring,
    mul_pow, mul_div_assoc]

theorem perturb_limit {z : Θ} (hz : Covers K z) (x y : Θ) :
    Tendsto (perturb (K z) (K x) (K y)) (𝓝[>] (0:ℝ))
      (𝓝 (weight (K z) (K x) (K y) / 2)) := by
  unfold perturb weight
  rw [Finset.sum_div]
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases he : K z i = 0
  · simp [hz i he x, hz i he y]
  let f t := 2 * (1 - t) * K z i + t * (K x i + K y i)
  have hf : Continuous f := by unfold f; fun_prop
  have hh := (tendsto_const_nhds (x := (K x i - K y i) ^ 2)).div
    (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    (show f 0 ≠ 0 by simp [f, he])
  rw [show (K x i - K y i) ^ 2 / K z i / 2 = (K x i - K y i) ^ 2 / f 0
    by simp [f, div_div, mul_comm]]
  exact hh

theorem Comparison.local_bound (h : Comparison K L r) (ha : JointlyAffine K L)
    {z : Θ} (hu : Covers K z) (hv : Covers L z) (x y : Θ) :
    weight (L z) (L x) (L y) ≤ r * weight (K z) (K x) (K y) := by
  have hl : weight (L z) (L x) (L y) / 2 ≤ r * (weight (K z) (K x) (K y) / 2) := by
    refine le_of_tendsto_of_tendsto (perturb_limit hv x y)
      ((perturb_limit hu x y).const_mul r) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
    have hd : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    obtain ⟨a,ka,la⟩ := ha z x t hd
    obtain ⟨b,kb,lb⟩ := ha z y t hd
    have hh := h a b
    rw [perturb_eq _ _ _ _ _ la lb, perturb_eq _ _ _ _ _ ka kb, mul_left_comm r] at hh
    exact le_of_mul_le_mul_left hh (pow_pos ht.1 2)
  linarith only [hl]

theorem covers_anchor [Nonempty Θ] (h : JointlyAffine K L) : ∃ z, Covers K z := by
  classical
  have he (s : Finset A) :
      ∃ z, ∀ i ∈ s, K z i = 0 → ∀ x, K x i = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary Θ,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz⟩ := ih
      by_cases hp : ∀ x, K x i = 0
      · refine ⟨z,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|ht
        · exact fun _ => hp
        exact hz _ ht
      push Not at hp
      obtain ⟨w,hw⟩ := hp
      obtain ⟨u,hu,_⟩ := h z w (1/2) (by constructor <;> norm_num)
      refine ⟨u,fun j hj hj' => ?_⟩
      rw [hu] at hj'
      rcases Finset.mem_insert.mp hj with rfl|ht
      · exact False.elim (hw (by linarith only [hj', (K z).nonneg j, (K w).nonneg j]))
      exact hz _ ht (by linarith only [hj', (K z).nonneg j, (K w).nonneg j])
  obtain ⟨z,hz⟩ := he Finset.univ
  exact ⟨z,fun i => hz i (Finset.mem_univ _)⟩

section Binary

variable {U : Channel Θ Bool ℝ} {v : ℝ}

theorem coin_interior (h : 0 < v) (hu : ∀ x, v ≤ coinVar (U x true)) (x : Θ) :
    0 < U x true ∧ 0 < 1 - U x true := by
  have he := h.trans_le (hu x)
  exact ⟨pos_of_mul_pos_left he (sub_nonneg.mpr ((U x).le_one true)),
    pos_of_mul_pos_right he ((U x).nonneg true)⟩

theorem coin_covers (h : 0 < v) (hu : ∀ x, v ≤ coinVar (U x true)) (z : Θ) :
    Covers U z := by
  obtain ⟨h₁,h₂⟩ := coin_interior h hu z
  intro i hi
  cases i with
  | true => exact False.elim (h₁.ne' hi)
  | false => rw [complement] at hi; exact False.elim (h₂.ne' hi)

theorem coin_weight (h : 0 < v) (hu : ∀ x, v ≤ coinVar (U x true)) (z x y : Θ) :
    weight (U z) (U x) (U y) = (U x true - U y true) ^ 2 / coinVar (U z true) := by
  obtain ⟨h₁,h₂⟩ := coin_interior h hu z
  rw [coinVar, weight, Fintype.sum_bool, complement, complement, complement]
  field_simp
  ring

theorem Comparison.coin_bound (h : Comparison K U r) (ha : JointlyAffine K U)
    (hv : 0 < v) (hu : ∀ x, v ≤ coinVar (U x true)) {z : Θ} (hz : Covers K z) (x y : Θ) :
    (U x true - U y true) ^ 2 ≤ r * coinVar (U z true) * weight (K z) (K x) (K y) := by
  have he := h.local_bound ha hz (coin_covers hv hu z) x y
  rw [coin_weight hv hu, div_le_iff₀ (hv.trans_le (hu z))] at he
  linarith only [he]

end Binary

end Rati.Learning.SampleConversion
