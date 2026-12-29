/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SampleConversion

/-!
# Converting an unbiased score to independent coin samples

Suppose the score has the desired success probability as its
mean. Its variance relative to a real coin sets an achievable
asymptotic conversion rate. The coin variance must stay bounded
away from zero. The result includes the limiting rate itself.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real ProbDist

open Filter Topology CountSimulation

variable {Θ A : Type*} [Fintype A] {v r δ : ℝ} {a b : ℕ}
    {K : Channel Θ A ℝ} {L : Channel Θ Bool ℝ} {M N : ℕ → ℕ}

theorem proportions (hr : 0 < r) (hd : 0 < δ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (↑(a + 2 : ℕ) : ℝ) < r * b ∧
      r * b ≤ (1 + δ) * a := by
  let d := r / (1 + δ)
  have hu : 0 < d := by unfold d; positivity
  have hl : d < r := div_lt_self hr (by linarith)
  obtain ⟨b,hb⟩ := exists_nat_gt (3 / (r-d))
  have hp : 0 < (b:ℝ) := lt_trans (div_pos (by norm_num) (sub_pos.mpr hl)) hb
  have hb' := (div_lt_iff₀ (sub_pos.mpr hl)).mp hb
  refine ⟨⌈d * b⌉₊, b, Nat.ceil_pos.mpr (mul_pos hu hp),
    Nat.cast_pos.mp hp, ?_, ?_⟩
  · push_cast
    linarith only [hb', Nat.ceil_lt_add_one (mul_pos hu hp).le]
  have he : (1 + δ) * d = r := mul_div_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (Nat.le_ceil (d*b))
    (by positivity : 0 ≤ 1 + δ), congrArg (fun u : ℝ => u * b) he]

theorem gap_bound (P : ProbDist A ℝ) (f : A → ℝ) (ha : 0 < a)
    (hd : 0 ≤ δ) (hp : r * b ≤ (1 + δ) * a)
    (hu : coinVar (P.expect f) ∈ Icc (0 : ℝ) 1)
    (hs : spread P f ≤ r * coinVar (P.expect f)) :
    -(b * δ) ≤ gap P f a b := by
  rw [gap, le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (a:ℝ))]
  have hn : 0 ≤ (b:ℝ) * coinVar (P.expect f) := mul_nonneg (Nat.cast_nonneg _) hu.1
  have hx := mul_le_mul_of_nonneg_right hu.2
    (by positivity : 0 ≤ (b:ℝ) * δ * a)
  linarith only [hx, mul_le_mul_of_nonneg_right hp hn,
    mul_le_mul_of_nonneg_left hs (sq_nonneg (b:ℝ))]

/-- The count, after pilot variance correction, is enough for
simulating every later use of the coin sample. -/
theorem coins (f : A → ℝ) (hr : 0 < r) (hv : 0 < v)
    (hm : ∀ x, (K x).expect f = L x true)
    (hq : ∀ x, v ≤ coinVar (L x true))
    (hs : ∀ x, spread (K x) f ≤ r * coinVar (L x true))
    (hN : Tendsto N atTop atTop) (h : AtLeast M N r) :
    Vanishing K L M N := by
  intro ε he
  have hz : 0 < 3 / √v + 2 := by positivity
  obtain ⟨t,ht,hε⟩ := exists_between (div_pos he hz)
  have hu := (lt_div_iff₀' hz).mp hε
  obtain ⟨a,b,ha,hb,hl,hp⟩ := proportions hr (pow_pos ht 3)
  refine h.blocks hN hb hl (large_blocks K L f ha hb ht hu ?_ hm hv hq)
  intro x
  apply gap_bound _ _ ha (by positivity) hp
  · rw [hm]
    refine ⟨hv.le.trans (hq x), ?_⟩
    unfold coinVar
    nlinarith only [sq_nonneg (L x true - 1/2)]
  rw [hm]
  exact hs x

end Rati.Learning.SampleConversion
