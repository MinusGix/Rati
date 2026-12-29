/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SampleConversion
import Rati.Learning.ThinnedSample

/-!
# The sample cost of independent thinning

If an observation can be generated at rate r and is needed
independently with probability p, then rate p r is sufficient.
The fixed supply exceeds its mean by order square root of the
output size at any fixed tolerance.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real ProbDist

open Filter Topology CountSimulation

variable {Θ A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {M N J : ℕ → ℕ} {q r c : ℝ}

def quota (q c : ℝ) (n : ℕ) := ⌈q * n + c * √n⌉₊

theorem quota_top (hq : 0 < q) (hc : 0 < c) (hn : Tendsto N atTop atTop) :
    Tendsto (fun i => quota q c (N i)) atTop atTop := by
  have ht : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [(ht.const_mul_atTop hq).eventually (eventually_ge_atTop (j:ℝ))] with i hi
  refine (Nat.cast_le (α := ℝ)).mp ?_
  exact hi.trans ((le_add_of_nonneg_right (mul_nonneg hc.le (sqrt_nonneg _))).trans
    (Nat.le_ceil _))

theorem quota_limit (hq : 0 < q) (hc : 0 < c) (hn : Tendsto N atTop atTop) :
    Tendsto (fun i => (quota q c (N i) : ℝ) / N i) atTop (𝓝 q) := by
  have ht : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have he := ((tendsto_const_nhds (x := q)).add
    ((tendsto_sqrt_atTop.comp ht).const_div_atTop c)).add (ht.const_div_atTop 1)
  simp only [add_zero, Function.comp_def] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [le_div_iff₀ (by positivity : 0 < (N i : ℝ))]
    exact (le_add_of_nonneg_right (mul_nonneg hc.le (sqrt_nonneg _))).trans (Nat.le_ceil _)
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < (N i : ℝ) := by positivity
  rw [div_le_iff₀ hp]
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ q * N i + c * √(N i))).le.trans_eq ?_
  have hz := sqrt_pos.mpr hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', add_mul,
    show c / √(N i) * N i = c * √(N i) by
      nth_rw 2 [← sq_sqrt hp.le]
      field_simp]

theorem AtLeast.factor (h : AtLeast M N (r * q))
    (hn : Tendsto N atTop atTop) (hq : 0 < q)
    (hj : Tendsto (fun i => (J i : ℝ) / N i) atTop (𝓝 q)) :
    AtLeast M J r := by
  intro d hd hl
  obtain ⟨s,h₁,h₂⟩ := exists_between (mul_lt_mul_of_pos_right hl hq)
  filter_upwards [h s ((mul_nonneg hd hq.le).trans h₁.le) h₂, hn.eventually
    (eventually_gt_atTop 0), (hj.const_mul d).eventually_lt_const h₁] with i hi hni he
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hni : 0 < (N i : ℝ))] at he
  exact he.trans hi

theorem thinning [DecidableEq C] (K : Channel Θ A ℝ) (L : Channel Θ B ℝ)
    (Q : ProbDist Bool ℝ) (b : C) (f : B → C)
    (hs : ∀ J, Tendsto J atTop atTop → AtLeast M J r → Vanishing K L M J)
    (hq : 0 < Q true) (hn : Tendsto N atTop atTop) (h : AtLeast M N (r * Q true)) :
    Vanishing K (thin Q b f L) M N := by
  intro ε he
  let c := √(2 / ε)
  have hc : 0 < c := by unfold c; positivity
  have he' : 1 / c^2 = ε / 2 := by
    unfold c
    rw [sq_sqrt (by positivity)]
    field_simp
  let J i := quota (Q true) c (N i)
  have hi := hs J (quota_top hq hc hn) (h.factor hn hq (quota_limit hq hc hn))
  filter_upwards [hi (ε / 2) (half_pos he), hn.eventually (eventually_gt_atTop 0)]
    with i hi hni
  have hu := overflow_le Q hc hni (m := J i) (Nat.le_ceil _)
  have ht := hi.trans (relax (overflow Q b f L) hu)
  rwa [he', add_halves] at ht

theorem AtLeast.trans (h : AtLeast M J r) (g : AtLeast J N q) (hq : 0 < q) :
    AtLeast M N (r * q) := by
  intro c hc hl
  obtain ⟨a,h₁,h₂⟩ := exists_between ((div_lt_iff₀ hq).mpr hl)
  have ha := (div_nonneg hc hq.le).trans_lt h₁
  have ht : c / a < q := (div_lt_iff₀ ha).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hq).mp h₁)
  filter_upwards [h a ha.le h₂, g (c/a) (div_nonneg hc ha.le) ht] with i hi hj
  have hh := mul_lt_mul_of_pos_left hj ha
  rw [← mul_assoc, mul_div_cancel₀ _ ha.ne'] at hh
  exact hh.trans hi

theorem AtLeast.growing (h : AtLeast M N r) (hr : 0 < r) (hn : Tendsto N atTop atTop) :
    Tendsto M atTop atTop := by
  have hu : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [h _ (half_pos hr).le (half_lt_self hr),
    (hu.const_mul_atTop (half_pos hr)).eventually (eventually_ge_atTop (j:ℝ))] with i hi hj
  exact Nat.cast_le.mp (hj.trans hi.le)

/-- Factor a tight rate through another growing sample size.
Neither conversion needs a positive fraction of slack. -/
theorem atLeast_product (hn : Tendsto N atTop atTop) (hq : 0 < q) :
    AtLeast M N (r * q) ↔ ∃ J, AtLeast M J r ∧ AtLeast J N q := by
  constructor
  · intro h
    have he := quota_limit hq zero_lt_one hn
    exact ⟨_, h.factor hn hq he, AtLeast.of_converges hn he⟩
  rintro ⟨_, h, g⟩
  exact h.trans g hq

end Rati.Learning.SampleConversion
