/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BlockScale
import RatiSLT.BlockRecurrence

/-! # A law of the iterated logarithm under adaptive discount probes

At the fair signal, on the event of unbounded information, both
directions attain the sharp leading scale infinitely often. The
information schedule can be chosen predictably from the actions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {M ε β : ℝ}
variable {c : ℝ}

def reverse (H : ProbePlan) : ProbePlan := ⟨fun n a => -H.pick n a⟩

theorem Bounded.reverse (hb : H.Bounded) : H.reverse.Bounded := by
  intro n a
  change |-H.pick n a| ≤ 1
  rw [abs_neg]
  exact hb n a

theorem reverse_time (H : ProbePlan) (X : ℕ → Ω → Bool) :
    H.reverse.timePath X = H.timePath X := by
  funext n ω'
  simp only [timePath, clock, info, strength, probes, reverse, neg_sq]

theorem reverse_score (H : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    H.reverse.scorePath 0 X n ω = -H.scorePath 0 X n ω := by
  simp only [scorePath, residual, score, scoreTerm, probes, reverse, mul_zero, Real.tanh_zero,
    sub_zero, neg_mul, Finset.sum_neg_distrib]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem Follows.reverse (hx : Follows P H 0 X) : Follows P H.reverse 0 X := by
  intro n
  have he : H.reverse.law 0 n = H.law 0 n := by ext a; exact null_eq _ _ a
  rw [he]
  exact hx n

theorem Follows.ae_positive (hx : Follows P H 0 X) (hb : H.Bounded)
    (hc : c ∈ Ioo (0 : ℝ) (Real.sqrt 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => H.timePath X n ω) atTop atTop →
      ∃ᶠ n in atTop, c * lilScale (H.timePath X n ω) < H.scorePath 0 X n ω := by
  obtain ⟨β, ε, hβ, hε, ha, hg⟩ := block_parameters hc
  obtain ⟨r, hr, h₁, h₂⟩ := block_ratio hε
  have hp := endpoint_gap hr hε hc.1 h₁ h₂ hg
  filter_upwards [hx.ae_lil_upper, hx.ae_excursions hb hr hβ hε ha] with ω hu he ht
  have hL : LILUpper (fun n => H.scorePath 0 X n ω) (fun n => H.timePath X n ω) := hu ht
  have hu' := hL.eventual (show Real.sqrt 2 < 2 by
    rw [Real.sqrt_lt zero_le_two zero_le_two]; norm_num)
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu'.and h)
  have hl := (tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_ge_atTop (H.timePath X N ω + 1))
  obtain ⟨j, hj, hs, hj'⟩ := (he.and_eventually (hp.and hl)).exists
  have hr' : r ^ j < r ^ (j + 1) := sub_pos.mp (width_pos hr j)
  obtain ⟨i, hi⟩ := exists_hit ht (r ^ j)
  obtain ⟨k, hk⟩ := exists_hit ht (r ^ (j + 1))
  have hm := H.time_mono X ω
  have hi' : H.timePath X N ω < r ^ j := (lt_add_one _).trans_le hj'
  have h₃ := (hN i ((hi.before hm N).mp hi').le).1
  have h₄ := le_of_not_gt (hN k ((hk.before hm N).mp (hi'.trans hr')).le).2
  have h₂i := (H.time_ge X N ω).trans hi'.le
  have h₅ := hs _ _ (H.time_ge X i ω) (hb.overshoot h₂i hi)
    (H.time_ge X k ω) (hb.overshoot (h₂i.trans hr'.le) hk)
  exact h₅.not_ge ((hj i k hi hk).trans (by
    rw [sub_eq_add_neg]
    exact add_le_add h₄ ((neg_le_abs _).trans h₃)))

theorem Follows.ae_lil_positive (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, Tendsto (fun n => H.timePath X n ω) atTop atTop →
      LILPositive (fun n => H.scorePath 0 X n ω) (fun n => H.timePath X n ω) := by
  have hh := ae_all_iff.mpr fun r : {q : ℚ // (q : ℝ) ∈ Ioo 0 (Real.sqrt 2)} =>
    hx.ae_positive hb r.property
  filter_upwards [hh] with ω hω ht c hc
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc.2
  refine (hω ⟨q, hc.1.trans hq, hq'⟩ ht).mono fun n hn => ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq.le (lilScale_nonneg _)) hn

theorem Follows.ae_lil (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, Tendsto (fun n => H.timePath X n ω) atTop atTop →
      HasLIL (fun n => H.scorePath 0 X n ω) (fun n => H.timePath X n ω) := by
  have hn := hx.reverse.ae_lil_positive hb.reverse
  simp only [reverse_time, reverse_score] at hn
  filter_upwards [hx.ae_lil_upper, hx.ae_lil_positive hb, hn] with ω hu hp hm ht
  exact ⟨ht, hu ht, hp ht, hm ht⟩

end Rati.SLT.DiscountProbe.ProbePlan
