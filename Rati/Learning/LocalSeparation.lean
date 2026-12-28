/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ConsistentLearning

/-!
# An obstruction to exponential accuracy at a single law

A nearby rival with the same support forces errors at the
original law. This works for *every* consistent procedure,
including randomized ones. A change of support can instead be
detected by the occurrence of a new outcome.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {N : ℕ} {b t : ℝ}

def SameSupport (p q : ProbDist E ℝ) : Prop := ∀ e, p e = 0 ↔ q e = 0

/-- Within the observed support the answer is locally constant. -/
def SeparatedAt (K : Channel Θ E ℝ) (f : Θ → A) (θ : Θ) : Prop :=
  ∃ d > 0, ∀ u, SameSupport (K θ) (K u) →
    dist (K θ).prob (K u).prob < d → f θ = f u

def ExponentialAt (K : Channel Θ E ℝ) (f : Θ → A) (C : Procedure E A) (θ : Θ) : Prop :=
  ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ N in atTop, 1 - b^N ≤ (C N).response (K θ).prob (f θ)

/-- A pointwise lower bound on the one-letter likelihood ratio
passes to every answer on an independent sample. -/
theorem Rule.response_compare (C : Rule (Fin N → E) A)
    {p q : ProbDist E ℝ} (a : A) (ht : 0 ≤ t) (h : ∀ e, t * q e ≤ p e) :
    t ^ N * C.response q.prob a ≤ C.response p.prob a := by
  unfold Rule.response
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (C.nonneg w a)
  have l := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => mul_nonneg ht (q.nonneg (w i))) (fun i _ => h (w i))
  simpa [Finset.prod_mul_distrib] using l

theorem smaller_powers {c : ℝ} (ht : 0 ≤ t) (hb : t < b) :
    ∀ᶠ N : ℕ in atTop, c * t ^ N < b ^ N := by
  have bp := ht.trans_lt hb
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ht bp.le)
    ((div_lt_one bp).mpr hb)).const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds one_pos)] with n hn
  change c * (t / b)^n < 1 at hn
  rw [div_pow,← mul_div_assoc,div_lt_one (pow_pos bp _)] at hn
  exact hn

theorem support_comparison (p : ProbDist E ℝ) (ht : t < 1) :
    ∃ d > 0, ∀ q : ProbDist E ℝ, SameSupport p q → dist p.prob q.prob < d →
      ∀ e, t * q e ≤ p e := by
  have hu : ∀ᶠ v : E → ℝ in 𝓝 p.prob, ∀ e, p e ≠ 0 → t * v e < p e := by
    apply eventually_all.mpr
    intro e
    by_cases h : p e = 0
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have ho : IsOpen {v : E → ℝ | t * v e < p e} :=
      isOpen_lt (continuous_const.mul (continuous_apply e)) continuous_const
    exact (ho.eventually_mem (show p.prob ∈ _ from
      mul_lt_of_lt_one_left (lt_of_le_of_ne' (p.nonneg e) h) ht)).mono fun _ hv _ => hv
  obtain ⟨d,hd,hle⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨d,hd,fun q hs hq e => ?_⟩
  by_cases h : p e = 0
  · rw [(hs e).mp h,mul_zero,h]
  exact (hle (Metric.mem_ball.mpr (by rw [dist_comm]; exact hq)) e h).le

variable {K : Channel Θ E ℝ} {f : Θ → A} {C : Procedure E A} {θ : Θ}

/-- If different answers accumulate at the law on the same support,
the error eventually exceeds *every* fixed exponential. -/
theorem Consistent.slow (h : Consistent K f C) (hs : ¬ SeparatedAt K f θ)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ N in atTop, (C N).response (K θ).prob (f θ) < 1 - b^N := by
  obtain ⟨t,hbt,ht⟩ := exists_between hb.2
  obtain ⟨d,hd,hdq⟩ := support_comparison (K θ) ht
  unfold SeparatedAt at hs
  push Not at hs
  obtain ⟨u,hu,hdu,he⟩ := hs d hd
  filter_upwards [smaller_powers (c := 2) hb.1.le hbt,
    (h u).eventually_const_le (show (1 : ℝ) / 2 < 1 by norm_num)] with N hN hq
  have ht0 := (hb.1.trans hbt).le
  have hl := (mul_le_mul_of_nonneg_left hq (pow_nonneg ht0 N)).trans
    ((C N).response_compare (f u) ht0 (hdq _ hu hdu))
  linarith only [hN,hl,(C N).response_pair (K θ) he]

theorem Consistent.separated (h : Consistent K f C) (he : ExponentialAt K f C θ) :
    SeparatedAt K f θ := by
  by_contra hs
  obtain ⟨_,hb,hb'⟩ := he
  obtain ⟨_,h1,h2⟩ := ((h.slow hs hb).and hb').exists
  exact h1.not_ge h2

end Rati.Learning.Classification
