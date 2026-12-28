/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMonitor

/-!
# Exponential tails for the rational monitor

A fixed positive margin eventually suffices. The check number grows
logarithmically in sample size and the requested precision grows
logarithmically in that number.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority Filter Topology Classification

/-- The confidence radius at successive checks tends to zero. -/
theorem wide_limit (d k : ℕ) :
    Tendsto (fun j => wide d (2^j) (Dyadic.exponent k j)) atTop (𝓝 0) := by
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 2 by norm_num)
  have ht := ((h0.const_mul (2 * d + 3 : ℝ)).add (Dyadic.exponent_sublinear k)).const_mul 9
  simp only [pow_zero,mul_zero,add_zero] at ht
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  exact Eventually.of_forall fun j => by unfold wide radius; push_cast; ring_nf

theorem enough_limit (d k : ℕ) :
    ∀ᶠ j in atTop, 9 * (2 * d + Dyadic.exponent k j + 3) ≤ 2^j := by
  filter_upwards [(wide_limit d k).eventually_le_const one_pos] with j hj
  rw [wide,radius,Real.sqrt_le_one,div_le_one (by positivity)] at hj
  exact_mod_cast hj

theorem noiseFailure_geometric (X : Type) [Fintype X] {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, noiseFailure X n ε ≤ b^n := by
  have ht := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < ε ^ 2 / 9))
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  refine ⟨b,⟨(Real.exp_pos _).trans hb,hb'⟩,?_⟩
  filter_upwards [smaller_powers (c := 6 * 4 ^ Fintype.card X)
    (Real.exp_pos _).le hb] with n hn
  unfold noiseFailure
  rw [show -(n : ℝ) * ε^2 / 9 = n * (-(ε^2 / 9)) by ring,Real.exp_nat_mul]
  exact hn.le

/-- Eventually a whole interval around the true noise lies on a
single side of the enclosure. -/
def Clears (windows : ℕ → Window) (p : ℝ) :=
  ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ᶠ j in atTop,
    p + 2 * ε ≤ (windows j).lo ∨ ((windows j).hi : ℝ) + 2 * ε ≤ p

variable {X : Type} [Fintype X] [DecidableEq X] {windows : ℕ → Window} {p : ℝ}

theorem clears_of_limit {l u : ℝ}
    (hl : Tendsto (fun j => ((windows j).lo : ℝ)) atTop (𝓝 l))
    (hu : Tendsto (fun j => ((windows j).hi : ℝ)) atTop (𝓝 u))
    (hp : p < l ∨ u < p) : Clears windows p := by
  rcases hp with hp | hp
  · let ε := min ((l-p)/4) 1
    have he : 0 < ε := lt_min (by linarith only [hp]) one_pos
    have ht : p + 2 * ε < l := by linarith only [hp,show ε ≤ (l-p)/4 from min_le_left _ _]
    exact ⟨ε,⟨he,min_le_right _ _⟩,(hl.eventually_const_le ht).mono fun _ h => .inl h⟩
  let ε := min ((p-u)/4) 1
  have he : 0 < ε := lt_min (by linarith only [hp]) one_pos
  have ht : u < p - 2 * ε := by linarith only [hp,show ε ≤ (p-u)/4 from min_le_left _ _]
  exact ⟨ε,⟨he,min_le_right _ _⟩,(hu.eventually_le_const ht).mono fun _ h =>
    .inr (le_sub_iff_add_le.mp h)⟩

theorem inspect_tail (P : Population X) (hp : Clears windows P.n.p) (k : ℕ) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ j in atTop, ((reportChannel X P).iid (2^j)).chance
      (fun w => inspect windows k j w ≠ some (maskAnswer P)) ≤ b^(2^j : ℕ) := by
  obtain ⟨ε,hε,hp⟩ := hp
  obtain ⟨b,hb,he⟩ := noiseFailure_geometric X hε.1
  have ht : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  refine ⟨b,hb,?_⟩
  filter_upwards [hp,ht.eventually he,enough_limit (Fintype.card X) k,
    (wide_limit (Fintype.card X) k).eventually_le_const hε.1] with j hj hg hn hr
  rw [Population.sample]
  refine le_trans ?_ ((noise_tail (2^j) P.valid (Ioc_subset_Icc_self hε)).trans hg)
  apply chance_mono
  intro w hw
  obtain ⟨a,ha⟩ := (ones (2^j)).winner_exists (inputs (reports P.x ∘ w))
  obtain ⟨best,eq⟩ := sample_fit P.x w ha
  refine ⟨_,best,?_⟩
  rw [eq]
  by_contra! close
  have h := (windows j).definite (n := P.n) hn hr hj close
  apply hw
  rw [inspect,Window.test_eq]
  exact Verdict.correct P h.1 h.2

variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem monitor_correct (P : Population X) (hp : Clears windows P.n.p) (k : ℕ) :
    ((monitor windows k).correct (some (maskAnswer P))).Exponential (reportChannel X P) := by
  obtain ⟨b,hb,ht⟩ := inspect_tail P hp k
  exact ⟨Real.sqrt b,⟨Real.sqrt_pos.mpr hb.1,by simpa using Real.sqrt_lt_sqrt hb.1.le hb.2⟩,
    Dyadic.hold_tail _ none (F := inspect windows k) (P := fun a => a ≠ some (maskAnswer P)) hb ht⟩

theorem monitor_answers (P : Population X) (hp : Clears windows P.n.p) (k : ℕ) :
    (monitor windows k).answers.Exponential (reportChannel X P) :=
  (monitor_correct P hp k).mono fun _ _ he => by
    rw [Decision.answers,show monitor windows k _ _ = _ from he]
    simp

theorem monitor_fixed (P : Population X) (hp : P.n.p < low ∨ (high : ℝ) < P.n.p) (k : ℕ) :
    (monitor (fun _ => fixed) k).answers.Exponential (reportChannel X P) :=
  monitor_answers (windows := fun _ => fixed) P
    (clears_of_limit (windows := fun _ => fixed) (l := low) (u := high)
      tendsto_const_nhds tendsto_const_nhds hp) k

end Rati.Condensation.NoisyParity.Refined.Fit
