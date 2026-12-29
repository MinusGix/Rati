/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountLimit

/-!
# Asymptotic rates for converting independent samples

A rate is a lower bound on the limiting input per requested
output. Use inequalities on counts so the formulation also works
when the ratios have no limit.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real ProbDist

open Filter Topology CountSimulation

variable {Θ A B : Type*} [Fintype A] [Fintype B]
    {K : Channel Θ A ℝ} {L : Channel Θ B ℝ} {M N : ℕ → ℕ} {r : ℝ}

/-- Eventual sample inequalities at every strictly smaller nonnegative rate. -/
def AtLeast (M N : ℕ → ℕ) (r : ℝ) :=
  ∀ c : ℝ, 0 ≤ c → c < r → ∀ᶠ i in atTop, c * N i < M i

/-- Approximation uniformly in the state, in joint total variation. -/
def Vanishing (K : Channel Θ A ℝ) (L : Channel Θ B ℝ) (M N : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (K.iid (M i)).Simulates (L.iid (N i)) ε

theorem vanishing_iff :
    Vanishing K L M N ↔ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, (K.iid (M i)).Simulates (L.iid (N i)) (e i) := by
  constructor
  · intro h
    let S (i : ℕ) := {ε : ℝ | 0 ≤ ε ∧ (K.iid (M i)).Simulates (L.iid (N i)) ε}
    have hb (i) : BddBelow (S i) := ⟨0, fun e he => he.1⟩
    have hn : ∀ᶠ i in atTop, (S i).Nonempty :=
      (h 1 zero_lt_one).mono fun i hi => ⟨1, zero_le_one, hi⟩
    have ht : Tendsto (fun i => sInf (S i)) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hc => ?_⟩
      · exact hn.mono fun i hi => ha.trans_le (le_csInf hi fun _ he => he.1)
      exact (h (b/2) (half_pos hc)).mono fun i hi =>
        (csInf_le (hb i) (show b/2 ∈ S i from ⟨(half_pos hc).le, hi⟩)).trans_lt
          (half_lt_self hc)
    have hu : Tendsto (fun i : ℕ => (1:ℝ) / (i + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun i => sInf (S i) + 1 / (i+1), by simpa using ht.add hu, ?_⟩
    filter_upwards [hn] with i hi
    obtain ⟨e,he,hl⟩ := exists_lt_of_csInf_lt hi
      (show sInf (S i) < sInf (S i) + 1 / (i+1) from lt_add_of_pos_right _ (by positivity))
    exact relax he.2 hl.le
  rintro ⟨e,he,h⟩ ε hε
  filter_upwards [h, he.eventually_le_const hε] with i hi h'
  exact relax hi h'

theorem AtLeast.of_converges (hN : Tendsto N atTop atTop)
    (hr : Tendsto (fun i => (M i : ℝ) / N i) atTop (𝓝 r)) : AtLeast M N r := by
  intro c _ hc
  filter_upwards [hN.eventually (eventually_gt_atTop 0), hr.eventually_const_lt hc] with i hn hi
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (N i:ℝ))).mp hi

theorem Vanishing.trans {C : Type*} [Fintype C] {F : Channel Θ C ℝ} {J : ℕ → ℕ}
    (h : Vanishing K L M N) (g : Vanishing L F N J) : Vanishing K F M J := by
  intro ε he
  filter_upwards [h (ε/2) (half_pos he), g (ε/2) (half_pos he)] with i hi hj
  simpa only [add_halves] using hi.trans hj

/-- Remove block divisibility restrictions by discarding a suffix.
Both kinds of rounding are absorbed by strict rate slack. -/
theorem AtLeast.blocks (h : AtLeast M N r) (hN : Tendsto N atTop atTop)
    {a b : ℕ} (hb : 0 < b) (ha : (a : ℝ) < r * b) {ε : ℝ}
    (he : ∀ᶠ j : ℕ in atTop, (K.iid (j * a)).Simulates (L.iid (j * b)) ε) :
    ∀ᶠ i in atTop, (K.iid (M i)).Simulates (L.iid (N i)) ε := by
  have hb' : 0 < (b:ℝ) := by positivity
  let d := (a : ℝ) / b
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨c,hc,hcr⟩ := exists_between ((div_lt_iff₀ hb').mpr ha)
  have hh : Tendsto (fun i => N i / b + 1) atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (j * b))] with i hi
    exact ((Nat.le_div_iff_mul_le hb).mpr hi).trans (Nat.le_succ _)
  have hn : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hh.eventually he, h c (hd.trans hc.le) hcr,
    (hn.const_mul_atTop (sub_pos.mpr hc)).eventually (eventually_ge_atTop (a : ℝ))]
    with i hi hm hx
  refine resize hi ?_ (by rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hb).le)
  have hu : (↑(N i / b) : ℝ) * b ≤ N i := by exact_mod_cast Nat.div_mul_le_self (N i) b
  have hv : d * b = a := div_mul_cancel₀ _ hb'.ne'
  have hs : (↑(N i / b) : ℝ) * a ≤ d * N i := by
    rw [← hv]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu hd
  change (a : ℝ) ≤ (c - d) * N i at hx
  have hi' : (↑(N i / b) + 1 : ℝ) * a ≤ M i := by linarith only [hx, hm, hs]
  exact_mod_cast hi'

/-- Compare fixed input and output counts per block. -/
theorem atLeast_multiples {a b : ℕ} (hb : 0 < b) :
    AtLeast (fun n => n * a) (fun n => n * b) r ↔ r * b ≤ a := by
  have hp : 0 < (b : ℝ) := by positivity
  constructor
  · intro h
    by_contra! hh
    let c := (a:ℝ) / b
    have hc : c < r := (div_lt_iff₀ hp).mpr hh
    obtain ⟨n,hn⟩ := (h c (by unfold c; positivity) hc).exists
    rw [Nat.cast_mul, Nat.cast_mul, mul_left_comm c, show c * b = a from
      div_mul_cancel₀ _ hp.ne'] at hn
    exact lt_irrefl _ hn
  intro h c _ hc
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_mul, Nat.cast_mul, mul_left_comm c]
  exact mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_right hc hp).trans_le h)
    (Nat.cast_pos.mpr hn)

theorem growing_multiples {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => n * b) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hb) tendsto_id

end Rati.Learning.SampleConversion
