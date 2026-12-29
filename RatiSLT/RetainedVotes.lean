/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RetainedTests

/-!
# Deterministic questions with evidence at the right scale

On a long enough record use a parity of block majorities.
Otherwise an odd order uses one sign and an even order the
agreement of two signs. These short questions exploit the
changing mismatch across the retained panels.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k j : ℕ} {μ ν : Population}

variable {m : ℕ} {d u ε : ℝ}

theorem signal_det (S : Schedule) (b : ∀ i, Row (S.m i) → Bool) (i : ℕ) (μ : Population) :
    BinaryLink.signal S.individual (fun j => Channel.ofDet (b j)) i μ =
      voteMean (S.d i) (b i) μ := by
  simp only [BinaryLink.signal, Schedule.individual, signedMean, voteMean, ProbDist.bind_apply,
    Channel.ofDet_apply, ProbDist.map_apply, mul_ite, mul_one, mul_zero]
  simp only [eq_comm (a := true)]

theorem linked_table (hm : j ≤ m) :
    ∃ b : Row m → Bool, ∀ d μ, voteMean d b μ = linkedMoment d j μ := by
  obtain ⟨b, hb⟩ := parity_table (s := 1) (k := j) (by decide) (by simpa using hm)
  have he (w : Row 1) : vote (s := 1) (by decide) w = w 0 := by
    simp only [vote, tally, Fin.sum_univ_one]
    cases h : w 0 <;> norm_num [DiscountProbe.sign, h]
  have hv (z : ℝ) : ((choice z).iid 1).expect (fun w => DiscountProbe.sign (w 0)) =
      tanh z := by
    rw [ProbDist.iid, ProbDist.expect_pi_eval (fun _ : Fin 1 => choice z) 0 DiscountProbe.sign,
      expect_sign]
  refine ⟨b, fun d μ => ?_⟩
  rw [voteMean_sign, population, average_expect]
  change (∫ x, ((choice (d * x.val)).iid m).expect _ ∂(μ : Measure Signal)) = _
  simp_rw [hb, he, hv]
  rfl

/-- The same table at a given stage serves all pairs whose gap
exceeds the chosen tolerance. -/
private def Suitable (k : ℕ) (u ε d : ℝ) (b : Row m → Bool) :=
  (k ≤ m → ∃ a > 0, (u ^ 2 / (6 * k)) ^ k * min 1 (info m d) ^ k ≤ a ^ 2 ∧
    ∀ μ, |voteMean d b μ / a - moment k μ| ≤ ε) ∧
  (width k ≤ m → m < k → ∀ μ, voteMean d b μ = linkedMoment d (width k) μ)

private theorem suitable (hk : 0 < k) (m : ℕ) (hd : 0 < d)
    (hu : u ∈ Ioc (0 : ℝ) (1 / 4)) (hd' : d ≤ u) (he : 3 ^ k * (4 * u) ≤ ε) :
    ∃ b : Row m → Bool, Suitable k u ε d b := by
  by_cases hm : k ≤ m
  · obtain ⟨b, a, ha, hb, ht⟩ := vote_table hk hm hd hu hd'
    exact ⟨b, fun _ => ⟨a, ha.1, hb, fun μ => (ht μ).trans he⟩,
      fun _ hn => (hn.not_ge hm).elim⟩
  by_cases hw : width k ≤ m
  · obtain ⟨b, hb⟩ := linked_table hw
    exact ⟨b, fun h => (hm h).elim, fun _ _ => hb d⟩
  exact ⟨fun _ => false, fun h => (hm h).elim, fun h => (hw h).elim⟩

private theorem long_gap {x y a M T : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hx : |x / a - M| ≤ ε) (hy : |y / a - T| ≤ ε) (h : 3 * ε < |M - T|) :
    ε ^ 2 * a ^ 2 ≤ (x - y) ^ 2 := by
  rw [← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_of_pos (mul_pos hε ha), ← le_div_iff₀ ha, ← abs_of_pos ha,
    ← abs_div, sub_div]
  rcases abs_cases (M - T) with hs | hs
  · exact le_trans (by linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]) (le_abs_self _)
  exact le_trans (by linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]) (neg_le_abs _)

/-- One deterministic sequence at each order and tolerance.
There is no common lower bound on the constant across pairs. -/
theorem retained_votes (hs : Vanishing S) (L : Links S Y) (hk : 0 < k) (hε : 0 < ε) :
    ∃ b : ∀ i, Row (S.m i) → Bool, ∀ μ ν, 3 * ε < |moment k μ - moment k ν| →
      ∃ c > 0, ∀ᶠ i in atTop, c * linkWeight S L k i ≤ BinaryLink.total (L i) *
        (voteMean (S.d i) (b i) μ - voteMean (S.d i) (b i) ν) ^ 2 := by
  let u := min (1 / 4 : ℝ) (ε / (3 ^ k * 4))
  have hu : u ∈ Ioc (0 : ℝ) (1 / 4) := ⟨by unfold u; positivity, min_le_left _ _⟩
  have he : 3 ^ k * (4 * u) ≤ ε := by
    have e := (le_div_iff₀ (show (0 : ℝ) < 3 ^ k * 4 by positivity)).mp
      (show u ≤ ε / (3 ^ k * 4) from min_le_right _ _)
    linarith only [e]
  have hex (i : ℕ) : ∃ b : Row (S.m i) → Bool,
      0 < S.d i ∧ S.d i ≤ u → Suitable k u ε (S.d i) b := by
    by_cases hd : 0 < S.d i ∧ S.d i ≤ u
    · obtain ⟨b, hb⟩ := suitable hk (S.m i) hd.1 hu hd.2 he
      exact ⟨b, fun _ => hb⟩
    exact ⟨fun _ => false, fun h => (hd h).elim⟩
  choose b hb using hex
  refine ⟨b, fun μ ν hn => ?_⟩
  have hne : moment k μ ≠ moment k ν :=
    sub_ne_zero.mp (abs_pos.mp ((by positivity : 0 < 3 * ε).trans hn))
  obtain ⟨c, hc, ht⟩ := parity_contrast hne
  let C := min (ε ^ 2 * (u ^ 2 / (6 * k)) ^ k) (c ^ 2 / (k : ℝ) ^ k)
  refine ⟨C, by have := hu.1; unfold C; positivity, ?_⟩
  filter_upwards [hs.right.eventually ht, hs.positive, hs.limit.eventually_lt_const hu.1]
    with i hi hd hd'
  have hh := hb i ⟨hd, hd'.le⟩
  have hv : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
  have hw := total_nonneg (L i)
  unfold linkWeight
  split
  · rename_i hm
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hw
    by_cases hj : k ≤ S.m i
    · obtain ⟨a, ha, hl, hx⟩ := hh.1 hj
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans
        (long_gap ha hε (hx μ) (hx ν) hn)
    rw [hh.2 hm (lt_of_not_ge hj), hh.2 hm (lt_of_not_ge hj)]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (short_gap_bound hk (lt_of_not_ge hj) hd hc hi)
  rw [mul_zero]
  positivity

end Rati.SLT.DiscountProbe.FreshPanel
