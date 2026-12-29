/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchIdentification
import RatiSLT.BatchVoteTable
import Rati.Learning.BinaryVector

/-!
# The effective number of noisy reports at each order

The raw panel size is replaced by the sum of the channel strengths.
One fixed deterministic question per stage attains the resulting
threshold for each individual moment.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

def Schedule.individual (S : Schedule) : Sequence Population (fun i => Row (S.m i)) :=
  fun i => (records (S.m i) (S.d i)).population

abbrev Links (S : Schedule) (Y : ℕ → Type*) [∀ i, Fintype (Y i)] :=
  ∀ i, Fin (S.N i) → Channel Bool (Y i) ℝ

/-- The number of people is discounted by the strength of each link
and by one factor of capped within-record information per order. -/
def LinkEnough (S : Schedule) {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    (L : Links S Y) (k : ℕ) : Prop :=
  Tendsto (fun i => BinaryLink.total (L i) * min 1 (info (S.m i) (S.d i)) ^ k) atTop atTop

def LinkAvailable (S : Schedule) {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    (L : Links S Y) (k : ℕ) : Prop :=
  (∀ᶠ i in atTop, k ≤ S.m i) ∧ LinkEnough S L k

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k : ℕ}

theorem LinkEnough.lower (h : LinkEnough S L k) {j : ℕ} (hj : j ≤ k) : LinkEnough S L j := by
  refine tendsto_atTop_mono (fun i => ?_) h
  have hn : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (le_min zero_le_one hn) (min_le_left _ _) hj) (total_nonneg _)

theorem LinkAvailable.lower (h : LinkAvailable S L k) {j : ℕ} (hj : j ≤ k) :
    LinkAvailable S L j := ⟨h.1.mono fun _ hi => hj.trans hi, h.2.lower hj⟩

theorem LinkEnough.grows (h : LinkEnough S L k) :
    Tendsto (fun i => BinaryLink.total (L i)) atTop atTop := by
  simpa [LinkEnough] using h.lower (Nat.zero_le k)

theorem linkEnough_iff :
    LinkEnough S L k ↔ Tendsto (fun i => BinaryLink.total (L i)) atTop atTop ∧
      Tendsto (fun i => BinaryLink.total (L i) * info (S.m i) (S.d i) ^ k) atTop atTop := by
  constructor
  · intro h
    refine ⟨h.grows, tendsto_atTop_mono (fun i => ?_) h⟩
    have hp : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min zero_le_one hp) (min_le_right _ _) k) (total_nonneg _)
  rintro ⟨ht, h⟩
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop b), h.eventually (eventually_ge_atTop b)]
    with i hi hi'
  rcases le_total 1 (info (S.m i) (S.d i)) with hu | hu
  · rw [min_eq_left hu, one_pow, mul_one]
    exact hi
  rw [min_eq_right hu]
  exact hi'

theorem LinkAvailable.calibrated (h : LinkAvailable S L k) (hs : Vanishing S) (hk : 0 < k) :
    Calibrated L S.individual (moment k) := by
  intro ε hε B _
  let u := min (1 / 4 : ℝ) (ε / (3 ^ k * 4))
  have hu : u ∈ Ioc (0 : ℝ) (1 / 4) := ⟨by unfold u; positivity, min_le_left _ _⟩
  have he : 3 ^ k * (4 * u) ≤ ε := by
    have t := (le_div_iff₀ (show (0 : ℝ) < 3 ^ k * 4 by positivity)).mp
      (show u ≤ ε / (3 ^ k * 4) from min_le_right _ _)
    linarith only [t]
  let C := (u ^ 2 / (6 * k)) ^ k
  have hC : 0 < C := by have := hu.1; unfold C; positivity
  filter_upwards [h.1, hs.positive, hs.limit.eventually_lt_const hu.1,
    h.2.eventually (eventually_ge_atTop (B / C))] with i hm hd hd' hb
  obtain ⟨b, a, ha, e, v⟩ := vote_table hk hm hd hu hd'.le
  refine ⟨b, a, ha, ?_, fun μ => (v μ).trans he⟩
  have ht := (div_le_iff₀ hC).mp hb
  rw [mul_assoc, mul_comm _ C] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left e (total_nonneg _))

theorem LinkAvailable.readable (h : LinkAvailable S L k) (hs : Vanishing S) (hk : 0 < k) :
    Readable L S.individual (moment k) :=
  readable_of_bias (h.calibrated hs hk)

end Rati.SLT.DiscountProbe.FreshPanel
