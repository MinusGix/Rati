/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryAnytime

/-! # Combining disjoint positions on a binary history

A capital process is a nonnegative likelihood ratio, possibly
with unnormalized initial value. A product preserves fairness if
at most one factor trades at each node. The active factor can
depend on the entire history.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {D : (n : ℕ) → ProbDist (Row n) ℝ}
  {p f g : Weight} {B : ℕ → Weight} {n k m : ℕ}

def Inactive (f : Weight) (n : ℕ) (a : Row n) :=
  ∀ b, f (n + 1) (follow a b) = f n a

def Separate (B : ℕ → Weight) :=
  ∀ i j, i ≠ j → ∀ n a, Inactive (B i) n a ∨ Inactive (B j) n a

structure Capital (p f : Weight) : Prop where
  nonneg : ∀ n a, 0 ≤ f n a
  fair : ∀ n a, p (n + 1) (follow a true) * f (n + 1) (follow a true) +
    p (n + 1) (follow a false) * f (n + 1) (follow a false) = p n a * f n a

theorem Capital.weight (hp : Coherent p) (hf : Capital p f) :
    Coherent (fun n a => p n a * f n a) :=
  ⟨fun n a => mul_nonneg (hp.nonneg n a) (hf.nonneg n a), hf.fair⟩

theorem Capital.mul (hf : Capital p f) (hg : Capital p g)
    (h : ∀ n a, Inactive f n a ∨ Inactive g n a) :
    Capital p (fun n a => f n a * g n a) := by
  refine ⟨fun n a => mul_nonneg (hf.nonneg n a) (hg.nonneg n a), fun n a => ?_⟩
  rcases h n a with he | he
  · rw [he, he, mul_left_comm _ (f n a), mul_left_comm _ (f n a) (g (n + 1) (follow a false)),
      ← mul_add, hg.fair, mul_left_comm]
  rw [he, he, ← mul_assoc, ← mul_assoc, ← add_mul, hf.fair, mul_assoc]

theorem Capital.prod (hp : Coherent p) (hs : Separate B) (s : Finset ℕ)
    (hb : ∀ j ∈ s, Capital p (B j)) :
    Capital p (fun n a => ∏ j ∈ s, B j n a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨fun _ _ => zero_le_one, fun n a => by simp only [mul_one, hp.split]⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    apply (hb i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj))
    intro n a
    refine or_iff_not_imp_left.mpr fun hn b => Finset.prod_congr rfl fun j hj => ?_
    have he : i ≠ j := fun h => hi (h ▸ hj)
    exact ((hs i j he n a).resolve_left hn) b

/-- Probability of simultaneous eventual gains from a finite
portfolio. There need be no deterministic common end time. -/
theorem capital_bound (hX : ∀ m, MeasurePreserving (history X m) P (D m).toPMF.toMeasure)
    (hp : Coherent (fun j a => D j a))
    (hs : Separate B) (s : Finset ℕ) (hb : ∀ j ∈ s, Capital (fun n a => D n a) (B j))
    (c : ℕ → ℝ) (h₀ : ∀ j ∈ s, ∀ a, B j 0 a = c j) :
    P.real {ω | ∀ j ∈ s, ∀ᶠ n in atTop, 1 ≤ B j n (history X n ω)} ≤ ∏ j ∈ s, c j := by
  let F : Weight := fun n a => ∏ j ∈ s, B j n a
  let E : Events := fun n a => 1 ≤ F n a
  have hf : Capital (fun n a => D n a) F := Capital.prod hp hs s hb
  have hw := hf.weight hp
  have he : (∑ a, D 0 a * F 0 a) = ∏ j ∈ s, c j := by
    have ht (a : Row 0) : F 0 a = ∏ j ∈ s, c j :=
      Finset.prod_congr rfl (fun j hj => h₀ j hj a)
    simp only [ht, ← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]
  have hh := crossing_ratio (D := D) (E := E) hX hp hw.superWeight zero_lt_one
    (fun n a ha => mul_le_mul_of_nonneg_left ha (hp.nonneg n a))
  rw [div_one, he] at hh
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hh
  intro ω hω
  obtain ⟨n, hn⟩ := (s.eventually_all.mpr hω).exists
  exact ⟨n, Finset.one_le_prod₀ hn⟩

/-- A converse to a summable crossing argument. If the price of
simultaneous eventual gains vanishes on each tail, almost surely
infinitely many positions fail to sustain the gain. -/
theorem capital_recurrence (hX : ∀ m, MeasurePreserving (history X m) P (D m).toPMF.toMeasure)
    (hp : Coherent (fun j a => D j a))
    (hs : Separate B) (c : ℕ → ℝ)
    (hb : ∀ᶠ j in atTop, Capital (fun n a => D n a) (B j) ∧ ∀ a, B j 0 a = c j)
    (hc : ∀ k, Tendsto (fun m => ∏ j ∈ Finset.Ico k m, c j) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ∃ᶠ n in atTop, B j n (history X n ω) < 1 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hb
  have he (s : ℕ) :
      ∀ᵐ ω ∂P, ¬∀ j ≥ max k s, ∀ᶠ n in atTop, 1 ≤ B j n (history X n ω) := by
    rw [ae_iff, ← measureReal_eq_zero_iff (measure_ne_top _ _)]
    refine le_antisymm (ge_of_tendsto (hc (max k s)) ?_) measureReal_nonneg
    filter_upwards with m
    have hj (j) (h : j ∈ Finset.Ico (max k s) m) := hk j
      ((le_max_left _ _).trans (Finset.mem_Ico.mp h).1)
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      (capital_bound (D := D) hX hp hs (Finset.Ico (max k s) m) (fun j h => (hj j h).1)
        c (fun j h => (hj j h).2))
    intro ω hω j h
    exact not_not.mp hω j (Finset.mem_Ico.mp h).1
  filter_upwards [ae_all_iff.mpr he] with ω hω
  intro h
  obtain ⟨s, hs'⟩ := eventually_atTop.1 h
  exact hω s fun j hj => by
    have hn := hs' j ((le_max_right _ _).trans hj)
    simpa only [not_frequently, not_lt] using hn

def entry (j : ℕ) := 1 - 1 / 2 / ((j : ℝ) + 1)

theorem entry_square (j : ℕ) : entry j ^ 2 ≤ ((j : ℝ) + 1) / (j + 1 + 1) := by
  unfold entry
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) j]

theorem entry_product (hk : k ≤ m) :
    (∏ j ∈ Finset.Ico k m, entry j) ^ 2 ≤ ((k : ℝ) + 1) / (m + 1) := by
  induction m, hk using Nat.le_induction with
  | base => simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top hm, mul_pow, Nat.cast_succ]
    refine (mul_le_mul ih (entry_square m) (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp

theorem entry_vanishes (k : ℕ) :
    Tendsto (fun m => ∏ j ∈ Finset.Ico k m, entry j) atTop (𝓝 0) := by
  have he := ((tendsto_const_nhds (x := (k : ℝ) + 1)).div_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sqrt
  rw [Real.sqrt_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_ge_atTop k] with m hm
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (entry_product hm)

end Rati.SLT.BinaryEvidence
