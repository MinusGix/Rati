/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryPotential

/-! # Recurring paths of a predictable binary law

The conditional odds can vary arbitrarily with the history. At a
node with positive potential the bettor buys both child values in
proportion to the same fraction of their joint cost. A uniform upper
bound on the potential permits the opposite position without a bound
on the one-step odds.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {D : (n : ℕ) → ProbDist (Row n) ℝ}
  {p f : Weight} {B : ℕ → Weight} {n k : ℕ} {a : Row n}

def forecast (p f : Weight) : Weight :=
  children fun n a => p n a * f n a

structure WeightedPotential (p f : Weight) : Prop where
  nonneg : ∀ n a, 0 ≤ f n a
  step : ∀ n a, p n a * f n a ≤ forecast p f n a

/-- Spend the entire current capital to buy a fraction of the next payouts. -/
def reinvest (p f : Weight) : Weight
  | 0, a => f 0 a
  | n + 1, a =>
    let b := Fin.init a
    reinvest p f n b *
      if 0 < forecast p f n b then p n b * f (n + 1) a / forecast p f n b else 1

theorem reinvest_follow (p f : Weight) (a : Row n) (b : Bool) :
    reinvest p f (n + 1) (follow a b) = reinvest p f n a *
      if 0 < forecast p f n a then
        p n a * f (n + 1) (follow a b) / forecast p f n a else 1 := by
  simp only [reinvest, follow, Fin.init_snoc]

theorem Inactive.reinvest (h : Inactive f n a) (hp : Coherent p) :
    Inactive (BinaryEvidence.reinvest p f) n a := by
  have he : forecast p f n a = p n a * f n a := by
    rw [forecast, children, h, h, ← add_mul, hp.split]
  intro b
  rw [reinvest_follow, he, h]
  split
  · next hh => rw [div_self hh.ne', mul_one]
  rw [mul_one]

namespace WeightedPotential
variable (hf : WeightedPotential p f) (hp : ∀ n a, 0 < p n a)
include hf hp

theorem budget (n : ℕ) (a : Row n) : reinvest p f n a ∈ Icc 0 (f n a) := by
  induction n with
  | zero => exact ⟨hf.nonneg _ _, le_rfl⟩
  | succ n ih =>
    obtain ⟨⟨b, a⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective a
    change reinvest p f (n + 1) (follow a b) ∈ Icc 0 (f (n + 1) (follow a b))
    rw [reinvest_follow]
    have hh := hf.nonneg (n + 1) (follow a b)
    have he := (mul_le_mul_of_nonneg_left (ih a).2 (hp n a).le).trans (hf.step n a)
    split
    · next ht =>
      refine ⟨mul_nonneg (ih a).1 (div_nonneg (mul_nonneg (hp n a).le hh) ht.le), ?_⟩
      rw [← mul_div_assoc, div_le_iff₀ ht]
      linarith only [mul_le_mul_of_nonneg_right he hh]
    · next ht =>
      rw [mul_one]
      refine ⟨(ih a).1, le_trans ?_ hh⟩
      exact nonpos_of_mul_nonpos_right (he.trans (not_lt.mp ht)) (hp n a)

theorem capital (hc : Coherent p) : Capital p (reinvest p f) := by
  refine ⟨fun n a => (hf.budget hp n a).1, fun n a => ?_⟩
  rw [reinvest_follow, reinvest_follow]
  split
  · next ht =>
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
      ← add_div, div_eq_iff ht.ne', forecast, children]
    ring
  rw [mul_one, ← add_mul, hc.split]

omit [MeasurableSpace Ω] in
theorem alive {X : ℕ → Ω → Bool} {ω : Ω} (hn : 0 < reinvest p f n (history X n ω))
    (hk : k ≤ n) : 0 < f k (history X k ω) := by
  suffices 0 < reinvest p f k (history X k ω) from this.trans_le (hf.budget hp k _).2
  induction n, hk using Nat.le_induction with
  | base => exact hn
  | succ n _ ih =>
    apply ih
    refine lt_of_le_of_ne (hf.budget hp _ _).1 fun he => ?_
    rw [history_succ, reinvest_follow, ← he, zero_mul] at hn
    exact lt_irrefl _ hn

end WeightedPotential

variable {L : ℕ → ℝ} {A : ℝ}

theorem stop_bounded (hb : ∀ n a, f n a < A) : stop f A = f := by
  funext n a
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨b, a⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective a
    change stop f A (n + 1) (follow a b) = f (n + 1) (follow a b)
    rw [stop_follow, ih, ite_eq_right (hb n a).not_ge]

theorem Capital.hedge_bounded (hf : Capital p f) (hc : Coherent p)
    (hA : 1 ≤ A) (hb : ∀ n a, f n a < A) : Capital p (BinaryEvidence.hedge f A) := by
  constructor
  · intro n a
    rw [BinaryEvidence.hedge, stop_bounded hb, sub_nonneg, div_le_iff₀ (by linarith only [hA])]
    linarith only [hb n a, hA]
  intro n a
  simp only [BinaryEvidence.hedge, stop_bounded hb, div_eq_mul_inv _ (2 * A)]
  linear_combination (1 + 1 / 2 * (2 * A)⁻¹) * hc.split n a - (2 * A)⁻¹ * hf.fair n a

/-- The odds need only be positive. The potentials may grow on later
blocks provided the reciprocals of their bounds still have divergent sum. -/
theorem weighted_recurrence
    (hX : ∀ m, MeasurePreserving (history X m) P (D m).toPMF.toMeasure)
    (hc : Coherent (fun j a => D j a)) (hp : ∀ n a, 0 < D n a) (hs : Separate B)
    (hb : ∀ᶠ j in atTop, WeightedPotential (fun n a => D n a) (B j) ∧
      (∀ a, B j 0 a = 1) ∧ ∀ n a, B j n a < L j)
    (hl : ∀ j, 1 ≤ L j) (hd : ¬Summable fun j => (L j)⁻¹) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ∀ n, 0 < B j n (history X n ω) := by
  let F := fun j => reinvest (fun n a => D n a) (B j)
  let G := fun j => hedge (F j) (L j)
  have hg : Separate G := fun i j hij n a =>
    (hs i j hij n a).imp (fun h => (h.reinvest hc).hedge _) (fun h => (h.reinvest hc).hedge _)
  have he : ∀ᶠ j in atTop, Capital (fun n a => D n a) (G j) ∧
      (∀ a, G j 0 a = price (L j)) ∧ ∀ n a, F j n a < L j := by
    filter_upwards [hb] with j hj
    have hu (n a) : F j n a < L j :=
      ((hj.1.budget hp n a).2).trans_lt (hj.2.2 n a)
    exact ⟨(hj.1.capital hp hc).hedge_bounded hc (hl j) hu,
      fun a => hedge_entry (f := F j) (hj.2.1 a) _, hu⟩
  have hu := capital_recurrence (D := D) hX hc hg (fun j => price (L j))
    (he.mono fun _ hj => ⟨hj.1, hj.2.1⟩) (price_vanishes hl hd)
  filter_upwards [hu] with ω hω
  refine (hω.and_eventually (he.and hb)).mono fun j hj n => ?_
  obtain ⟨k, hk, hn⟩ := (hj.1.and_eventually (eventually_ge_atTop n)).exists
  have hh : 1 / 2 < stop (F j) (L j) k (history X k ω) := hedge_loss (hl j) hk
  rw [stop_bounded hj.2.1.2.2] at hh
  exact hj.2.2.1.alive hp ((by norm_num : (0 : ℝ) < 1 / 2).trans hh) hn

end Rati.SLT.BinaryEvidence
