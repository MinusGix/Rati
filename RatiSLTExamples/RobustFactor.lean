/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ProtectedMass

/-! # A sharp uniform factor over a varying set of candidate priors

An upper guarantee is uniform over the whole set. The
converse defeats every rule at every sufficiently late
horizon, even when the rule can change with the horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
open BinaryEntropy
open scoped ENNReal
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}
variable {X E : ℕ → ℝ} {x l : ℝ} {A : ℕ → Set ℝ} {F : ℕ → Set unitInterval}

def RobustBudget (S : Schedule) (C : ℕ → ℝ) (f : Predictor S)
    (F : ℕ → Set unitInterval) (r : ℝ) : Prop :=
  ∀ s > r, ∀ᶠ n in atTop, ∀ p ∈ F n, priorRisk S C f n p / switchRisk S p n (C n) ≤ s

structure SharpFactor (S : Schedule) (C : ℕ → ℝ) (f : Predictor S)
    (F : ℕ → Set unitInterval) (r : ℝ) : Prop where
  upper : RobustBudget S C f F r
  lower : ∀ s < r, ∀ᶠ n in atTop, ∀ g : Predictor S,
    ∃ p ∈ F n, s < priorRisk S C g n p / switchRisk S p n (C n)

theorem SharpFactor.iff (h : SharpFactor S C f F r) (s : ℝ) :
    (∃ g : Predictor S, RobustBudget S C g F s) ↔ r ≤ s := by
  constructor
  · rintro ⟨g, hg⟩
    by_contra! he
    obtain ⟨a, ha, hb⟩ := exists_between he
    obtain ⟨n, hn, hl⟩ := ((hg a ha).and (h.lower a hb)).exists
    obtain ⟨p, hp, ht⟩ := hl g
    exact ht.not_ge (hn p hp)
  exact fun hr => ⟨f, fun _ hs => h.upper _ (hr.trans_lt hs)⟩

theorem SharpFactor.congr {G : ℕ → Set unitInterval} (h : SharpFactor S C f F r)
    (he : F =ᶠ[atTop] G) : SharpFactor S C f G r := by
  constructor
  · intro s hs
    filter_upwards [he, h.upper s hs] with n hn ht
    rwa [← hn]
  intro s hs
  filter_upwards [he, h.lower s hs] with n hn ht
  rwa [← hn]

theorem AtOffset.robust_upper (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n ∧ F n ⊆ Icc (P n) (Q n)) :
    RobustBudget S C (mixedPosterior S Q C) F
      (windowPenalty (u + z) / windowPenalty (u + v)) := by
  intro s hs
  have ht := h.upper_prior hp hq (he.mono fun _ hn => hn.1)
  filter_upwards [he, h.interval_upper hp hq (mixedPosterior S Q C),
    ht.eventually_lt_const hs] with n hn hx hh
  exact fun p hh' => (hx p (hn.2 hh')).trans hh.le

theorem AtOffset.robust_lower (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n ∧ P n ∈ F n ∧ Q n ∈ F n)
    (hs : s < windowPenalty (u + z) / windowPenalty (u + v)) :
    ∀ᶠ n in atTop, ∀ g : Predictor S,
      ∃ x ∈ F n, s < priorRisk S C g n x / switchRisk S x n (C n) := by
  classical
  have ht := h.interval_limit hp hq (he.mono fun _ hn => hn.1)
  filter_upwards [he, h.best_pos hp, h.best_pos hq, ht.eventually_const_lt hs]
    with n hn ha hb hh
  intro g
  have hu : s < intervalRegret S C g P Q n := hh.trans_le
    (((switchProblem S C n).least hn.1 ha hb).2 ⟨g n, rfl⟩)
  rcases lt_max_iff.mp hu with hu|hu
  · exact ⟨_, hn.2.1, hu⟩
  exact ⟨_, hn.2.2, hu⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
