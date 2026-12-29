/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.UniformAlarm

/-! # A lower bound on the effective prior displacement

For computing rates replace any atom below the reference
odds exp(−u √log B) by that reference. This is a way to
state a limit, including when the actual mass is zero.
No change to the learner is required.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem atomOdds_mono (he : p ≤ q) (hq : q.val < 1) : atomOdds p ≤ atomOdds q := by
  have hh : p.val ≤ q.val := he
  exact div_le_div₀ q.property.1 hh (sub_pos.mpr hq) (sub_le_sub_left hh 1)

theorem WindowOdds.ordered (h : WindowOdds S P v) (hq : WindowOdds S Q z)
    (hs : Pooled S 1) (he : ∀ᶠ n in atTop, P n ≤ Q n) : v ≤ z := by
  by_contra! hz
  obtain ⟨_, hn, hp, ht⟩ := (he.and (hq.interior.and
    ((hq.ratio_top h hs hz).eventually (eventually_gt_atTop 1)))).exists
  exact ((one_lt_div (atomOdds_pos hp)).mp ht).not_ge (atomOdds_mono hn hp.2)

theorem WindowOdds.maximum (h : WindowOdds S P v) (hq : WindowOdds S Q z) :
    WindowOdds S (fun n => max (P n) (Q n)) (max v z) := by
  refine ⟨?_, (h.limit.max hq.limit).congr' ?_⟩
  · filter_upwards [h.interior, hq.interior] with n hp he
    rcases le_total (P n) (Q n) with hh|hh
    · rwa [max_eq_right hh]
    rwa [max_eq_left hh]
  filter_upwards [h.interior, hq.interior] with n hp he
  rw [max_div_div_right (sqrt_nonneg _)]
  rcases le_total (P n) (Q n) with hh|hh
  · rw [max_eq_right hh, max_eq_right (log_le_log (atomOdds_pos hp) (atomOdds_mono hh he.2))]
  rw [max_eq_left hh, max_eq_left (log_le_log (atomOdds_pos he) (atomOdds_mono hh hp.2))]

def effectiveMass (S : Schedule) (P : ℕ → unitInterval) (u : ℝ) (n : ℕ) :=
  max (P n) (windowAtom S (-u) n)

def EffectiveOdds (S : Schedule) (P : ℕ → unitInterval) (u v : ℝ) :=
  WindowOdds S (effectiveMass S P u) v

theorem WindowOdds.effective (hp : WindowOdds S P v) (hs : Pooled S 1) (u : ℝ) :
    EffectiveOdds S P u (max v (-u)) :=
  hp.maximum (windowAtom_odds hs (-u))

theorem effective_small (hs : Pooled S 1)
    (hp : ∀ᶠ n in atTop, P n ≤ windowAtom S (-u) n) : EffectiveOdds S P u (-u) := by
  have hh := windowAtom_odds hs (-u)
  refine ⟨?_, hh.limit.congr' ?_⟩
  · filter_upwards [hp, hh.interior] with n hn he
    rwa [effectiveMass, max_eq_right hn]
  filter_upwards [hp] with n hn
  rw [effectiveMass, max_eq_right hn]

theorem EffectiveOdds.floor (hp : EffectiveOdds S P u v) (hs : Pooled S 1) : 0 ≤ u + v := by
  have hh := (windowAtom_odds hs (-u)).ordered hp hs (.of_forall fun _ => le_max_right _ _)
  linarith only [hh]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
