/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AlarmWeight

/-! # The exact tradeoff between average loss and endpoint confidence

Every randomized predictor is subject to the same lower
bound. A posterior with explicitly chosen odds attains it,
including the boundary.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem penalty_below (hr : r < windowPenalty (u + v)) :
    ∃ z < v, r < windowPenalty (u + z) := by
  have hc : Continuous (fun z => windowPenalty (u + z)) := by unfold windowPenalty; fun_prop
  have hh : ∀ᶠ z in 𝓝[<] v, r < windowPenalty (u + z) :=
    hc.continuousWithinAt.eventually_const_lt hr
  have hl : ∀ᶠ z in 𝓝[<] v, z < v := self_mem_nhdsWithin
  exact (hl.and hh).exists

theorem AtOffset.slab_floor (h : AtOffset S C u) (hf : AlarmConfidence S f v)
    (hr : r < windowPenalty (u + v)) :
    ∀ᶠ n in atTop, r < scaledPolicy S C f n 0 := by
  obtain ⟨z, hz, he⟩ := penalty_below hr
  have hp := windowAtom_odds h.pooled z
  obtain ⟨s, hrs, hsz⟩ := exists_between he
  have ha := (h.light hp hf hz).eventually_lt_const (sub_pos.mpr hrs)
  filter_upwards [ha, h.floor hp f hsz] with n h₁ h₂
  linarith only [h₁, h₂]

theorem AtOffset.budget_floor (h : AtOffset S C u) (hf : AlarmConfidence S f v)
    (hr : LossBudget (fun n => scaledPolicy S C f n 0) r) :
    windowPenalty (u + v) ≤ r := by
  by_contra! hh
  obtain ⟨s, hs, hs'⟩ := exists_between hh
  obtain ⟨_, h₁, h₂⟩ := ((h.slab_floor hf hs').and (hr s hs)).exists
  exact h₁.not_ge h₂

theorem AtOffset.attain (h : AtOffset S C u) (v : ℝ) :
    let f := mixedPosterior S (windowAtom S v) C
    AlarmConfidence S f v ∧
    Tendsto (fun n => scaledPolicy S C f n 0) atTop (𝓝 (windowPenalty (u + v))) := by
  have hp := windowAtom_odds h.pooled v
  exact ⟨h.confidence hp (h.posterior hp), h.slab_limit hp (h.posterior hp)⟩

theorem AtOffset.alarm_frontier (h : AtOffset S C u) :
    (∃ f : Predictor S, AlarmConfidence S f v ∧
      LossBudget (fun n => scaledPolicy S C f n 0) r) ↔ windowPenalty (u + v) ≤ r := by
  constructor
  · rintro ⟨_, hf, hr⟩
    exact h.budget_floor hf hr
  intro hr
  obtain ⟨hf, he⟩ := h.attain v
  exact ⟨_, hf, fun _ ht => (he.eventually_lt_const (hr.trans_lt ht)).mono fun _ hn => hn.le⟩

theorem AtOffset.uniform_best (h : AtOffset S C u) :
    (∃ f : Predictor S, AlarmConfidence S f v ∧
      LossBudget (fun n => scaledPolicy S C f n 0) 1) ↔ v ≤ -u := by
  rw [h.alarm_frontier, windowPenalty]
  constructor
  · intro he
    have hx := le_max_left (u + v) 0
    nlinarith [le_max_right (u + v) 0]
  intro hv
  rw [max_eq_right (show u + v ≤ 0 by linarith)]
  norm_num

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
