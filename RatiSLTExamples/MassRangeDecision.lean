/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.RobustFactor

/-! # A decision rule for a set of plausible masses

Train at an explicit upper bound. The bound need not be
feasible. It suffices to have feasible witnesses at the
same effective rates as both ends of the outer interval.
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

theorem rate_clip (hs : Pooled S 1) (hx : LogRate (rootLog S) X x) (hn : x < 0) (u : ℝ) :
    EffectiveOdds S (clipMass X) u (max x (-u)) :=
  small_effective hs (hx.protectedRate (rootLog_top hs) u)
    ((small_mass (rootLog_top hs) hx hn).mono fun _ hh => ⟨hh.1.1.le, hh.2⟩)

theorem clip_small {Y : ℕ → ℝ} (hx : ∀ᶠ n in atTop, X n ∈ Icc (0 : ℝ) (1 / 2))
    (hy : ∀ᶠ n in atTop, Y n ∈ Icc (0 : ℝ) (X n)) :
    ∀ᶠ n in atTop, Y n ∈ Icc (0 : ℝ) (1 / 2) :=
  (hx.and hy).mono fun _ hn => ⟨hn.2.1, hn.2.2.trans hn.1.2⟩

theorem clip_small_eq (h : ∀ᶠ n in atTop, X n ∈ Icc (0 : ℝ) (1 / 2)) :
    ∀ᶠ n in atTop, (clipMass X n).val = X n :=
  h.mono fun _ hn => clipMass_eq ⟨hn.1, hn.2.trans (by norm_num)⟩

theorem AtOffset.range_factor (h : AtOffset S C u)
    (hr : SharpRange (rootLog S) A X u v z) :
    SharpFactor S C (mixedPosterior S (clipMass X) C) (fun n => {q | q.val ∈ A n})
      (windowPenalty (u + max z (-u)) / windowPenalty (u + v)) := by
  obtain ⟨L, hl, hc⟩ := hr.cover
  obtain ⟨P, Q, hp, hq, hw⟩ := hr.hit
  have ht := rootLog_top h.pooled
  have hu : ∀ᶠ n in atTop, X n ∈ Icc (0 : ℝ) (1 / 2) :=
    (small_mass ht hr.upper hr.negative).mono fun _ hn => ⟨hn.1.1.le, hn.2⟩
  have ha : ∀ᶠ n in atTop, Q n ∈ Icc (0 : ℝ) (1 / 2) :=
    (small_mass ht hq hr.negative).mono fun _ hn => ⟨hn.1.1.le, hn.2⟩
  have hb := clip_small (Y := P) ha (hw.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
  have hd := clip_small (Y := L) hu ((hc.and hw).mono fun _ hn =>
    ⟨hn.1.1, (hn.1.2 hn.2.2.2.1).1.trans (hn.1.2 hn.2.2.2.1).2⟩)
  constructor
  · refine h.robust_upper (small_effective h.pooled hl hd)
      (rate_clip h.pooled hr.upper hr.negative u) ?_
    filter_upwards [hc, hw, clip_small_eq hd, clip_small_eq hu] with n hn he h₁ h₂
    constructor
    · change (clipMass L n).val ≤ (clipMass X n).val
      rw [h₁, h₂]
      exact (hn.2 he.2.2.1).1.trans (hn.2 he.2.2.1).2
    intro q hq'
    change q.val ∈ Icc (clipMass L n).val (clipMass X n).val
    rw [h₁, h₂]
    exact hn.2 hq'
  intro s hs
  refine h.robust_lower (small_effective h.pooled hp hb)
    (rate_clip h.pooled hq hr.negative u) ?_ hs
  filter_upwards [hw, clip_small_eq hb, clip_small_eq ha] with n hn h₁ h₂
  change (clipMass P n).val ≤ (clipMass Q n).val ∧
    (clipMass P n).val ∈ A n ∧ (clipMass Q n).val ∈ A n
  rw [h₁, h₂]
  exact hn.2

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
