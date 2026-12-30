/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EntropyInterval
import RatiSLT.EntropyRadiusRegimes

/-! # Passing between small masses and odds in the decision window

A sufficiently small mass and its odds differ by at most
a factor two. Their effective displacements agree even for
sequences containing zeros.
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

def rootLog (S : Schedule) (n : ℕ) := √(log (S.exposure n))

def clipMass (X : ℕ → ℝ) (n : ℕ) : unitInterval := projIcc (0 : ℝ) 1 zero_le_one (X n)

theorem rootLog_top (hs : Pooled S 1) : Tendsto (rootLog S) atTop atTop :=
  window_root_log.comp hs.exposure

theorem clipMass_eq (h : X n ∈ Icc (0 : ℝ) 1) : (clipMass X n).val = X n :=
  congrArg Subtype.val (projIcc_of_mem _ h)

theorem WindowOdds.mass_log (hp : WindowOdds S P v) (hs : Pooled S 1) (hv : v < 0) :
    LogRate (rootLog S) (fun n => (P n).val) v := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.vanishes hs hv)
  rw [sub_zero] at ht
  have hh := hp.limit.add ((ht.log one_ne_zero).div_atTop (rootLog_top hs))
  rw [add_zero] at hh
  refine ⟨hp.interior.mono fun _ hn => hn.1, hh.congr' ?_⟩
  filter_upwards [hp.interior] with n hn
  rw [atomOdds, log_div hn.1.ne' (sub_pos.mpr hn.2).ne', rootLog, ← add_div, sub_add_cancel]

theorem windowAtom_exact (S : Schedule) (v : ℝ) (n : ℕ) :
    atomOdds (windowAtom S v n) = exp (v * rootLog S n) := by
  let z := exp (v * rootLog S n)
  have hz : 0 < z := exp_pos _
  change z / (1 + z) / (1 - z / (1 + z)) = z
  rw [show 1 - z / (1 + z) = 1 / (1 + z) by field_simp; ring]
  field_simp

theorem effectiveMass_exact (hp : (P n).val < 1) (u : ℝ) :
    atomOdds (effectiveMass S P u n) = max (atomOdds (P n)) (exp (-u * rootLog S n)) := by
  rw [effectiveMass, ← windowAtom_exact]
  rcases le_total (P n) (windowAtom S (-u) n) with h|h
  · rw [max_eq_right h, max_eq_right (atomOdds_mono h (windowAtom_mem _ _ _).2)]
  rw [max_eq_left h, max_eq_left (atomOdds_mono h hp)]

theorem small_effective (hs : Pooled S 1) (hp : ProtectedRate (rootLog S) X u v)
    (he : ∀ᶠ n in atTop, X n ∈ Icc (0 : ℝ) (1 / 2)) :
    EffectiveOdds S (clipMass X) u v := by
  have hh : ∀ᶠ n in atTop, (clipMass X n).val = X n ∧ (clipMass X n).val < 1 := by
    filter_upwards [he] with n hn
    have h₁ : X n < 1 := by linarith only [hn.2]
    exact ⟨clipMass_eq ⟨hn.1, h₁.le⟩, (clipMass_eq ⟨hn.1, h₁.le⟩).trans_lt h₁⟩
  have ha : ProtectedRate (rootLog S) (fun n => atomOdds (clipMass X n)) u v := by
    refine hp.larger (rootLog_top hs) (by norm_num : (1 : ℝ) ≤ 2) ?_
    filter_upwards [he, hh] with n hn hx
    have ht := sub_pos.mpr hx.2
    rw [atomOdds, le_div_iff₀ ht, div_le_iff₀ ht, hx.1]
    constructor <;> nlinarith only [hn.1, hn.2]
  constructor
  · filter_upwards [hh] with n hn
    have hw := windowAtom_mem S (-u) n
    exact ⟨lt_max_of_lt_right hw.1, max_lt hn.2 hw.2⟩
  refine (LogRate.limit ha).congr' ?_
  filter_upwards [hh] with n hn
  rw [effectiveMass_exact hn.2, rootLog]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
