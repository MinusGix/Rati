/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MassRangeDecision

/-! # Robust sign prediction under either orientation of a prior KL constraint

Only the spike weight varies. The uncertainty sets are
specified by relative entropy of the full probability
measures on populations. The training rules use explicit
upper bounds depending only on center and budget.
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

def forwardBall (P : ℕ → unitInterval) (E : ℕ → ℝ) (n : ℕ) :=
  {q : unitInterval | InformationTheory.klDiv
    (equalMeanPrior q uniformWeight 0 : Measure Population) (switchPrior P n : Measure Population)
      ≤ ENNReal.ofReal (E n)}

def reverseBall (P : ℕ → unitInterval) (E : ℕ → ℝ) (n : ℕ) :=
  {q : unitInterval | InformationTheory.klDiv (switchPrior P n : Measure Population)
    (equalMeanPrior q uniformWeight 0 : Measure Population) ≤ ENNReal.ofReal (E n)}

def forwardRule (S : Schedule) (C : ℕ → ℝ) (P : ℕ → unitInterval) (E : ℕ → ℝ) :=
  mixedPosterior S (clipMass (forwardCap (fun n => (P n).val) E)) C

def reverseRule (S : Schedule) (C : ℕ → ℝ) (P : ℕ → unitInterval) (E : ℕ → ℝ) :=
  mixedPosterior S (clipMass (reverseCap (fun n => (P n).val) E)) C

theorem AtOffset.forward_factor (h : AtOffset S C u) (hp : WindowOdds S P x) (hx : x < 0)
    (hr : LogRate (rootLog S) E b) (hb : b < 0)
    (hd : ProtectedRate (rootLog S) (fun n => deficit (P n).val (E n)) u v) :
    SharpFactor S C (forwardRule S C P E) (forwardBall P E)
      (windowPenalty (u + max (max x b) (-u)) / windowPenalty (u + v)) := by
  have ha := forward_range (rootLog_top h.pooled) (hp.mass_log h.pooled hx) hx hr hb hd
  refine (h.range_factor ha).congr ?_
  filter_upwards [hp.interior, hr.positive] with n hn he
  ext q
  exact (and_iff_right q.property).trans (forward_iff uniform_slab_diffuse hn q he.le).symm

theorem AtOffset.reverse_factor (h : AtOffset S C u) (hp : WindowOdds S P x) (hx : x < 0)
    (hr : LogRate (rootLog S) E b) (hb : b < 0)
    (hd : ProtectedRate (rootLog S) (fun n => reduced (P n).val (E n)) u v) :
    SharpFactor S C (reverseRule S C P E) (reverseBall P E)
      (windowPenalty (u + max (max x b) (-u)) / windowPenalty (u + v)) := by
  have ha := reverse_range (rootLog_top h.pooled) (hp.mass_log h.pooled hx) hx hr hb hd
  refine (h.range_factor ha).congr ?_
  filter_upwards [hp.interior, hr.positive] with n hn he
  ext q
  exact (reverse_iff uniform_slab_diffuse hn q he.le).symm

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
