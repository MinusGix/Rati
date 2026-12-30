/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.DeletionBoundary
import RatiSLT.SymmetricEntropyRange

/-! # Simultaneous guarantees in both KL directions

The same rule and sharp factor work for a bound on
the sum, a bound in each direction and a bound on
the center-first divergence alone.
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

def symmetricBall (P : ℕ → unitInterval) (E : ℕ → ℝ) (n : ℕ) :=
  {q : unitInterval |
    InformationTheory.klDiv (equalMeanPrior q uniformWeight 0 : Measure Population)
      (switchPrior P n : Measure Population) +
    InformationTheory.klDiv (switchPrior P n : Measure Population)
      (equalMeanPrior q uniformWeight 0 : Measure Population) ≤ ENNReal.ofReal (E n)}

theorem AtOffset.symmetric_factor (h : AtOffset S C u) (hp : WindowOdds S P x) (hx : x < 0)
    (hr : LogRate (rootLog S) E b) (hb : b < 0)
    (hd : ProtectedRate (rootLog S) (fun n => reduced (P n).val (E n)) u v) :
    SharpFactor S C (reverseRule S C P E) (symmetricBall P E)
      (windowPenalty (u + max (max x b) (-u)) / windowPenalty (u + v)) := by
  have ha := symmetric_range (rootLog_top h.pooled) (hp.mass_log h.pooled hx) hx hr hb hd
  refine (h.range_factor ha).congr ?_
  filter_upwards [hp.interior, hr.positive] with n hn he
  ext q
  exact (symmetric_iff uniform_slab_diffuse hn q he.le).symm

theorem AtOffset.two_sided_factor (h : AtOffset S C u) (hp : WindowOdds S P x) (hx : x < 0)
    (hr : LogRate (rootLog S) E b) (hb : b < 0)
    (hd : ProtectedRate (rootLog S) (fun n => reduced (P n).val (E n)) u v) :
    SharpFactor S C (reverseRule S C P E) (fun n => forwardBall P E n ∩ reverseBall P E n)
      (windowPenalty (u + max (max x b) (-u)) / windowPenalty (u + v)) := by
  constructor
  · intro s hs
    filter_upwards [(h.reverse_factor hp hx hr hb hd).upper s hs] with n hn
    exact fun q hq => hn q hq.2
  intro s hs
  filter_upwards [(h.symmetric_factor hp hx hr hb hd).lower s hs] with n hn
  intro g
  obtain ⟨q, hq, hq'⟩ := hn g
  simp only [symmetricBall, mem_ofPred_eq] at hq
  refine ⟨q, ⟨?_, ?_⟩, hq'⟩
  · exact (le_add_of_nonneg_right bot_le).trans hq
  exact (le_add_of_nonneg_left bot_le).trans hq

theorem AtOffset.double_symmetric (h : AtOffset S C u) (hp : WindowOdds S P x) (hx : x < 0) :
    let E := doubleMass P
    SharpFactor S C (reverseRule S C P E) (symmetricBall P E) 1 ∧
    SharpFactor S C (reverseRule S C P E) (fun n => forwardBall P E n ∩ reverseBall P E n) 1 := by
  have ht := rootLog_top h.pooled
  have hm := hp.mass_log h.pooled hx
  have hr : LogRate (rootLog S) (doubleMass P) x := hm.mul_fixed ht zero_lt_two
  have he := hp.double_ratio h.pooled
  have hd := reduced_rate ht hm he u
  have ha := h.symmetric_factor hp hx hr hx hd
  have hb := h.two_sided_factor hp hx hr hx hd
  rw [max_self, sub_zero, div_self (windowPenalty_pos _).ne'] at ha hb
  exact ⟨ha, hb⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
