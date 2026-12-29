/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PanelLinkPowers

/-!
# Marked and unmarked failures of a report

Within a stage, each person uses the same channel. The two channels
have the same optimal success probability on a fair input. Their
contributions to the panel differ by one power of the reliability.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink Channel.TwoState

variable {S : Schedule} {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1)

theorem crossover_mem_of_signal (n : ℕ) (h : s n ∈ Icc (0 : ℝ) 1) :
    (1 - s n) / 2 ∈ Icc (0 : ℝ) (1 / 2) := by constructor <;> linarith [h.1, h.2]

def flips (S : Schedule) : Links S (fun _ => Bool) :=
  fun n _ => symmetric _ (crossover_mem_of_signal n (hs n))

def erasures (S : Schedule) : Links S (fun _ => Option Bool) :=
  fun n _ => erase _ (crossover_mem_of_signal n (hs n))

theorem report_accuracy (n : ℕ) (j : Fin (S.N n)) :
    (flips hs S n j).optimum (Channel.guess (fun _ => 1 / 2)) = (1 + s n) / 2 ∧
    (erasures hs S n j).optimum (Channel.guess (fun _ => 1 / 2)) = (1 + s n) / 2 := by
  rw [show (1 + s n) / 2 = 1 - (1 - s n) / 2 by ring]
  exact fair_accuracy _

theorem flips_total (n : ℕ) :
    BinaryLink.total (flips hs S n) = (S.N n : ℝ) * s n ^ 2 := by
  simp only [BinaryLink.total, flips, flip_strength, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem erasures_total (n : ℕ) :
    BinaryLink.total (erasures hs S n) = (S.N n : ℝ) * s n := by
  simp only [BinaryLink.total, erasures, erasure_strength, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

variable {α β γ : ℝ}

theorem flip_cost (e : ∀ᶠ n in atTop, s n = decay γ n) :
    PowerLoss (flips hs (powers α β)) (2 * γ) := by
  filter_upwards [e] with n hn
  rw [flips_total, hn, decay_sq]; rfl

theorem erasure_cost (e : ∀ᶠ n in atTop, s n = decay γ n) :
    PowerLoss (erasures hs (powers α β)) γ := by
  filter_upwards [e] with n hn
  rw [erasures_total, hn]

theorem constant_iff_of_no_mean {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {L : Links S Y}
    {D : Type*} [MetricSpace D] {F : Population → D}
    (hv : Vanishing S) (hf : Continuous F) (h : ¬ LinkAvailable S L 1) :
    Adaptive L S.individual F ↔ ∀ μ ν, F μ = F ν := by
  rw [adaptive_iff hv hf]
  exact ⟨fun he μ ν => he μ ν fun _ hj ha => (h (ha.lower hj)).elim,
    fun he μ ν _ => he μ ν⟩

end Rati.SLT.DiscountProbe.FreshPanel
