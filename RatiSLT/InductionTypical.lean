/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryEvidence
import Rati.LogicalInduction.ForecastHierarchy

/-!
# Almost sure safety against every efficient portfolio

Scale a rational martingale on lists by the probability of the
observed finite word. This gives a coherent weight in the binary
evidence library. Its almost sure limit applies simultaneously to
every program because the metered language is countable.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Rati.LogicalInduction Forecast MeasureTheory Filter SingularLearningTheory
open BinaryEvidence

def weightOf (d : Rule) : Weight := fun n w => (d (List.ofFn w) : ℝ) / 2^n

theorem word_child {n : ℕ} (w : Row n) (b : Bool) :
    List.ofFn (BinaryEvidence.follow w b) = List.ofFn w ++ [b] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [BinaryEvidence.follow, Fin.snoc_last, Fin.snoc_castSucc]

theorem coherent {d : Rule} (h : Forecast.Martingale coin d) : Coherent (weightOf d) where
  nonneg n w := div_nonneg (Rat.cast_nonneg.mpr (h.nonneg _)) (by positivity)
  split n w := by
    have a := congrArg (fun q : ℚ => (q:ℝ)) (h.double (List.ofFn w))
    push_cast at a
    rw [weightOf, weightOf, weightOf, word_child, word_child, ← add_div, a, pow_succ]
    field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Bool}

omit [MeasurableSpace Ω] in
theorem word_history (n : ℕ) (ω : Ω) :
    List.ofFn (history X n ω) = past (fun i => X i ω) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [history_succ, word_child, ih, past_succ]

omit [MeasurableSpace Ω] in
theorem relative_eq (d : Rule) (n : ℕ) (ω : Ω) :
    relative (weightOf d) n (history X n ω) = (d (past (fun i => X i ω) n) : ℝ) := by
  rw [relative, weightOf, word_history]
  field_simp

variable (hiid : IsIIDSample BinaryEvidence.fair X P)
include hiid

theorem ae_bounded {d : Rule} (hd : Forecast.Martingale coin d) :
    ∀ᵐ ω ∂P, ¬ Wins d (fun i => X i ω) := by
  filter_upwards [(coherent hd).ae_limit hiid] with ω hω
  obtain ⟨c, _, hc⟩ := hω
  obtain ⟨B, hB⟩ := hc.bddAbove_range
  obtain ⟨N, hN⟩ := exists_nat_gt B
  intro hu
  obtain ⟨n, hn⟩ := hu N
  have bound := hB (Set.mem_range_self n)
  rw [relative_eq] at bound
  have l : (N:ℝ) < (d (past (fun i => X i ω) n) : ℝ) := by exact_mod_cast hn
  exact (hN.trans l).not_ge bound

theorem ae_safe : ∀ᵐ ω ∂P, Safe (fun i => X i ω) := by
  have h : ∀ᵐ ω ∂P, ∀ d : {f : Rule // BitCost.Fast f},
      Forecast.Martingale coin d.val → ¬ Wins d.val (fun i => X i ω) := by
    refine ae_all_iff.mpr fun d => ?_
    by_cases hd : Forecast.Martingale coin d.val
    · exact (ae_bounded hiid hd).mono fun _ h _ => h
    · exact .of_forall fun _ ht => (hd ht).elim
  exact h.mono fun _ hω => criterion.mpr fun d hd => hω ⟨d, hd⟩

end Rati.SLT.Disclosure
