/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityRiskSolution

/-!
# Freeze the two optimal encoders before changing the noise

The mask law, two mark events and bit orientation are chosen
once. Both readers receive independent draws from the same law.
Only the disagreement probability varies.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open Weak

/-- The device is built at the crossing. No later observation of
the noise parameter is needed by either encoder. -/
structure Device where
  mask : Law (Option Bool)
  first : Option Bool → Bool
  last : Option Bool → Bool
  first_rate : mask.mass first true = star.q
  last_rate : mask.mass last true = star.r

theorem devices : Nonempty Device := by
  obtain ⟨q, lt, r⟩ := (pinScore_pinned crossingNoise le_rfl).biases
  obtain ⟨μ, u, v, hu, hv⟩ := ternary q lt r
  exact ⟨⟨μ, u, v, hu.trans crossing_marks.1, hv.trans crossing_marks.2⟩⟩

abbrev Sample := World (Option Bool) (Option Bool)

def hit : Sample → Bool := gate true ∘ bits

namespace Device

variable (D : Device)

def marks := priority D.first D.last

def source (n : Noise) := law n D.mask D.mask

def gateLaw (n : Noise) := (D.source n).p.map hit

def flagLaw (n : Noise) := (D.source n).p.map D.marks

theorem tied :
    worst (D.source crossingNoise) obs (raw obs hit) = optimum crossingNoise ∧
    worst (D.source crossingNoise) obs (raw obs D.marks) = optimum crossingNoise := by
  have G : GateShared (id : Sample → Sample) hit := ⟨true, fun _ _ => Iff.rfl⟩
  have h : OptimalShared crossingNoise D.mask D.mask id hit := Or.inl ⟨le_rfl, G⟩
  rw [raw_worst, optimum_eq_pinScore]
  refine ⟨(h.costs (D.source crossingNoise).push_id).1, ?_⟩
  rw [marks, source, Priority.worst_eq, D.first_rate, D.last_rate, crossing_score]
  change Priority.cost star.p star.q star.r = _
  rw [Priority.cost, star.costs.1, star.costs.2.1, star.costs.2.2, max_self, max_self]

theorem gate_yes (n : Noise) : D.gateLaw n true = (1 - n.p) / 2 := by
  have h := bits_mass (D.source n).push_id true true
  refine Eq.trans ?_ (h.trans (by simp [cell]))
  rw [gateLaw, ProbDist.map_apply, Law.mass]
  refine Finset.sum_congr rfl ?_
  intro w _
  by_cases he : bits w = (true, true) <;> simp [hit, gate, he]

theorem gate_no (n : Noise) : D.gateLaw n false = (1 + n.p) / 2 := by
  have he := (D.gateLaw n).sum_eq_one
  rw [Fintype.sum_bool, D.gate_yes] at he
  linarith

theorem no_double (n : Noise) : D.flagLaw n (true, true) = 0 := by
  rw [flagLaw, ProbDist.map_apply]
  apply Finset.sum_eq_zero
  intro w _
  cases h : flag D.first w <;> simp [marks, priority, reply, h]

theorem flag_first (n : Noise) : D.flagLaw n (true, false) = star.q / 2 := by
  rw [← D.first_rate, ← flag_mass n D.mask D.mask]
  rw [flagLaw, ProbDist.map_apply, Law.mass]
  apply Finset.sum_congr rfl
  intro w _
  cases h : flag D.first w <;> simp [source, marks, priority, reply, h]

theorem flag_last (n : Noise) :
    D.flagLaw n (false, true) = (1 - (1 - n.p) * star.q) * star.r / 2 := by
  change _ = Priority.second n.p star.q star.r
  rw [← D.first_rate, ← D.last_rate, ← Priority.reply_mass n D.mask D.mask]
  rw [flagLaw, ProbDist.map_apply, Law.mass]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : flag D.first w = true <;> simp [source, marks, priority, reply, h]

theorem quiet (n : Noise) :
    D.flagLaw n (false, false) =
      1 - star.q / 2 - (1 - (1 - n.p) * star.q) * star.r / 2 := by
  have he := (D.flagLaw n).sum_eq_one
  rw [Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool, D.flag_first, D.flag_last, D.no_double] at he
  linarith

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
