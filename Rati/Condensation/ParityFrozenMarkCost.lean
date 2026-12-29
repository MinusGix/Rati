/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenMarked
import Rati.Condensation.TwoReaderExtra
import Rati.Condensation.ForecastCut

/-!
# An arbitrarily small extra storage charge buys a linear simulation rate

The same selection, private mask laws and label work on the entire
low-noise interval, including the crossing. Only the original two
readers have access to the private records.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader
open SampleConversion Filter Topology Channel.MixtureBudget CountSimulation

namespace Selection

variable (s : Selection)

/-- Even the most informative frozen optimum cannot reproduce
this refinement exactly. -/
theorem strict_gate (D : Device) : ¬ D.gates.BlackwellDominates s.archive := by
  rintro ⟨T,hT⟩
  have he (x : Noise) := (congrArg (fun K : Channel Noise (Bool × Bool) ℝ =>
    K x (false,true)) hT).trans (s.entries x).2.1
  simp only [Channel.comp_apply, Fintype.sum_bool, Device.gates, D.gate_yes, D.gate_no] at he
  have h₁ := he ⟨1/4,by norm_num,by norm_num⟩
  have h₂ := he ⟨1/8,by norm_num,by norm_num⟩
  dsimp only at h₁ h₂
  linarith only [h₁,h₂, (T true).nonneg (false,true), s.pos]

def cost (x : Noise) := worst (s.base x) obs (raw obs label)

theorem strict (x : Noise) : optimum x < s.cost x := by
  have hd : Decodes (fun i => obs i ∘ (id : Input → Input)) (raw obs label) :=
    raw_decodes _ _
  have hp (n : Noise) : (s.base n).Push (law n s.mask s.mask) id := (s.base n).push_id
  refine (optimum_le (hp x) hd).lt_of_ne ?_
  intro he
  obtain ⟨D⟩ := devices
  apply s.strict_gate D
  refine (D.classify hp hd he.symm).from_gates.trans (coarser s.base ?_)
  intro w z hz
  simpa [raw] using hz

theorem extra (x : Noise) (hx : x.p ≤ star.p) :
    s.cost x ≤ optimum x + binEntropy (s.rate * x.p) := by
  have ho : OptimalShared x s.mask s.mask id fire :=
    Or.inl ⟨hx,true,fun _ _ => Iff.rfl⟩
  have hg : objective (s.base x) obs fire = optimum x :=
    (ho.costs (s.base x).push_id).1.trans (optimum_eq_pinScore x).symm
  rw [cost,raw_worst,← hg,← s.mark_mass,← Law.H_binary]
  exact extra_record (s.base x) obs fire mark

/-- A uniform storage tolerance across the full gate regime.
The rate in the last clause is sharp for this specific encoder. -/
theorem affordable {ε : ℝ} (he : 0 < ε) :
    ∃ a : Selection,
      Decodes (obs (U:=Bool) (V:=Bool)) (raw obs label) ∧
      (∀ x : Noise, x.p ≤ star.p → a.cost x ∈ Ioo (optimum x) (optimum x + ε)) ∧
      (∀ D, a.archive.BlackwellDominates (Device.gates D)) ∧
      ∀ M N, Tendsto N atTop atTop →
        (Vanishing a.archive disagreements M N ↔ AtLeast M N (1 / a.rate)) := by
  obtain ⟨r,hp,hu,hh⟩ := Law.Forecast.tolerance he
  let a : Selection := ⟨r,hp,hu⟩
  refine ⟨a,raw_decodes _ _,fun x hx => ⟨a.strict x,(a.extra x hx).trans_lt ?_⟩,
    a.keep_gate, fun _ _ hn => a.sharp hn⟩
  have h : a.rate * x.p < r :=
    mul_lt_of_lt_one_right hp (by linarith only [x.small] : x.p < 1)
  rw [one_div] at hu
  exact add_lt_add_right ((binEntropy_strictMonoOn ⟨(mul_pos hp x.pos).le,h.le.trans hu⟩
    ⟨hp.le,hu⟩ h).trans hh) _

end Selection

end Rati.Condensation.NoisyParity.Masks.Frozen
