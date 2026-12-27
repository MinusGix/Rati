/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesSilence

/-!
# Blackwell comparisons with the same marked report and speaking order
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel Rati.Learning Dialogue

variable {μ : Law Bool} {i : Binary.Report} {m k : Mode}

/-- Order on the replies when a first mark was sent. Full and stop
are both silent on this branch. -/
def Mode.covers (m k : Mode) :=
  k = .stop ∨ k = .full ∨ m = k ∨ m = .bit ∨ m = .split ∨ m = .heavy ∧ k = .rare

instance (m k : Mode) : Decidable (m.covers k) := by unfold Mode.covers; infer_instance

theorem hit_order (a : μ.p i.2 < 1 / 2) :
    (experiment μ (probe i m)).BlackwellDominates (experiment μ (probe i k)) ↔
      m.covers k := by
  rw [probe_order]
  have ab (f g : Bool → ℝ) : f ≤ g ↔ f i.1 ≤ g i.1 ∧ f (!i.1) ≤ g (!i.1) := by
    cases i.1 <;> simp [Pi.le_def,Bool.forall_bool,and_comm]
  rw [ab]
  have b := μ.pos i.2
  have c : μ.p i.2 < 1 - μ.p i.2 := by linarith only [a]
  have e := sub_lt_self (1 : ℝ) b
  have f := b.trans c
  have t := c.trans e
  cases m <;> cases k <;>
    simp [silence,Mode.covers,b.not_ge,b.le,c.not_ge,c.le,e.not_ge,e.le,f.not_ge,f.le,t.not_ge,t.le]

theorem miss_simulates (h : k = .full → m = .full) :
    (experiment μ (reply i m false)).BlackwellDominates (experiment μ (reply i k false)) := by
  by_cases a : m = .full
  · subst m
    let G : Channel (Bool × Bool) (Bool × Bool) ℝ :=
      ⟨fun z => experiment μ (reply i k false) z.1⟩
    refine ⟨G,?_⟩
    ext x z
    cases x <;> simp [G,Fintype.sum_prod_type,experiment_apply,two_faces μ _ i.2,reply]
  have b := mt h a
  simp only [show reply i m false = reply i k false by funext y; simp [reply,a,b]]
  exact Channel.BlackwellDominates.refl _

/-- Exact comparison with the same marked bit and first speaker. -/
theorem record_order (a : μ.p i.2 < 1 / 2) :
    (signal μ μ (record i m)).BlackwellDominates (signal μ μ (record i k)) ↔
      (k = .full → m = .full) ∧ m.covers k := by
  have tag : (signal μ μ (record i m)).BlackwellDominates (signal μ μ (record i k)) ↔
      (experiment μ (reply i m false)).BlackwellDominates (experiment μ (reply i k false)) ∧
      m.covers k := by
    rw [record,record,signal_talk,signal_talk,Channel.tagged_iff _ _ _ (complete_mark μ i),
      Bool.forall_bool,← hit_order a]
    rfl
  refine ⟨fun h => ⟨?_,(tag.mp h).2⟩,fun d => tag.mpr ⟨miss_simulates d.1,d.2⟩⟩
  intro f
  subst k
  by_contra b
  have test : ∀ (j : Binary.Report) (u : Mode), u ≠ .full →
      SupportSubset (record j u) (!j.1, !j.1) (!j.1, j.1) := by decide
  have fail : ∀ j : Binary.Report, ¬SupportSubset (record j .full) (!j.1, !j.1) (!j.1, j.1) := by
    decide
  exact fail i ((test i m b).garble h)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
