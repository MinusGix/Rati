/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceCell

/-!
# Selection thresholds with existence guaranteed

The hard examples here have a safe market at every input. In each
one there is a fixed cell for which no Borel rule can supply an
extendible quote, even with an arbitrary nonuniform completion.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

namespace Channel

theorem digits_hard (c : Channel D ℕ) (all : ∀ u, Through (L u))
    (blocked : Comparison.Obstruction L) :
    HardAt (bet (c.simulate digit (challenge L))) D (c.cell 0) := by
  refine obstructed ((c.digit_law _).trans (Set.eq_univ_of_forall all)) blocked
    (fun p => c.get 0 p = 0) ?_
  intro u P ok
  have good := challenge_correct.mp ((c.bet_sim _ _ _ _).mp ok)
  change ∀ n, L u (node (digits (propose (c.data P))) n) at good
  rw [digits_propose] at good
  exact ⟨_, good, Iff.rfl⟩

theorem bits_hard (c : Channel D Bool) (all : ∀ u, Through (L u))
    (blocked : Comparison.Obstruction L)
    (law : ∀ u P, Protects bits bitPayoff (T u) P ↔
      Protects bits bitPayoff (bet (watch L) u) (c.view zeroOne P)) :
    HardAt T D (c.cell 0) := by
  have eq : region T D = region (bet (c.simulate zeroOne (watch L))) D :=
    Set.ext fun u => exists_congr fun P => and_congr_right fun _ =>
      (law u P).trans (c.bet_sim _ _ _ _).symm
  refine obstructed (eq.trans ((c.bit_law _).trans (Set.eq_univ_of_forall all))) blocked
    (fun p => c.get 0 p = true) ?_
  intro u P ok
  obtain ⟨a, decoded, good⟩ := watch_iff.mp ((law _ _).mp ok)
  change Branch.Decodes (tape (quote (c.data P))) a at decoded
  rw [Profile.tape_quote] at decoded
  exact ⟨a, good, first_mark decoded⟩

end Channel

theorem funded_hard (live : Live D) :
    (Wide D).Infinite ↔ ∃ T : Family Unit, Local T ∧ Timely T ∧ Funded T ∧ Hard T D := by
  constructor
  · intro many
    obtain ⟨c⟩ := digits_channel live many
    obtain ⟨L, level, yes, no⟩ := Comparison.obstruction
    exact ⟨_, (c.simulate_read _ (challenge_read level.read)).locality,
      (c.simulate_time _ (challenge_early _)).causal, bet_funded _, _, c.digits_hard yes no⟩
  rintro ⟨T, h, time, paid, bad⟩ few
  exact bad.no_solver ((uniform_funded live).mp few T h time paid)

theorem countable_hard (live : Live D) :
    (Many D).Infinite ↔ ∃ T : Family ℕ, Local T ∧ Timely T ∧ Funded T ∧ Hard T D := by
  constructor
  · intro many
    obtain ⟨c⟩ := bits_channel live many
    obtain ⟨L, level, yes, no⟩ := Comparison.obstruction
    exact ⟨_, (c.simulate_read Channel.zeroOne (watch_read level.read)).locality,
      (c.simulate_time _ (watch_early _)).causal, bet_funded _, _,
      c.bits_hard yes no (c.bet_sim _ _)⟩
  rintro ⟨T, h, time, paid, bad⟩ few
  exact bad.no_solver ((uniform_countable live).mp few T h time paid)

theorem risk_hard (live : Live D) :
    (Many D).Infinite ↔ ∃ T : Family Unit, Local T ∧ Timely T ∧ Hard T D := by
  constructor
  · intro many
    obtain ⟨c⟩ := bits_channel live many
    obtain ⟨L, level, yes, no⟩ := Comparison.obstruction
    refine ⟨_, (c.simulate_read Channel.zeroOne (watch_read level.read).successes).risk,
      (c.simulate_time _ (watch_early _).successes).risk, _, c.bits_hard yes no ?_⟩
    intro u P
    rw [Channel.risk_sim, risk_iff]
    exact progress_iff L u (c.view Channel.zeroOne P)
  rintro ⟨T, h, time, bad⟩ few
  exact bad.no_solver ((uniform_risk live).mp few T h time)

end Existence

end Rati.LogicalInduction.Compact
