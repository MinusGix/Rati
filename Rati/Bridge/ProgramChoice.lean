/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.MarketOrder
import Rati.LogicalInduction.Decision
import Rati.Modal.Agents

/-!
# Which program can I install after seeing cooperation?

A probe uses an unconditional program. The eventual deployment is a fresh
match against the same opponent type. Prices refer to payoffs of installing
whole programs. The planner cannot read the opponent's source, but the
installed modal programs can reason about their opponents.
-/

namespace Rati.Bridge.ProgramChoice

open Rati.Physics Rati.LogicalInduction Rati.LogicalInduction.Decision
open Rati.Modal Rati.Modal.Agents

inductive Opponent
  | fair
  | kind
  deriving DecidableEq, Repr

inductive Program
  | cooperate
  | defect
  | prudent
  deriving DecidableEq, Repr

instance : Fintype Opponent := ⟨{.fair, .kind}, by intro w; cases w <;> simp⟩
instance : Fintype Program := ⟨{.cooperate, .defect, .prudent}, by intro p; cases p <;> simp⟩

def install : ActionPD → Program
  | .C => .cooperate
  | .D => .defect

def code : Program → CanonicalBot
  | .cooperate => .cooperate
  | .defect => .defect
  | .prudent => .prudent

def other : Opponent → CanonicalBot
  | .fair => .fair
  | .kind => .cooperate

/-- Executable outcomes. The next theorem verifies both moves against
the modal arena under any nontrivial standard interpretation. -/
def game : Experiment Program Opponent (ActionPD × ActionPD) where
  run
    | .cooperate, _ => (.C, .C)
    | .defect, .fair => (.D, .D)
    | .defect, .kind => (.D, .C)
    | .prudent, .fair => (.C, .C)
    | .prudent, .kind => (.D, .C)

theorem modal_sound {α : Type*} [ProvabilityAlgebra α] [Nontrivial α] (M : StandardModel α)
    (p : Program) (w : Opponent) :
    ((game.run p w).1 = .C ↔ M.eval (canonicalCoop (code p) (other w))) ∧
    ((game.run p w).2 = .C ↔ M.eval (canonicalCoop (other w) (code p))) := by
  have cc := canonical_cooperate (α := α)
  have dd := canonical_defect (α := α)
  have ff := canonical_fair (α := α)
  have pp := canonical_prudent (α := α)
  have fc := M.sound (fairBot_vs_cooperateBot ff cc)
  have fd := fairBot_defects_vs_defectBot M ff dd
  have pf := prudentBot_vs_fairBot pp ff dd
  have pc := prudentBot_exploits_cooperateBot M pp cc
  cases p <;> cases w <;>
    simp [game, code, other, fc, fd, M.sound pf.1, M.sound pf.2, pc.1,
      cc _, dd _, M.eval_top, M.eval_bot]

def pay (w : Opponent) (p : Program) : ℚ :=
  let moves := game.run p w
  pdGame.u₁ moves.1 moves.2

/-- The probe reveals only the opponent's move. -/
def observe : Experiment ActionPD Opponent ActionPD :=
  (game.restrict install).observe Prod.snd

abbrev problem {A : Type} (menu : A → Program) :=
  DecisionTask.bestResponse observe (fun _ w a => pay w (menu a))

def blind (_ : Opponent) := ()

/-- With fixed moves only, the cooperative observation leaves incompatible
optimal decisions. -/
theorem fixed_fails : ¬ (problem install).Works blind := by
  let _ : Nonempty ActionPD := ⟨.C⟩
  rw [DecisionTask.works_iff]
  decide +kernel

/-- The richer deployment menu admits a common best response, even
without identifying the opponent at the point of installation. -/
theorem program_works : (problem (id : Program → Program)).Works blind := by
  let _ : Nonempty Program := ⟨.prudent⟩
  rw [DecisionTask.works_iff]
  decide +kernel

abbrev worlds : Finset Opponent := Finset.univ

/-- Same worlds, claims and observations. Both strict rankings of the
two unconditional commitments occur in unexploitable markets. -/
theorem opposite_rankings :
    (∃ P, IsLogicalInductorStream (WorldStream.const (worlds : Set Opponent)) pay Set.univ P ∧
      ∀ n, P n .defect < P n .cooperate) ∧
    (∃ P, IsLogicalInductorStream (WorldStream.const (worlds : Set Opponent)) pay Set.univ P ∧
      ∀ n, P n .cooperate < P n .defect) := by
  exact ⟨MarketOrder.can_prefer _ _ _ _ ⟨.fair, Finset.mem_univ _, by decide +kernel⟩,
    MarketOrder.can_prefer _ _ _ _ ⟨.kind, Finset.mem_univ _, by decide +kernel⟩⟩

/-- Only two causal spread traders are needed for the eventual ranking. -/
theorem prudent_wins {P : Market Program ℚ} {traders : Set (Trader Program ℚ)}
    (li : IsLogicalInductorStream (WorldStream.const (worlds : Set Opponent)) pay traders P)
    (c : MarketOrder.spread .prudent .cooperate P ∈ traders)
    (d : MarketOrder.spread .prudent .defect P ∈ traders) :
    ∃ N, ∀ n ≥ N, P n .cooperate < P n .prudent ∧ P n .defect < P n .prudent := by
  obtain ⟨i, hi⟩ := MarketOrder.eventual _ _ li c
    (by intro _ w _; cases w <;> decide +kernel)
    ⟨.kind, by simp [worlds], by decide +kernel⟩
  obtain ⟨j, hj⟩ := MarketOrder.eventual _ _ li d
    (by intro _ w _; cases w <;> decide +kernel)
    ⟨.fair, by simp [worlds], by decide +kernel⟩
  exact ⟨max i j, fun n h => ⟨hi n ((le_max_left _ _).trans h),
    hj n ((le_max_right _ _).trans h)⟩⟩

/-- Charge only the inspecting program for its additional work. -/
def priced (c : ℚ) (w : Opponent) (p : Program) :=
  pay w p - if p = .prudent then c else 0

/-- Any positive cost permits a market favoring each fixed move over
inspection. The two markets can assign different weights. -/
theorem cost_breaks_forcing (c : ℚ) (hc : 0 < c) (a : ActionPD) :
    ∃ P, IsLogicalInductorStream (WorldStream.const (worlds : Set Opponent))
      (priced c) Set.univ P ∧ ∀ n, P n .prudent < P n (install a) := by
  apply MarketOrder.can_prefer
  cases a
  · exact ⟨.fair, Finset.mem_univ _, by simp [priced, pay, game, install, hc]⟩
  · exact ⟨.kind, Finset.mem_univ _, by simp [priced, pay, game, install, hc]⟩

/-- The planner assigns mass q to FairBot. -/
def net (q c : ℚ) (p : Program) :=
  q * priced c .fair p + (1 - q) * priced c .kind p

theorem cost_iff (q c : ℚ) :
    net q c .cooperate < net q c .prudent ∧ net q c .defect < net q c .prudent ↔
      c < min (q / 2) ((1 - q) / 4) := by
  norm_num [net, priced, pay, game, pdGame, lt_min_iff]
  ring_nf
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

end Rati.Bridge.ProgramChoice
