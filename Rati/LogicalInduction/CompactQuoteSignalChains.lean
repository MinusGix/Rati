/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainSolvent
import Rati.LogicalInduction.CompactQuoteSignalSeparation

/-!
# A failure of the screened chain test

On linked prices each fixed schedule can be answered. Even after
arbitrary finite screens, no chain breaks the test at some stake.
An expression trader still wins every day by using the price of a
claim that cannot be held. The finite-panel bound is essential.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Signal

open Announcement Announcement.Laws Announcement.Coverage
open BooleanFrontier
open Announcement.Mixtures (gain)
open Universal (FiniteUpside)

variable {x y t u : ℚ} {p : Bool → ℚ} {a : Gamble Bool ℚ} {q : Portfolio Bool ℚ}

theorem mimic : Chain.Represents worlds pay (fun _ => separate) (fun _ => linked) :=
  fun _ _ hp => same_books hp

theorem fixed_safe : Chain.OpenLoop worlds pay (fun _ => linked) :=
  (Chain.open_of_joint free_joint).replace mimic

theorem screened : Chain.ScreenTest worlds pay (fun _ => linked) :=
  (Chain.screened_of_individual free_joint.individual).replace mimic

theorem unbounded_signal : ¬ Chain.Screenable Set.univ pay linked := by
  intro bound
  apply dangerous
  exact screened.joint (n := 0) fun _ _ => ⟨bound, Set.Subset.trans linked_convex
    (includes (fun _ => linked) 0)⟩

end Signal

end Rati.LogicalInduction.Compact
