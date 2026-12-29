/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupScanExample
import Rati.LogicalInduction.UniversalGroupAdaptive

/-!
# An exact quote that expires before publication

A world can activate one claim, with any payoff between −1 and 1.
Claim `j` is retired as soon as program `j` on input `j` has returned a
number strictly smaller than the date. Daily support tests are primitive
recursive. Try the release schedule that first quotes claim `j` in
snapshot `j+1`.

Program 16 pairs two successors. Its output on 16 is 323. The scan
reads claim 16 on day 305 and publishes the answer on day 324, precisely
when the claim is retired. A single such delay illustrates the issue.
A separate diagonal argument supplies a safe target on which the scan
fails even the asymptotic safety criterion.

The final two theorems use a second support law. Each world still has
at most one active coordinate and exclusions are computably enumerable.
The learner can now choose any one linear question from its reply history.
-/

namespace LogicalScanExamples

open Rati.LogicalInduction Universal Groups ScanExample
open scoped Program
open Nat.Partrec (Code)
open Encodable (encode)
open Denumerable

def possible (i j : ℕ) : Bool := decide (i ≤ (Code.evaln i (ofNat Code j) j).getD i)

theorem possible_iff (i j : ℕ) : possible i j = true ↔ Together worlds i {j} := by
  rw [ScanExample.singleton, possible, decide_eq_true_eq, Pending]
  cases Code.evaln i (ofNat Code j) j <;> simp

#guard encode (Code.pair .succ .succ) == 16
#guard Code.evaln 305 (ofNat Code 16) 16 == some 323
#guard readDate 17 16 == 305
#guard [305, 323, 324].map (fun i => possible i 16) == [true, true, false]

def target : Market ℕ ℚ := fun i j => if i ≤ 323 ∧ j = 16 then 1 / 4 else 0
def reply (i : ℕ) := target i (Refresh.slot i)

#guard reply 305 == 1 / 4
#guard target 324 16 == 0
#guard [323, 324, 360, 361].map (fun i => decode Nat.succ reply i 16) == [0, 1/4, 1/4, 0]

theorem exact : (Refresh.coordinates ℚ).truthful target = reply := by
  funext i
  rw [Probe.truthful_eq]
  simp [Refresh.coordinates, Probe.scan, Probe.questions, reply, Refresh.slot]

theorem target_safe : IsLogicalInductorStream worlds eval Set.univ target := by
  have live := persistent_nonempty.mp base
  have quiet : Close worlds eval (fun _ => 0) target := by
    apply close_of_eventually_eq (m := 324)
    intro i hi
    funext j
    simp [target, show ¬i ≤ 323 by omega]
  apply quiet.safe_iff.mp
  refine li_of_eventually_centered (N := 0) (K := 1)
    (fun j => ⟨1, fun w hw => ScanExample.boxes.cube 0 w hw j⟩) (fun i _ => ?_)
  rw [centered_signed_iff (live i) (ScanExample.boxes.symm i) le_rfl]
  intro q b _
  rw [value_zero_left]
  linarith

/-- Any finite depth bound fails on the first publication date.
This witnesses one stale quote, which alone is compatible with safety. -/
theorem expired (K : ℚ) :
    ¬ Centered (worlds.atDay 324) eval (decode Nat.succ reply 324) K := by
  intro deep
  have gone : ¬ Together worlds 324 {16} := by
    have key : ofNat Code 16 = Code.pair .succ .succ :=
      ofNat_encode (Code.pair .succ .succ)
    have hit : 323 ∈ Code.evaln 324 (ofNat Code 16) 16 := by
      rw [key]
      norm_num [Code.evaln, Nat.pair]
    exact fun alive => (by decide : ¬324 ≤ 323) ((ScanExample.singleton _ _).mp alive _ hit)
  have silent (v) (hv : v ∈ worlds.atDay 324) : v 16 = 0 :=
    by_contradiction fun ne => gone ⟨v, hv, by simpa using ne⟩
  have flat : Spread (worlds.atDay 324) eval (Finsupp.single 16 1) 0 := by
    intro v hv w hw
    simp [eval, silent _ hv, silent _ hw]
  obtain ⟨v, hv⟩ := persistent_nonempty.mp base 324
  have bound := deep.abs_le_spread flat le_rfl v hv
  have price : decode Nat.succ reply 324 16 = 1 / 4 := by
    have date : last 324 = 17 := by
      rw [last, show 324 = 18 * 18 by rfl, Nat.sqrt_eq]
    have y : reply (readDate 17 16) = 1/4 := by
      rw [reply, slot_date]
      norm_num [target, readDate, Nat.pair]
    have tiny : (1/2 : ℚ) ^ readDate 17 16 < 1/4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show 3 ≤ readDate 17 16 by norm_num [readDate, Nat.pair])).trans_lt (by norm_num)
    simp only [decode, Function.comp_apply, date, snapshot, le_refl, ite_true, clip, y]
    rw [abs_of_pos (by norm_num), ite_eq_right tiny.not_ge]
  norm_num [value_single, eval, silent v hv, price] at bound

/-- Computable programs cover the constant targets and an unrestricted
decoder covers all targets. Every computable monotone scan schedule has
a moving target for which the exact output is exploitable. -/
theorem separation :
    (∃ ask publish, Program.SucceedsOn worlds ask publish) ∧ HasDecoder worlds ∧
      ¬ Program.Scan worlds ∧ ∃ P, IsLogicalInductorStream worlds eval Set.univ P ∧
        ¬ IsLogicalInductorStream worlds eval Set.univ
          (decode Nat.succ ((Refresh.coordinates ℚ).truthful P)) :=
  ⟨constants, decoder, no_scan,
    exact_failure Computable.succ (fun _ _ h => Nat.succ_le_succ h) Nat.lt_succ_self⟩

/-- A fixed stream admits learning of eventually constant inputs and
an unrestricted decoder. Every adaptive program pair fails even the
agreement test on moving inputs. -/
theorem adaptive_gap :
    ∃ W : WorldStream (ℕ → ℚ), (∀ i F, Together W i F → F.card ≤ 1) ∧
      (REPred fun u : ℕ × List ℕ => ¬ Together W u.1 u.2.toFinset) ∧
      (∃ ask publish, Program.Stabilizing W ask publish) ∧ HasDecoder W ∧
      ∀ ask publish, ¬ Program.Follows W ask publish := by
  obtain ⟨W, _, sparse, drop, _, _, stable, decoder, bad⟩ := Program.adaptive_separation
  exact ⟨W, sparse, drop, stable, decoder, bad⟩

/-- On that concrete pair construction the defeating target itself
has computable quotes. It may depend on both programs. -/
theorem computable_failure (ask publish : Code) :
    let W := Program.Diagonal.worlds
    ∃ P : Market ℕ ℚ, Computable₂ P ∧ IsLogicalInductorStream W eval Set.univ P ∧
      ¬ ∃ y Q, Program.MovingReplies ask P y ∧ Program.Quotes publish y Q ∧
        Approaches W eval P Q :=
  Program.Diagonal.computable_counterexample ask publish

end LogicalScanExamples
