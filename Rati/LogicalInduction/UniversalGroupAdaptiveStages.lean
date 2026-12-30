/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveResponse
import Rati.LogicalInduction.UniversalGroupAdaptivePrefix

/-!
# Forcing a retirement after any finite past

Assign a row to the two programs, their current transcript and a fresh
small quote. If no certificate ever appeared on that row, the programs
would have to approach the constant continuation on both coordinates.
A sufficiently late pair of nonzero forecasts is itself a certificate.
The argument needs success only on safe, eventually constant targets
whose individual quotes are primitive recursive in the date and claim.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

variable {ask publish : Code} {i : ℕ} {c : ℚ} {v p : ℕ → ℚ}

/-- Terminate and approach the right answer on primitive recursive safe
targets that are eventually constant. No output safety is required. -/
def Prepared (ask publish : Code) : Prop :=
  ∀ P : Market ℕ ℚ, Primrec₂ P → IsLogicalInductorStream worlds eval Set.univ P →
    (∃ n p, ∀ i ≥ n, P i = p) →
    ∃ y Q, MovingReplies ask P y ∧ Quotes publish y Q ∧ Approaches worlds eval P Q

theorem prepared_of_recovers (success : Recovers worlds ask publish) : Prepared ask publish := by
  intro P _ safe _
  obtain ⟨y, Q, replies, quotes, _, near⟩ := success P safe
  exact ⟨y, Q, replies, quotes, near⟩

private theorem Prepared.run (ok : Prepared ask publish) {P : Market ℕ ℚ}
    (pr : Primrec₂ P)
    (safe : IsLogicalInductorStream worlds eval Set.univ P) (stable : ∃ n p, ∀ i ≥ n, P i = p) :
    let y := transcript ask P
    let Q := read publish y
    MovingReplies ask P y ∧ Quotes publish y Q ∧ Approaches worlds eval P Q := by
  obtain ⟨y, Q, replies, quotes, near⟩ := ok P pr safe stable
  have same : read publish y = Q := funext fun i => funext fun j => complete_eq (quotes i j)
  simpa only [replies.unique, same] using And.intro replies (And.intro quotes near)

theorem near_world (live : v ∈ worlds.atDay i) (nonneg : 0 ≤ c) :
    Within (worlds.atDay i) eval 0 (c • v) c := by
  simpa only [eval, id_eq, sub_zero, zero_add] using
    within_shift (eval := eval) (p := 0) live (zero i) nonneg

theorem centered (near : Within (worlds.atDay i) eval 0 p c) (small : c ≤ 1 / 4) :
    Centered (worlds.atDay i) eval p 3 := by
  have middle : Centered (worlds.atDay i) eval 0 1 := by
    rw [centered_signed_iff (live i) (boxes.symm i) le_rfl]
    intro q b _
    rw [value_zero_left]
    linarith
  exact middle.transfer zero_le_one near (by norm_num) (by linarith)

def amount (n : ℕ) : ℚ := (1 / 4 : ℚ) ^ (n + 2)

theorem amount_pos (n : ℕ) : 0 < amount n := by unfold amount; positivity

theorem amount_anti : Antitone amount :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right h 2)

theorem amount_small (n : ℕ) : amount n ≤ 1 / 16 :=
  (amount_anti (Nat.zero_le n)).trans (by norm_num [amount])

theorem amount_next (n : ℕ) : amount (n + 1) = amount n / 4 := by
  rw [amount, amount, show n + 1 + 2 = n + 2 + 1 by omega, pow_succ]
  ring

theorem baseline_primrec : Primrec₂ baseline :=
  Primrec.ite (Primrec.eq.comp (half_prim.comp .snd) .fst)
    (Primrec.snd.comp (Primrec.snd.comp (job_prim.comp .fst))) (.const 0)

/-- Only the part of the past market before `time` is used. -/
structure Past where
  time : ℕ
  market : Market ℕ ℚ

namespace Past

variable (h : Past)

noncomputable def row (ask publish : Code) : ℕ :=
  encode ((ask, publish), history (transcript ask h.market) h.time, amount h.time)

theorem data (ask publish : Code) :
    job (h.row ask publish) =
      ((ask, publish), history (transcript ask h.market) h.time, amount h.time) :=
  job_encode _

theorem starts (ask publish : Code) : start (h.row ask publish) = h.time := by
  simp [start, h.data, history]

theorem initial {P : Market ℕ ℚ} (ask publish : Code)
    (before : ∀ i < h.time, P i = h.market i) :
    history (transcript (job (h.row ask publish)).1.1 P) (start (h.row ask publish)) =
      (job (h.row ask publish)).2.1 := by
  rw [h.data, h.starts]
  exact transcript_prefix ask before

theorem forced (ok : Prepared ask publish) : ∃ s, Fires (h.row ask publish) s := by
  let a := h.row ask publish
  by_contra none
  have pr : Primrec (baseline a) := baseline_primrec.comp (.const a) .id
  obtain ⟨P, primitive, matchHist, after⟩ := primitive_continuation ask h.market h.time pr
  have init : history (transcript (job a).1.1 P) (start a) = (job a).2.1 := by
    rw [h.starts, h.data]
    exact matchHist
  have safe : IsLogicalInductorStream worlds eval Set.univ P := by
    have fixed : IsLogicalInductorStream worlds eval Set.univ (fun _ => baseline a) := by
      refine li_of_eventually_centered (N := 0) (K := 3)
        (fun j => ⟨1, fun _ hw => boxes.cube 0 _ hw j⟩) ?_
      intro i _
      rw [baseline_eq, show (job a).2.2 = amount h.time by rw [h.data]]
      exact centered (near_pair a i (fun s hit => (none ⟨s, hit⟩).elim) (amount_pos _).le)
        ((amount_small _).trans (by norm_num))
    exact (close_of_eventually_eq (W := worlds) (eval := eval) after).safe_iff.mpr fixed
  have success : Prepared (job a).1.1 (job a).1.2 := by rw [h.data]; exact ok
  obtain ⟨replies, quotes, near⟩ := success.run primitive safe ⟨_, _, after⟩
  let Q := read (job a).1.2 (transcript (job a).1.1 P)
  have eventually (j) (full : baseline a j = (job a).2.2) :
      ∃ n, ∀ i ≥ n, Q i j ≠ 0 := by
    obtain ⟨m, bound⟩ := near.claim j (n := 0) (b := 1) (fun w hw => boxes.cube 0 w hw j)
      _ (half_pos (amount_pos h.time))
    refine ⟨max m h.time, fun i hi eq => ?_⟩
    have close : |P i j - Q i j| ≤ amount h.time / 2 := bound i ((le_max_left ..).trans hi)
    rw [after i ((le_max_right ..).trans hi), full, eq, sub_zero,
      show (job a).2.2 = amount h.time by rw [h.data], abs_of_pos (amount_pos _)] at close
    linarith [amount_pos h.time]
  obtain ⟨l, first⟩ := eventually _ (baseline_left a)
  obtain ⟨r, second⟩ := eventually _ (baseline_right a)
  have tail : ∀ i ≥ start a, P i = baseline a := by rw [h.starts]; exact after
  exact none (fires_of_run init tail replies quotes (max l r)
    (first _ ((le_max_left ..).trans (Nat.le_add_left ..)))
    (second _ ((le_max_right ..).trans (Nat.le_add_left ..))))

variable (ok : Prepared ask publish)

noncomputable def choice := Classical.choose (h.forced ok)

theorem fires : Fires (h.row ask publish) (h.choice ok) :=
  Classical.choose_spec (h.forced ok)

noncomputable def finish := day (h.row ask publish) (h.choice ok)

theorem finish_ge : h.time ≤ h.finish ok := by
  rw [finish, day, h.starts]
  exact Nat.le_add_right ..

/-- Retain both quotes up to the certified date. Replace them by the
single surviving quote on that date. -/
noncomputable def quote (i : ℕ) : ℕ → ℚ :=
  if i < h.finish ok then baseline (h.row ask publish) else
    adjusted (h.row ask publish) (h.choice ok)

/-- A reserve that halves when the final answer is modified, then
halves again on moving to the next row. -/
noncomputable def reserve (i : ℕ) :=
  if i < h.finish ok then 4 * amount h.time else 2 * amount h.time

theorem positive (i : ℕ) : 0 < h.reserve ok i := by
  have := amount_pos h.time
  unfold reserve
  split <;> positivity

theorem cap (i : ℕ) : h.reserve ok i ≤ 4 * amount h.time := by
  rw [reserve]
  split
  · exact le_rfl
  linarith [amount_pos h.time]

theorem near (hi : i ≤ h.finish ok) :
    Within (worlds.atDay i) eval 0 (h.quote ok i) (h.reserve ok i) := by
  have paid : (job (h.row ask publish)).2.2 = amount h.time := by rw [h.data]
  rcases hi.eq_or_lt with eq | lt
  · subst i
    rw [quote, reserve, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _),
      adjusted, paid]
    exact near_world (response_live (h.fires ok)) (mul_nonneg zero_le_two (amount_pos _).le)
  have early : ∀ s, Fires (h.row ask publish) s → i < day (h.row ask publish) s :=
    fun s hit => (hit.unique (h.fires ok)).symm ▸ lt
  rw [quote, reserve, ite_eq_left lt, ite_eq_left lt, baseline_eq, paid]
  exact (near_pair _ _ early (amount_pos h.time).le).mono (by linarith [amount_pos h.time])

/-- Carry the actual modified prices into the next history. -/
noncomputable def extend : Past where
  time := h.finish ok + 1
  market i := if i < h.time then h.market i else h.quote ok i

theorem grows : h.time < (h.extend ok).time := Nat.lt_succ_of_le (h.finish_ge ok)

/-- On the resulting path the verified transcript is exact and both
forecasts computed from it are nonzero. -/
theorem outcome {P : Market ℕ ℚ} (agrees : ∀ i < (h.extend ok).time, P i = (h.extend ok).market i) :
    history (transcript ask P) (h.finish ok + 1) = updated (h.row ask publish) (h.choice ok) ∧
    read publish (transcript ask P) (h.finish ok) (left (h.row ask publish)) ≠ 0 ∧
    read publish (transcript ask P) (h.finish ok) (right (h.row ask publish)) ≠ 0 := by
  let a := h.row ask publish
  let s := h.choice ok
  have past (i) (hi : i < h.time) : P i = h.market i := by
    rw [agrees i (hi.trans (h.grows ok))]
    exact ite_eq_left hi
  have on (i) (lo : h.time ≤ i) (hi : i ≤ h.finish ok) : P i = h.quote ok i := by
    rw [agrees i (Nat.lt_succ_of_le hi)]
    exact ite_eq_right lo.not_gt
  have before (i) (lo : start a ≤ i) (hi : i < day a s) : P i = baseline a := by
    rw [show start a = h.time from h.starts _ _] at lo
    change i < h.finish ok at hi
    rw [on i lo hi.le, quote, ite_eq_left hi]
  have last : P (day a s) = adjusted a s := by
    change P (h.finish ok) = _
    rw [on _ (h.finish_ge ok) le_rfl, quote, ite_eq_right (lt_irrefl _)]
  have answer : value (P (day a s)) (shares (order s)) = value (baseline a) (shares (order s)) :=
    last ▸ same_answer a s
  have init := h.initial ask publish past
  have known := (h.fires ok).updated_history init before answer
  have both := (h.fires ok).forecast init before answer
  rw [h.data] at known both
  exact ⟨known, both⟩

/-- The retiring coordinate is silent and receives a nonzero forecast. -/
theorem failure {P : Market ℕ ℚ} (agrees : ∀ i < (h.extend ok).time, P i = (h.extend ok).market i) :
    let j := retire (h.row ask publish) (h.choice ok)
    (∀ w ∈ worlds.atDay (h.finish ok), w j = 0) ∧
      read publish (transcript ask P) (h.finish ok) j ≠ 0 := by
  have both := (h.outcome ok agrees).2
  refine ⟨retired (h.fires ok), ?_⟩
  rcases sides (h.row ask publish) (h.choice ok) with l | r
  · rw [l.1]
    exact both.1
  rw [r.1]
  exact both.2

theorem mistake {P : Market ℕ ℚ} (agrees : ∀ i < (h.extend ok).time, P i = (h.extend ok).market i) :
    ∃ j, (∀ w ∈ worlds.atDay (h.finish ok), w j = 0) ∧
      read publish (transcript ask P) (h.finish ok) j ≠ 0 :=
  ⟨_, h.failure ok agrees⟩

end Past

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal
