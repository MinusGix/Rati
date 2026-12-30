/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoff

/-!
# A block with an auxiliary account

Every continuing order on the distant copy is a sale by the auxiliary
account. A purchase after the opening date can only cover part of those
sales. The other two accounts each need room for at most one purchase
at a time, even at the final transfer.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Finset
open Relay (lot lot_pos stake stake_pos one_le_stake)

namespace Tape

variable {k i : ℕ} {u v : Tape} {f : ℚ}

/-- A partial current order continues the run exactly when there is
no full purchase on the other leg. -/
def More (u : Tape) (k i : ℕ) : Prop :=
  (u i).quantity true ≠ -stake k ∧ (u i).quantity true ≠ 1 ∧ (u i).quantity false ≠ 1

private theorem terminal (u : Tape) (k : ℕ) :
    ∃ i, ¬(i + 1 < length k ∧ u.More k i) :=
  ⟨length k, fun h => (Nat.not_lt.mpr (Nat.le_succ _)) h.1⟩

open Classical in
noncomputable def stop (u : Tape) (k : ℕ) : ℕ :=
  Nat.find (terminal u k)

theorem ends (u : Tape) (k : ℕ) : ¬(u.stop k + 1 < length k ∧ u.More k (u.stop k)) := by
  classical
  exact Nat.find_spec (terminal u k)

theorem before (lt : i < u.stop k) : i + 1 < length k ∧ u.More k i := by
  classical
  exact not_not.mp (Nat.find_min (terminal u k) lt)

theorem inside (u : Tape) (k : ℕ) : u.stop k < length k := by
  by_contra! h
  have pos : 0 < length k := by unfold length; omega
  have := (before (u := u) (k := k) (i := length k - 1) (by omega)).1
  omega

/-- The decision to trade today uses only earlier orders. -/
theorem active (u : Tape) (k i : ℕ) :
    i ≤ u.stop k ↔ i < length k ∧ ∀ j < i, u.More k j := by
  constructor
  · exact fun le => ⟨le.trans_lt (u.inside k), fun _ lt => (before (lt.trans_le le)).2⟩
  rintro ⟨hit, prev⟩
  exact le_of_not_gt fun lt => u.ends k ⟨(Nat.succ_le_of_lt lt).trans_lt hit, prev _ lt⟩

theorem active_congr (same : ∀ j < i, u j = v j) : i ≤ u.stop k ↔ i ≤ v.stop k := by
  simp only [active, More]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun lt => by rw [same j lt]

theorem stop_congr (same : ∀ j < length k, u j = v j) : u.stop k = v.stop k := by
  apply le_antisymm
  · exact (active_congr (k := k)
      (fun i ih => same i (ih.trans (u.inside k)))).mp le_rfl
  exact (active_congr (k := k)
    (fun i ih => same i (ih.trans (v.inside k)))).mpr le_rfl

def Advance (u : Tape) (k : ℕ) : Prop :=
  (u (u.stop k)).quantity true = -stake k ∨ u.More k (u.stop k)

noncomputable def net (u : Tape) (k : ℕ) : Amounts :=
  fun s => ∑ i ∈ range (u.stop k + 1), u.cash k i s

theorem close_congr (same : ∀ j < length k, u j = v j) :
    (u.Advance k ↔ v.Advance k) ∧ u.net k = v.net k := by
  have eq := stop_congr same
  constructor
  · unfold Advance More
    rw [same _ (u.inside k), eq]
  funext s
  rw [net, net, eq]
  refine sum_congr rfl fun i hi => ?_
  simp only [cash, part, same i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt (v.inside k))]

theorem Valid.sale (ok : u.Valid k f) (lt : i < length k) (next : u.More k i) :
    (u i).quantity false = -lot k :=
  (((ok i lt).fork.resolve_left next.1).resolve_left next.2.1).resolve_left next.2.2

theorem level_pos (k : ℕ) (pos : 0 < f) (i : ℕ) : 0 < level k f i := by
  have sp := stake_pos k
  have rp : 0 < Relay.ratio k := lt_of_lt_of_le (by norm_num) (Relay.large_ratio k)
  unfold level
  positivity

theorem level_first (k : ℕ) (pos : 0 < f) (i : ℕ) : level k f 0 ≤ level k f i := by
  have high : 1 ≤ Relay.ratio k := le_trans (by norm_num) (Relay.large_ratio k)
  have sp := stake_pos k
  unfold level
  apply div_le_div_of_nonneg_left (by positivity) (one_pos.trans_le (one_le_pow₀ high))
  exact pow_le_pow_right₀ high (by omega)

theorem level_le (k : ℕ) (pos : 0 < f) (i : ℕ) : 4 * stake k * level k f i ≤ f := by
  have high : 1 ≤ Relay.ratio k := le_trans (by norm_num) (Relay.large_ratio k)
  have sp : 0 < 4 * stake k := mul_pos (by norm_num) (stake_pos k)
  rw [mul_comm, ← le_div_iff₀ sp]
  exact div_le_self (div_pos pos sp).le (one_le_pow₀ high)

private theorem level_next (lt : i + 1 < length k) :
    level k f (i + 1) = Relay.ratio k * level k f i := by
  have pos := lt_of_lt_of_le (by norm_num : (0 : ℚ) < 128) (Relay.large_ratio k)
  rw [level, level, show length k - i - 1 = (length k - (i + 1) - 1) + 1 by omega, pow_succ]
  field_simp

private theorem prior_cost (pos : 0 < f) (lt : i < length k) :
    ∑ j ∈ range i, 2 * stake k * level k f j ≤ level k f i / 16 := by
  induction i with
  | zero => simpa using div_nonneg (level_pos k pos 0).le (by norm_num : (0 : ℚ) ≤ 16)
  | succ i ih =>
    have bound := ih (Nat.lt_of_succ_lt lt)
    rw [sum_range_succ, level_next lt, Relay.ratio]
    linarith only [bound, level_pos k pos i, mul_le_mul_of_nonneg_right (one_le_stake k)
      (level_pos k pos i).le]

private theorem total_cost (pos : 0 < f) (lt : i < length k) :
    ∑ j ∈ range (i + 1), 2 * stake k * level k f j ≤ f := by
  rw [sum_range_succ]
  linarith only [prior_cost pos lt, level_le k pos i, level_pos k pos i,
    mul_le_mul_of_nonneg_right (one_le_stake k) (level_pos k pos i).le]

/-- Splitting by sign assigns the whole later-copy order to just one
account. Its downside therefore bounds both parts individually. -/
private theorem assigned (s : Role) (other : s ≠ .right) :
    u.part k i s = 0 ∨ u.part k i s = (u i).quantity false := by
  cases s with
  | right => contradiction
  | left =>
    simp only [part, assign]
    split
    · exact max_choice ..
    split
    · exact min_choice ..
    exact .inl rfl
  | aux =>
    simp only [part, assign]
    split
    · exact min_choice ..
    split
    · exact max_choice ..
    exact .inr rfl

private theorem Valid.left_cost (ok : u.Valid k f) (pos : 0 < f) (lt : i < length k)
    {s : Role} (other : s ≠ .right) : -level k f i / 8 ≤ u.cash k i s := by
  rw [cash, decide_eq_false other]
  rcases assigned (u := u) (k := k) (i := i) s other with zero | full
  · rw [zero, zero_mul]
    linarith only [level_pos k pos i]
  rw [full]
  exact (ok i lt).costLeft

private theorem Valid.cost (ok : u.Valid k f) (pos : 0 < f) (lt : i < length k) (s : Role) :
    -(2 * stake k * level k f i) ≤ u.cash k i s := by
  by_cases other : s = .right
  · subst s
    exact (ok i lt).costRight
  linarith only [ok.left_cost pos lt other, level_pos k pos i,
    mul_le_mul_of_nonneg_right (one_le_stake k) (level_pos k pos i).le]

theorem Valid.loss (ok : u.Valid k f) (pos : 0 < f) (s : Role) (j : ℕ)
    (le : j ≤ u.stop k + 1) : -f ≤ ∑ i ∈ range j, u.cash k i s := by
  have bound : ∑ i ∈ range j, 2 * stake k * level k f i ≤ f :=
    (sum_le_sum_of_subset_of_nonneg (range_mono le)
      (fun i _ _ => mul_nonneg (mul_nonneg (by norm_num) (stake_pos k).le)
        (level_pos k pos i).le)).trans (total_cost pos (u.inside k))
  refine (neg_le_neg bound).trans ?_
  rw [← sum_neg_distrib]
  exact sum_le_sum fun i hi => ok.cost pos ((Nat.le_of_lt_succ
    ((mem_range.mp hi).trans_le le)).trans_lt (u.inside k)) s

theorem Valid.reserve (ok : u.Valid k f) (pos : 0 < f) (s : Role) : -f ≤ u.net k s :=
  ok.loss pos _ _ le_rfl

private theorem Valid.last (ok : u.Valid k f) (pos : 0 < f) (s : Role) :
    u.cash k (u.stop k) s - level k f (u.stop k) / 16 ≤ u.net k s := by
  rw [net, sum_range_succ, sub_eq_add_neg, add_comm]
  apply add_le_add_left
  refine (neg_le_neg (prior_cost pos (u.inside k))).trans ?_
  rw [← sum_neg_distrib]
  exact sum_le_sum fun i hi => ok.cost pos ((mem_range.mp hi).trans (u.inside k)) s

private theorem buyer (ok : u.Valid k f) (buy : (u (u.stop k)).quantity false = 1) :
    ∃ s, 8 * stake k * level k f (u.stop k) ≤ u.cash k (u.stop k) s := by
  have gain := (ok _ (u.inside k)).buyLeft buy
  by_cases early : u.stop k = 0
  · rw [early] at buy
    exact ⟨.left, by simpa [cash, part, assign, early, buy] using gain⟩
  exact ⟨.aux, by simpa [cash, part, assign, early, buy] using gain⟩

/-- On a restart one account earns at least three times a positive
allowance that bounds every account's net loss, including earlier slots. -/
theorem Valid.restart (ok : u.Valid k f) (pos : 0 < f) (stay : ¬ u.Advance k) :
    ∃ x : ℚ, level k f 0 / 4 ≤ x ∧ x ≤ f ∧ ∃ j, 3 * x ≤ u.net k j ∧
      ∀ i, -x ≤ u.net k i := by
  let i := u.stop k
  let t := level k f i
  have hit := u.inside k
  have tp : 0 < t := level_pos k pos i
  have first : level k f 0 ≤ t := level_first k pos i
  have enough : t ≤ stake k * t := le_mul_of_one_le_left tp.le (one_le_stake k)
  have small : 4 * stake k * t ≤ f := level_le k pos i
  have purchase : (u i).quantity true = 1 ∨ (u i).quantity false = 1 := by
    by_contra! h
    exact stay (.inr ⟨fun e => stay (.inl e), h⟩)
  rcases purchase with cur | later
  · have earn : t ≤ u.cash k i .right := (ok _ hit).buyRight cur
    refine ⟨t / 4, by linarith only [first], by linarith only [tp, enough, small],
      .right, ?_, ?_⟩
    · linarith only [tp, earn, ok.last pos .right]
    intro s
    by_cases side : s = .right
    · subst s
      linarith only [tp, earn, ok.last pos .right]
    linarith only [tp, ok.left_cost pos hit side, ok.last pos s]
  obtain ⟨s, earn⟩ := buyer ok later
  refine ⟨5 / 2 * stake k * t, by linarith only [first, enough, tp],
    by linarith only [tp, enough, small], s, ?_, fun r => ?_⟩
  · linarith only [tp, enough, earn, ok.last pos s]
  linarith only [tp, enough, ok.cost pos hit r, ok.last pos r]

end Tape
end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
