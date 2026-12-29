/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderPulse

/-!
# The exact growth threshold for a moving half-unit price

If a computable function catches the active name infinitely often,
stretch time into intervals. On the first day of each interval, sell
every claim in this interval and the next. Each name is sold at most
twice. If a catch occurs anywhere in the interval, monotonicity puts
the first day's active name inside the sale.

The trader uses the computable function alone. It never learns whether
or when the active quote lies inside a particular sale.
-/

namespace Rati.LogicalInduction.Universal.Effective.Pulse

open Finset
open scoped Groups.Program

variable {f g : ℕ → ℕ}

/-- Next boundary after a checkpoint. -/
private def jump (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + 1 + (range (n + 1)).sup f

private theorem later (f : ℕ → ℕ) (n : ℕ) : n < jump f n :=
  (Nat.lt_succ_self _).trans_le (Nat.le_add_right ..)

private theorem reaches (f : ℕ → ℕ) {i k : ℕ} (le : i ≤ k) : f i < jump f k :=
  (le_sup (f := f) (mem_range.mpr (Nat.lt_succ_of_le le))).trans_lt
    (Nat.lt_add_of_pos_left (Nat.succ_pos _))

private theorem ordered (f : ℕ → ℕ) : Monotone (jump f) :=
  fun _ _ le => Nat.add_le_add (Nat.succ_le_succ le)
    (Finset.sup_mono (range_mono (Nat.succ_le_succ le)))

/-- Clock of the next sale. It advances only on sale days. -/
private def clock (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if clock f n = n then jump f n else clock f n

private theorem ahead (f : ℕ → ℕ) (n : ℕ) : n ≤ clock f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [clock]
    split
    · exact later f n
    · omega

private theorem covers (f : ℕ → ℕ) (t : ℕ) :
    ∃ n ≤ t, clock f n = n ∧ t < jump f n := by
  suffices ∃ n ≤ t, clock f n = n ∧ clock f (t + 1) = jump f n by
    obtain ⟨n, le, sale, eq⟩ := this
    exact ⟨n, le, sale, (ahead f (t + 1)).trans_eq eq⟩
  induction t with
  | zero => exact ⟨0, le_rfl, rfl, by simp [clock]⟩
  | succ t ih =>
    by_cases h : clock f (t + 1) = t + 1
    · exact ⟨t + 1, le_rfl, h, by rw [clock, ite_eq_left h]⟩
    obtain ⟨n, le, sale, eq⟩ := ih
    exact ⟨n, le.trans (Nat.le_succ _), sale, by rw [clock, ite_eq_right h, eq]⟩

open Computable in
private theorem jump_comp (hf : Computable f) : Computable (jump f) :=
  Primrec.nat_add.to_comp.comp succ
    (Groups.range_sup_computable (f := fun _ i => f i) (hf.comp snd) succ)

open Computable in
private theorem clock_comp (hf : Computable f) : Computable (clock f) := by
  let step (_ : ℕ) (v : ℕ × ℕ) := if v.2 = v.1 then jump f v.1 else v.2
  have choose : Primrec (fun v : ℕ × ℕ × ℕ => if v.1 = v.2.1 then v.2.2 else v.1) :=
    Primrec.ite (Primrec.eq.comp .fst (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd) .fst
  have ok : Computable₂ step := choose.to_comp.comp
    ((snd.comp snd).pair ((fst.comp snd).pair ((jump_comp hf).comp (fst.comp snd))))
  refine (nat_rec Computable.id (const 0) ok).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clock]
    exact congrArg (fun k => if k = n then jump f n else k) ih

private def line (c : ℚ) (m : ℕ) : Order ℕ := (List.range m).map fun j => (j, c)

private theorem line_comp (c : ℚ) : Computable (line c) :=
  (Primrec.list_map Primrec.list_range (Primrec.snd.pair (Primrec.const c)).to₂).to_comp

private def bit (m j : ℕ) : ℚ := if j < m then 1 else 0

private theorem shares_line (c : ℚ) (m j : ℕ) : shares (line c m) j = c * bit m j := by
  induction m with
  | zero => simp [line, bit]
  | succ m ih =>
    have eq : line c (m + 1) = line c m ++ [(m, c)] := by simp [line, List.range_succ]
    rw [eq, shares_append, Finsupp.add_apply, ih]
    simp only [shares_cons, shares_nil, add_zero, Finsupp.single_apply, bit]
    split_ifs <;> first | omega | ring

private def book (f : ℕ → ℕ) (c : ℚ) (n : ℕ) : Order ℕ :=
  line c (clock f n) ++ line c (jump f (clock f n))

private def level (f : ℕ → ℕ) (n j : ℕ) : ℚ :=
  bit (clock f n) j + bit (jump f (clock f n)) j

private theorem shares_book (c : ℚ) (n j : ℕ) :
    shares (book f c n) j = c * level f n j := by
  rw [book, shares_append, Finsupp.add_apply, shares_line, shares_line, level, mul_add]

/-- Only the change in cumulative sales needs to be traded. -/
private def sales (f : ℕ → ℕ) (n : ℕ) : Order ℕ := book f 1 n ++ book f (-1) (n + 1)

private noncomputable def trader (f : ℕ → ℕ) : Trader ℕ ℚ := fun n => shares (sales f n)

open Computable in
private theorem scheduled (hf : Computable f) : trader f ∈ schedules ℕ := by
  have eff (c : ℚ) : Computable (book f c) :=
    list_append.comp ((line_comp c).comp (clock_comp hf))
      ((line_comp c).comp ((jump_comp hf).comp (clock_comp hf)))
  exact ⟨sales f, list_append.comp (eff 1) ((eff (-1)).comp succ), fun _ => rfl⟩

private theorem quantity (n j : ℕ) : trader f n j = level f n j - level f (n + 1) j := by
  rw [trader, sales, shares_append, Finsupp.add_apply, shares_book, shares_book]
  ring

private theorem single_value (j : ℕ) (c : ℚ) (q : Portfolio ℕ ℚ) :
    value (fun k => if k = j then c else 0) q = q j * c := by
  unfold value Finsupp.sum
  rw [sum_eq_single j]
  · simp
  · intro k _ ne
    simp [ne]
  · intro off
    simp [Finsupp.notMem_support_iff.mp off]

private def cash (g f : ℕ → ℕ) (n : ℕ) : ℚ :=
  (level f (n + 1) (g n) - level f n (g n)) / 2

private def mark (f : ℕ → ℕ) (w : World) (n : ℕ) : ℚ :=
  level f n w.1 * (if w.2 then 1 else -1)

private theorem account (f g : ℕ → ℕ) (w : World) (n : ℕ) :
    worldProfit (market g) payoff (trader f) w n =
      (∑ i ∈ range (n + 1), cash g f i) - (mark f w (n + 1) - mark f w 0) := by
  have daily (i : ℕ) : dayProfit (market g) payoff (trader f) w i =
      cash g f i - (mark f w (i + 1) - mark f w i) := by
    rw [dayProfit, profit_value]
    unfold payoff market quote
    rw [single_value, single_value, quantity, quantity, cash, mark, mark]
    ring
  simp only [worldProfit, daily]
  rw [sum_sub_distrib, sum_range_sub]

private theorem level_le (f : ℕ → ℕ) (n j : ℕ) :
    0 ≤ level f n j ∧ level f n j ≤ 2 := by
  unfold level bit
  split_ifs <;> norm_num

private theorem exposure (f : ℕ → ℕ) (w : World) (n : ℕ) :
    mark f w n - mark f w 0 ≤ 2 := by
  have a := level_le f n w.1
  have b := level_le f 0 w.1
  unfold mark
  split <;> linarith

private theorem movement {n : ℕ} (sale : clock f n = n) (j : ℕ) :
    level f (n + 1) j - level f n j = bit (jump f (jump f n)) j - bit n j := by
  simp only [level, clock, sale, ite_true]
  ring

private theorem cash_nn (g f : ℕ → ℕ) (n : ℕ) : 0 ≤ cash g f n := by
  unfold cash
  by_cases h : clock f n = n
  · rw [movement h]
    have le := (later f n).trans (later f (jump f n))
    unfold bit
    split_ifs <;> first | omega | norm_num
  simp only [level, clock, ite_eq_right h, sub_self, zero_div, le_refl]

private theorem cash_often (inc : StrictMono g) (hit : ∀ N, ∃ t ≥ N, g t ≤ f t)
    (N : ℕ) : ∃ n ≥ N, cash g f n = 1 / 2 := by
  obtain ⟨t, late, paid⟩ := hit (jump f N)
  obtain ⟨n, before, sale, next⟩ := covers f t
  have large : N ≤ n := by
    by_contra! lt
    exact (late.trans_lt next).not_ge (ordered f lt.le)
  have hi := ((inc.monotone before).trans paid).trans_lt (reaches f next.le)
  refine ⟨n, large, ?_⟩
  rw [cash, movement sale]
  have lo : ¬g n < n := (inc.id_le n).not_gt
  simp [bit, hi, lo]

private theorem income (inc : StrictMono g) (hit : ∀ N, ∃ t ≥ N, g t ≤ f t)
    (k : ℕ) : ∃ n, (k : ℚ) / 2 ≤ ∑ i ∈ range (n + 1), cash g f i := by
  induction k with
  | zero => exact ⟨0, by simpa using cash_nn g f 0⟩
  | succ k ih =>
    obtain ⟨m, earned⟩ := ih
    obtain ⟨n, late, sale⟩ := cash_often inc hit (m + 1)
    have money := earned.trans (sum_le_sum_of_subset_of_nonneg (range_mono late)
      fun i _ _ => cash_nn g f i)
    refine ⟨n, ?_⟩
    rw [sum_range_succ, sale, Nat.cast_succ]
    linarith

/-- **Exact threshold.** For strictly increasing names a computable
upper bound on infinitely many dates suffices to exploit. -/
theorem safe_iff (inc : StrictMono g) :
    IsLogicalInductorStream worlds payoff (schedules ℕ) (market g) ↔
      ∀ f : ℕ → ℕ, Computable f → ∃ N, ∀ n ≥ N, f n < g n := by
  refine ⟨fun good f hf => ?_, safe⟩
  by_contra! hit
  apply good _ (scheduled hf)
  constructor
  · refine ⟨2, fun n w _ => ?_⟩
    rw [account]
    have nn := sum_nonneg (s := range (n + 1)) (fun i _ => cash_nn g f i)
    linarith only [exposure f w (n + 1), nn]
  intro M
  obtain ⟨k, large⟩ := exists_nat_gt (2 * M + 4)
  obtain ⟨n, earned⟩ := income inc hit k
  refine ⟨n, (0, true), trivial, ?_⟩
  rw [account]
  linarith only [large, earned, exposure f (0, true) (n + 1)]

end Rati.LogicalInduction.Universal.Effective.Pulse
