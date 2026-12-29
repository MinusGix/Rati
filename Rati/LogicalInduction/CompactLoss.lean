/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadStage
import Rati.LogicalInduction.EffectiveReaderTransfer

/-!
# No common loss deadline for a single reader

The trader tests just the diagonal quote each day. Its first small
discount prompts an oversized purchase. After that it sells on small
discounts and buys on large ones. The initial purchase changes the risk
bound by a finite amount on each path, but even binary quotes can put
an arbitrarily deep first loss arbitrarily late.
-/

namespace Rati.LogicalInduction.Compact.Loss

open Finset OpenFrontier Universal Universal.Effective
open Diagonal (discount orders mark marks_iff)
open Spread.Stage (count Plays)
open Moving.Gate (limit_unit)

variable {P Q : Market ℕ ℚ} {n N : ℕ}

/-- A single yes or no question with a threshold determined by how
many times the answer was yes on earlier dates. -/
def hit (P : Market ℕ ℚ) (n k : ℕ) : Bool :=
  decide (discount P n < Signal.limit k)

private def base (P : Market ℕ ℚ) (n : ℕ) : ℚ :=
  let k := count (hit P) n
  if hit P n k then -((k : ℚ) + 1) else 1

private theorem plays (P : Market ℕ ℚ) : Plays (hit P) (discount P) (base P) where
  bounds n := by
    simp only [base]
    split <;> constructor <;> first
      | exact le_rfl
      | exact (neg_nonpos.mpr (by positivity)).trans zero_le_one
  sale n yes := (of_decide_eq_true yes).le
  buy n no := by
    have le : Signal.limit (count (hit P) n) ≤ discount P n :=
      le_of_not_gt fun small => no (decide_eq_true small)
    exact ⟨(half_le_self (limit_unit _).1.le).trans le, by simp [base, no]⟩
  neg n neg := by
    have yes : hit P n (count (hit P) n) := decide_eq_true (neg.trans (limit_unit _).1)
    simp only [base, ite_eq_left yes]
    exact neg_nonpos.mpr (by positivity)

/-- Each sale risks a geometric installment. If sales stop the
discount on every subsequent purchase is bounded away from zero.
Otherwise each large sale has a live world where it pays out. -/
private theorem base_exploits (P : Market ℕ ℚ) :
    ExploitsStream bits bitPayoff P (orders (base P)) := by
  have ok := plays P
  have low (n : ℕ) : -1 ≤ mark (discount P) (base P) (n + 1) := ok.reserve _
  refine ⟨⟨2, (marks_iff P _ (-2 ≤ ·)).mpr fun n => ?_⟩, ?_⟩
  · constructor <;> linarith only [low n, (ok.bounds n).2]
  intro M
  by_contra! bound
  have capped := (marks_iff P (base P) (· ≤ M)).mp bound
  obtain ⟨k, high⟩ := exists_nat_gt M
  by_cases reach : ∃ n, k < count (hit P) n
  · obtain ⟨n, late, sale⟩ := Spread.Stage.large reach
    have size : base P n = -((count (hit P) n : ℚ) + 1) := by simp [base, sale]
    have big := high.trans_le (Nat.cast_le.mpr late)
    linarith only [low n, (capped n).2, size, big]
  push Not at reach
  obtain ⟨n, gain⟩ := ok.rise reach M
  exact gain.not_ge (capped n).1

/-- On the first small discount buy enough shares to lose more than
the date index on a binary path. Every later order follows `base`. -/
def size (n k : ℕ) (yes : Bool) : ℚ :=
  if yes then (if k = 0 then 2 * n + 1 else -((k : ℚ) + 1)) else 1

def quantity (P : Market ℕ ℚ) (n : ℕ) : ℚ :=
  let k := count (hit P) n
  size n k (hit P n k)

noncomputable def reader (P : Market ℕ ℚ) : Trader ℕ ℚ := orders (quantity P)

theorem diagonal (eq : ∀ i ≤ n, P i i = Q i i) : reader P n = reader Q n := by
  have same (i : ℕ) (le : i ≤ n) : hit P i = hit Q i := by
    funext k
    unfold hit discount
    rw [eq i le]
  have old := Spread.Stage.past n (fun i lt => same i lt.le)
  simp only [reader, orders, quantity, old, same n le_rfl]

theorem causal : IsCausal reader := fun _ _ _ eq => diagonal fun i le => congrFun (eq i le) _

theorem locality (n : ℕ) :
    ∃ s : Finset (ℕ × ℕ), (∀ c ∈ s, c.1 ≤ n) ∧
      ∀ P Q : Market ℕ ℚ, (∀ c ∈ s, P c.1 c.2 = Q c.1 c.2) → reader P n = reader Q n := by
  refine ⟨(range (n + 1)).image (fun i => (i, i)), ?_, fun _ _ eq => diagonal fun i le =>
    eq (i, i) (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le le)))⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
  exact Nat.le_of_lt_succ (mem_range.mp hi)

/-- Even on arbitrary rational paths, there are only finitely many
possible portfolios at each date. -/
theorem finite_range (n : ℕ) : (Set.range (fun P => reader P n)).Finite := by
  have bound (P : Market ℕ ℚ) (i : ℕ) : count (hit P) i ≤ i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [count]
      split
      · exact Nat.succ_le_succ ih
      exact ih.trans (Nat.le_succ _)
  let order (u : ℕ × Bool) : Portfolio ℕ ℚ := Finsupp.single n (size n u.1 u.2)
  have finite := (Set.finite_Iic n).prod (Set.finite_univ (α := Bool))
  refine (finite.image order).subset ?_
  rintro _ ⟨P, rfl⟩
  exact ⟨(_, hit P n (count (hit P) n)), ⟨bound P n, Set.mem_univ _⟩, rfl⟩

private theorem tail (P : Market ℕ ℚ) :
    ∃ i, ∀ n ≥ i, quantity P n = base P n := by
  have mono : Monotone (count (hit P)) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [count]
    split <;> omega
  by_cases raised : ∃ i, 0 < count (hit P) i
  · obtain ⟨i, pos⟩ := raised
    exact ⟨i, fun n le => by simp [quantity, size, base, (pos.trans_le (mono le)).ne']⟩
  refine ⟨0, fun n _ => ?_⟩
  have no : ¬ hit P n (count (hit P) n) :=
    fun yes => raised ⟨n + 1, by simp [count, yes]⟩
  simp [quantity, size, base, no]

/-- Every path has its own finite downside bound. Even the unit-price
restriction can be dropped for this strategy. -/
theorem exploits (P : Market ℕ ℚ) : ExploitsStream bits bitPayoff P (reader P) := by
  obtain ⟨i, eq⟩ := tail P
  have bounded (j : ℕ) : ∃ b : ℚ, ∀ w ∈ bits.atDay 0, |bitPayoff w j| ≤ b := by
    refine ⟨1, fun w _ => ?_⟩
    unfold bitPayoff
    split <;> norm_num
  have zero : FiniteCost (fun _ => (0 : ℚ)) := ⟨fun _ => le_rfl, 0, by simp⟩
  obtain ⟨M, _, cap⟩ := Reader.close_of_tail (P := P) (Q := P)
    (T := reader P) (T' := orders (base P)) bounded zero
    ⟨i, fun n le w _ => by simp [dayProfit, reader, orders, eq n le]⟩
  exact Reader.exploits_of_gap (M := M) (base_exploits P)
    (fun n w hw => (le_abs_self _).trans (cap n w hw))

/-- The same two prices suffice at every coordinate and for all horizons. -/
def trial (N : ℕ) : Market ℕ ℚ := fun n _ => if n < N then 0 else 1

theorem binary (N n j : ℕ) : trial N n j = 0 ∨ trial N n j = 1 := by
  unfold trial
  split <;> simp

theorem unit (N : ℕ) : Reader.UnitPrices (trial N) := by
  intro n j
  unfold trial
  split <;> norm_num

private theorem initial (le : n ≤ N) : count (hit (trial N)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, ih (Nat.le_of_succ_le le)]
    norm_num [hit, discount, trial, show n < N from le, Signal.limit]

private theorem buy (lt : n < N) : quantity (trial N) n = 1 := by
  norm_num [quantity, size, initial lt.le, hit, discount, trial, lt, Signal.limit]

private theorem earned (le : n ≤ N) :
    mark (discount (trial N)) (quantity (trial N)) n = n := by
  unfold mark
  calc
    _ = ∑ _i ∈ range n, (1 : ℚ) := by
      refine sum_congr rfl fun i hi => ?_
      have lt := (mem_range.mp hi).trans_le le
      simp [buy lt, discount, trial, lt]
    _ = _ := by simp

/-- Before the first high quote all worlds show a nonnegative profit. -/
theorem before (lt : n < N) {w : ℕ → Bool} (live : w ∈ bits.atDay n) :
    worldProfit (trial N) bitPayoff (reader (trial N)) w n =
      if w n then (n : ℚ) + 1 else n := by
  rw [reader, Diagonal.profit _ _ _ live, earned lt, buy lt, Nat.cast_succ]
  simp

/-- The first high quote produces a loss exceeding the entire test horizon. -/
theorem at_trial (N : ℕ) :
    ∃ w ∈ bits.atDay N, worldProfit (trial N) bitPayoff (reader (trial N)) w N =
      -((N : ℚ) + 1) := by
  have live : (fun i => decide (i < N)) ∈ bits.atDay N := fun i hi => by simp [hi]
  have size : quantity (trial N) N = 2 * N + 1 := by
    norm_num [quantity, size, initial le_rfl, hit, discount, trial, Signal.limit]
  have past := earned (le_refl N)
  unfold mark at past
  refine ⟨_, live, ?_⟩
  rw [reader, Diagonal.profit _ _ _ live, mark, sum_range_succ, past, size]
  simp [discount, trial]
  ring

theorem loss (N : ℕ) :
    ∃ w ∈ bits.atDay N, ∀ k ≤ N,
      worldProfit (trial N) bitPayoff (reader (trial N)) w N < -(k : ℚ) := by
  obtain ⟨w, live, eq⟩ := at_trial N
  refine ⟨w, live, fun k le => ?_⟩
  rw [eq, neg_lt_neg_iff]
  exact (Nat.cast_le.mpr le).trans_lt (lt_add_one _)

/-- Even for a fixed loss threshold a binary price path can postpone
the first violation past any proposed deadline. -/
theorem no_deadline (k N : ℕ) :
    ∃ P : Market ℕ ℚ, (∀ n j, P n j = 0 ∨ P n j = 1) ∧
      (∀ n ≤ N, ∀ w ∈ bits.atDay n, 0 ≤ worldProfit P bitPayoff (reader P) w n) ∧
      ∃ n > N, ∃ w ∈ bits.atDay n, worldProfit P bitPayoff (reader P) w n < -(k : ℚ) := by
  let m := max k (N + 1)
  have late : N < m := Nat.lt_of_succ_le (le_max_right ..)
  obtain ⟨w, live, low⟩ := loss m
  refine ⟨_, binary m, fun n le v hv => ?_, m, late, w, live, low k (le_max_left ..)⟩
  rw [before (le.trans_lt late) hv]
  split <;> positivity

end Rati.LogicalInduction.Compact.Loss
