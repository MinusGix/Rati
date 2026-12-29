/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderGame

/-!
# Playing the diagonal game on the bit frontier

A trading rule observes precisely the diagonal discounts up to today.
The two game settlements give all the possible marks on the plausible
worlds of the original stream. Every finite valid discount history has a
market realizing it, so both solvency and finite deadlines transfer in
both directions.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open OpenFrontier

variable {f : Rule} {b H : ℚ} {N : ℕ} {P Q : Market ℕ ℚ}

/-- The strictly preceding discounts, most recent first. -/
def history (P : Market ℕ ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => discount P n :: history P n

/-- The order size after seeing today's quote. -/
def quantity (f : Rule) (P : Market ℕ ℚ) (n : ℕ) : ℚ :=
  f (history P n) (discount P n)

/-- The strategy only trades claim `n` on day `n`. -/
noncomputable def trade (f : Rule) (P : Market ℕ ℚ) : Trader ℕ ℚ :=
  orders (quantity f P)

theorem history_congr (eq : ∀ n < N, P n n = Q n n) : history P N = history Q N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [history, history, ih (fun i hi => eq i (by omega)), discount, discount, eq n (by omega)]

theorem trade_congr (f : Rule) (eq : ∀ n ≤ N, P n n = Q n n) :
    trade f P N = trade f Q N := by
  have same := history_congr (N := N) (fun i hi => eq i hi.le)
  simp only [trade, orders, quantity, same, discount, eq N le_rfl]

theorem trade_causal (f : Rule) : IsCausal (trade f) :=
  fun _ _ _ eq => trade_congr f fun i hi => congrFun (eq i hi) i

theorem history_length (P : Market ℕ ℚ) (n : ℕ) : (history P n).length = n := by
  induction n <;> simp [history, *]

theorem history_valid (unit : ∀ n, 0 ≤ P n n ∧ P n n ≤ 1) (n : ℕ) :
    Valid (history P n) := by
  induction n with
  | zero => simp [history, Valid]
  | succ n ih =>
    have hd : 0 ≤ discount P n ∧ discount P n ≤ 1 :=
      ⟨sub_nonneg.mpr (unit n).2, sub_le_self _ (unit n).1⟩
    simpa [Valid, history] using And.intro hd ih

/-- Every finite legal history occurs on a market with unit diagonal. -/
theorem history_realized {s : List ℚ} (ok : Valid s) :
    ∃ P : Market ℕ ℚ, (∀ n, 0 ≤ P n n ∧ P n n ≤ 1) ∧ history P s.length = s := by
  induction s with
  | nil => exact ⟨fun _ _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  | cons d s ih =>
    obtain ⟨P, unit, old⟩ := ih fun x hx => ok x (List.mem_cons_of_mem _ hx)
    obtain ⟨lo, hi⟩ := ok d List.mem_cons_self
    let Q : Market ℕ ℚ := fun n j => if n = s.length then 1 - d else P n j
    have same : history Q s.length = history P s.length :=
      history_congr fun i h => ite_eq_right h.ne
    refine ⟨Q, fun n => ?_, ?_⟩
    · dsimp only [Q]
      split
      · exact ⟨sub_nonneg.mpr hi, sub_le_self _ lo⟩
      exact unit n
    · rw [List.length_cons, history, same, old]
      simp [discount, Q]

/-- Game capital at the next opening is the initial balance plus the
all-true profit on the orders so far. -/
theorem capital_history (b : ℚ) (f : Rule) (P : Market ℕ ℚ) (n : ℕ) :
    capital b f (history P n) = b + mark (discount P) (quantity f P) n := by
  induction n with
  | zero => simp [history, capital, mark]
  | succ n ih =>
    rw [history, capital, ih, mark, mark, Finset.sum_range_succ, ← add_assoc]
    rfl

/-- The unresolved bit alone chooses between the game settlements. -/
theorem wealth (b : ℚ) (f : Rule) (P : Market ℕ ℚ) (n : ℕ) {w : ℕ → Bool}
    (hw : w ∈ bits.atDay n) :
    b + worldProfit P bitPayoff (trade f P) w n =
      if w n then capital b f (history P (n + 1)) else
        branch b f (history P n) (discount P n) := by
  rw [trade, profit P _ _ hw, branch, ← history, capital_history]
  split
  · rfl
  exact (add_sub_assoc _ _ _).symm

/-- Both possible settlements occur in plausible worlds on the given day. -/
theorem marks_at (b : ℚ) (f : Rule) (P : Market ℕ ℚ) (n : ℕ) (r : ℚ → Prop) :
    (∀ w ∈ bits.atDay n, r (b + worldProfit P bitPayoff (trade f P) w n)) ↔
      r (capital b f (history P (n + 1))) ∧ r (branch b f (history P n) (discount P n)) := by
  constructor
  · intro all
    have first : (fun _ => true) ∈ bits.atDay n := fun _ _ => rfl
    have last : (fun i => decide (i < n)) ∈ bits.atDay n := fun i hi => by simp [hi]
    exact ⟨by simpa [wealth b f P n first] using all _ first,
      by simpa [wealth b f P n last] using all _ last⟩
  intro both w hw
  rw [wealth _ _ _ _ hw]
  split
  · exact both.1
  exact both.2

/-- Solvency is exactly a common loss bound over all unit-diagonal markets.
A zero discount in the first round also tests the opening balance. -/
theorem solvent_iff :
    Solvent b f ↔ ∀ P : Market ℕ ℚ, (∀ n, 0 ≤ P n n ∧ P n n ≤ 1) →
      ∀ n, ∀ w ∈ bits.atDay n, -b ≤ worldProfit P bitPayoff (trade f P) w n := by
  simp only [neg_le_iff_add_nonneg']
  constructor
  · intro safe P unit n
    apply (marks_at b f P n (0 ≤ ·)).mpr
    rw [history]
    exact safe.2 _ (history_valid unit n) _ (sub_nonneg.mpr (unit n).2)
      (sub_le_self _ (unit n).1)
  intro all
  have test (s : List ℚ) (ok : Valid s) (d : ℚ) (lo : 0 ≤ d) (hi : d ≤ 1) :
      0 ≤ capital b f (d :: s) ∧ 0 ≤ branch b f s d := by
    have valid : Valid (d :: s) := by simpa [Valid] using And.intro (And.intro lo hi) ok
    obtain ⟨P, unit, eq⟩ := history_realized valid
    rw [List.length_cons, history] at eq
    obtain ⟨today, past⟩ := List.cons.inj eq
    have both := (marks_at b f P s.length (0 ≤ ·)).mp (all P unit _)
    rwa [history, today, past] at both
  refine ⟨?_, test⟩
  simpa [capital] using (test [] (by simp [Valid]) 0 le_rfl zero_le_one).1

/-- The strict game bound checks the opening balance and precisely the
plausible-world marks before day `N`. -/
theorem below_history_iff (b : ℚ) (f : Rule) (H : ℚ) (P : Market ℕ ℚ) (N : ℕ) :
    Below b f H (history P N) ↔ b < H ∧
      ∀ n < N, ∀ w ∈ bits.atDay n, b + worldProfit P bitPayoff (trade f P) w n < H := by
  induction N with
  | zero => simp [history, Below]
  | succ n ih =>
    rw [history, Below, ← history, ih, ← marks_at b f P n (· < H)]
    constructor
    · rintro ⟨⟨start, past⟩, today⟩
      refine ⟨start, fun i hi => ?_⟩
      rcases (Nat.le_of_lt_succ hi).lt_or_eq with h | rfl
      · exact past i h
      exact today
    · rintro ⟨start, all⟩
      exact ⟨⟨start, fun i hi => all i (by omega)⟩, all n (by omega)⟩

/-- A deadline is met exactly when the opening balance already suffices
or every market has a plausible-world witness before day `N`. -/
theorem forces_iff_or :
    Forces b f H N ↔ H ≤ b ∨
      ∀ P : Market ℕ ℚ, (∀ n, 0 ≤ P n n ∧ P n n ≤ 1) →
        ∃ n < N, ∃ w ∈ bits.atDay n, H ≤ b + worldProfit P bitPayoff (trade f P) w n := by
  constructor
  · intro hit
    by_cases high : H ≤ b
    · exact Or.inl high
    right
    intro P unit
    by_contra! low
    exact hit _ (history_valid unit N) (history_length P N)
      ((below_history_iff b f H P N).mpr ⟨lt_of_not_ge high, low⟩)
  intro win s valid len low
  obtain ⟨P, unit, h⟩ := history_realized valid
  rw [len] at h
  rw [← h, below_history_iff] at low
  obtain ⟨n, hn, w, hw, big⟩ := win.resolve_left low.1.not_ge P unit
  exact (low.2 n hn w hw).not_ge big

theorem forces_iff (start : b < H) :
    Forces b f H N ↔ ∀ P : Market ℕ ℚ, (∀ n, 0 ≤ P n n ∧ P n n ≤ 1) →
      ∃ n < N, ∃ w ∈ bits.atDay n, H ≤ b + worldProfit P bitPayoff (trade f P) w n := by
  rw [forces_iff_or, or_iff_right start.not_ge]

theorem Forces.witness (hit : Forces b f H N) (start : b < H)
    (unit : ∀ n, 0 ≤ P n n ∧ P n n ≤ 1) :
    ∃ n < N, ∃ w ∈ bits.atDay n, H ≤ b + worldProfit P bitPayoff (trade f P) w n :=
  (forces_iff start).mp hit P unit

/-- A single solvent rule with deadlines for all targets exploits every
unit-diagonal market. Witnesses may use different days and worlds. -/
theorem exploits (safe : Solvent b f) (grow : ∀ H : ℚ, ∃ N, Forces b f H N)
    {P : Market ℕ ℚ} (unit : ∀ n, 0 ≤ P n n ∧ P n n ≤ 1) :
    ExploitsStream bits bitPayoff P (trade f P) := by
  refine ⟨⟨b, solvent_iff.mp safe P unit⟩, fun M => ?_⟩
  obtain ⟨N, hit⟩ := grow (b + max 0 M + 1)
  obtain ⟨n, _, w, hw, big⟩ := hit.witness (by linarith [le_max_left (0 : ℚ) M]) unit
  exact ⟨n, w, hw, by linarith [le_max_right (0 : ℚ) M]⟩

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
