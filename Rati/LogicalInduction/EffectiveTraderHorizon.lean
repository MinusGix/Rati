/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderGame

/-!
# Sharp finite-horizon wealth on the bit frontier

Count one unit of weight for each future false mark and one for final
capital. With `r` rounds left, today's false branch has weight one and
the continuation has weight `r`. At discount `1 / (r + 1)` the weighted
sum of today's two settlements is independent of the order.

The rule attaining the bound stops at its first hit. It is executable
over rational discounts and remains solvent on histories of any length.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

namespace Horizon

variable {b H K d : ℚ} {f : Rule} {s : List ℚ} {T : ℕ}

/-- With `r` rounds left, use the discount `1 / (r + 1)`. This continuation
depends only on the horizon and the given history. -/
def fair : ℕ → List ℚ → List ℚ
  | 0, s => s
  | n + 1, s => fair n ((1 / (((n : ℚ) + 1) + 1)) :: s)

/-- The next order cancels out of this weighted sum of settlements. -/
theorem fair_step (b : ℚ) (f : Rule) (s : List ℚ) {r : ℚ} (hr : 1 ≤ r) :
    r * capital b f (1 / (r + 1) :: s) + branch b f s (1 / (r + 1)) =
      (r + 1) * capital b f s := by
  have pos : 0 < r + 1 := by linarith
  rw [branch, capital]
  field_simp
  ring

/-- The fair continuation keeps both marks strictly below any target
above the remaining budget, for every solvent rule. -/
theorem fair_below (solv : Solvent b f) (n : ℕ) (ok : Valid s) (low : Below b f H s)
    (budget : ((n : ℚ) + 1) * capital b f s < H) :
    Valid (fair n s) ∧ (fair n s).length = s.length + n ∧ Below b f H (fair n s) := by
  induction n generalizing s with
  | zero => exact ⟨ok, rfl, low⟩
  | succ n ih =>
    let r : ℚ := n + 1
    let d := 1 / (r + 1)
    have hr : 1 ≤ r := by simp [r]
    have pos : 0 < r + 1 := by linarith
    have nd : 0 ≤ d := div_nonneg zero_le_one pos.le
    have ud : d ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
    have valid : Valid (d :: s) := by simpa [Valid] using And.intro (And.intro nd ud) ok
    obtain ⟨nc, nf⟩ := solv.2 s ok d nd ud
    have eq : r * capital b f (d :: s) + branch b f s d =
        (r + 1) * capital b f s := fair_step b f s hr
    rw [Nat.cast_succ] at budget
    change (r + 1) * capital b f s < H at budget
    have next : r * capital b f (d :: s) < H := by linarith
    have below : Below b f H (d :: s) := by
      rw [Below]
      have rel := mul_le_mul_of_nonneg_right hr nc
      exact ⟨low, by linarith, by linarith⟩
    obtain ⟨v, len, h⟩ := ih valid below next
    exact ⟨v, len.trans (by rw [List.length_cons]; omega), h⟩

theorem forced_le (solv : Solvent b f) (hit : Forces b f H T) : H ≤ ((T : ℚ) + 1) * b := by
  by_contra! gt
  have start : Below b f H [] := by
    rw [Below]
    have nn := mul_nonneg (Nat.cast_nonneg (α := ℚ) T) solv.1
    linarith
  obtain ⟨v, len, h⟩ := fair_below solv T (s := []) (by simp [Valid]) start
    (by simpa [capital] using gt)
  exact hit _ v (by simpa using len) h

/-- Executable test for having stayed strictly below the target. -/
def unfinished (b H : ℚ) (f : Rule) : List ℚ → Bool
  | [] => decide (b < H)
  | d :: s => unfinished b H f s && decide (capital b f (d :: s) < H) &&
      decide (branch b f s d < H)

theorem unfinished_iff : unfinished b H f s = true ↔ Below b f H s := by
  induction s <;> simp [unfinished, Below, *, and_assoc]

/-- Stop as soon as either settlement has reached the target. -/
def stop (b H : ℚ) (f : Rule) : Rule :=
  fun s d => if unfinished b H f s then f s d else 0

theorem before (h : Below b f H s) (d : ℚ) : stop b H f s d = f s d :=
  ite_eq_left (unfinished_iff.mpr h)

theorem capital_before (h : Below b f H s) : capital b (stop b H f) s = capital b f s := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    rw [Below] at h
    rw [capital, capital, ih h.1, before h.1]

theorem marks_before (h : Below b f H s) (d : ℚ) :
    capital b (stop b H f) (d :: s) = capital b f (d :: s) ∧
      branch b (stop b H f) s d = branch b f s d := by
  simp only [branch, capital, capital_before h, before h, and_self]

theorem below_stop : Below b (stop b H f) H s ↔ Below b f H s := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    rw [Below, Below, ih]
    by_cases h : Below b f H s
    · obtain ⟨hc, hf⟩ := marks_before h d
      rw [hc, hf]
    · simp [h]

theorem after_hit (hit : ¬ Below b (stop b H f) H s) (d : ℚ) : stop b H f s d = 0 :=
  ite_eq_right fun unfinished => hit (below_stop.mpr (unfinished_iff.mp unfinished))

/-- Solvency of a stopped rule only requires checking its orders before a hit. -/
theorem stop_solvent (nn : 0 ≤ b)
    (step : ∀ s, Valid s → Below b f H s → ∀ d, 0 ≤ d → d ≤ 1 →
      0 ≤ capital b f (d :: s) ∧ 0 ≤ branch b f s d) :
    Solvent b (stop b H f) := by
  have safe (s : List ℚ) (ok : Valid s) (cash : 0 ≤ capital b (stop b H f) s)
      (d : ℚ) (nd : 0 ≤ d) (ud : d ≤ 1) :
      0 ≤ capital b (stop b H f) (d :: s) ∧ 0 ≤ branch b (stop b H f) s d := by
    by_cases h : Below b f H s
    · obtain ⟨hc, hf⟩ := marks_before h d
      rw [hc, hf]
      exact step s ok h d nd ud
    · simp [branch, capital, after_hit (mt below_stop.mp h) d, cash]
  have cash (s : List ℚ) (ok : Valid s) : 0 ≤ capital b (stop b H f) s := by
    induction s with
    | nil => exact nn
    | cons d s ih =>
      have tail : Valid s := fun x hx => ok x (List.mem_cons_of_mem _ hx)
      obtain ⟨nd, ud⟩ := ok d List.mem_cons_self
      exact (safe s tail (ih tail) d nd ud).1
  exact ⟨nn, fun s hs => safe s hs (cash s hs)⟩

/-- With target `K` and `r` rounds left, a small discount lets the rule
sell `K` shares. Otherwise it buys `K / r` shares. -/
def stake (K r d : ℚ) : ℚ := if d ≤ 1 / (r + 1) then -K else K / r

/-- The available capital covers both settlements. Unless the false mark
hits the target, the new capital funds the remaining rounds. -/
theorem stake_step {C r : ℚ} (d : ℚ) (nn : 0 ≤ K) (hr : 1 ≤ r)
    (money : K ≤ (r + 1) * C) :
    let q := stake K r d
    let c := C + q * d
    0 ≤ c ∧ 0 ≤ c - q ∧ (c - q < K → K ≤ r * c) := by
  have pos : 0 < r := by linarith
  have pos' : 0 < r + 1 := by linarith
  have init : K / (r + 1) ≤ C := (div_le_iff₀ pos').mpr (by linarith)
  dsimp only [stake]
  split
  · next small =>
      have charge : K * d ≤ C := calc
        _ ≤ K * (1 / (r + 1)) := mul_le_mul_of_nonneg_left small nn
        _ = K / (r + 1) := by ring
        _ ≤ C := init
      refine ⟨by linarith, by linarith, fun _ => ?_⟩
      linarith
  · next large =>
      have buy := div_nonneg nn pos.le
      have cash : K / r ≤ C + K / r * d := calc
        K / r = K / (r + 1) + K / r * (1 / (r + 1)) := by field_simp
        _ ≤ C + K / r * d := add_le_add init (mul_le_mul_of_nonneg_left (le_of_not_ge large) buy)
      exact ⟨buy.trans cash, sub_nonneg.mpr cash, fun _ =>
        by rw [mul_comm r]; exact (div_le_iff₀ pos).mp cash⟩

/-- The unstopped strategy trades for `T` rounds. -/
def plan (T : ℕ) (K : ℚ) : Rule :=
  fun s d => if s.length < T then stake K (T - s.length : ℕ) d else 0

/-- Update the budget when the length of the history increases by one. -/
theorem plan_step (d : ℚ) (nn : 0 ≤ K) (room : s.length < T)
    (money : K ≤ (↑(T - s.length) + 1 : ℚ) * capital b (plan T K) s) :
    0 ≤ capital b (plan T K) (d :: s) ∧ 0 ≤ branch b (plan T K) s d ∧
      (branch b (plan T K) s d < K →
        K ≤ (↑(T - (d :: s).length) + 1 : ℚ) * capital b (plan T K) (d :: s)) := by
  have hr : (1 : ℚ) ≤ ↑(T - s.length) := by exact_mod_cast (by omega : 1 ≤ T - s.length)
  have left : T - s.length = (T - (d :: s).length).succ := by rw [List.length_cons]; omega
  have choice : plan T K s d = stake K (T - s.length : ℕ) d := ite_eq_left room
  rw [← Nat.cast_succ, ← left, branch, capital, choice]
  exact stake_step d nn hr money

/-- If the target has not yet been reached, some trading time remains and
the remaining budget still covers the target. -/
theorem plan_budget (nn : 0 ≤ K) (start : K = ((T : ℚ) + 1) * b)
    (low : Below b (plan T K) K s) :
    s.length < T ∧ K ≤ (↑(T - s.length) + 1 : ℚ) * capital b (plan T K) s := by
  induction s with
  | nil =>
    rw [Below] at low
    refine ⟨?_, by simpa [capital] using start.le⟩
    by_contra! h
    have z : T = 0 := by simpa using h
    simp [z] at start
    exact low.ne start.symm
  | cons d s ih =>
    rw [Below] at low
    obtain ⟨room, money⟩ := ih low.1
    have step := (plan_step d nn room money).2.2 low.2.2
    refine ⟨?_, step⟩
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, one_mul] at step
    exact (not_le.mpr low.2.1) step

/-- Play for the maximal target and stop after the first hit. -/
def rule (b : ℚ) (T : ℕ) : Rule :=
  let K := ((T : ℚ) + 1) * b
  stop b K (plan T K)

theorem after_horizon (b : ℚ) (done : T ≤ s.length) (d : ℚ) : rule b T s d = 0 := by
  simp [rule, stop, plan, not_lt.mpr done]

theorem below_mono (le : H ≤ K) (low : Below b f H s) : Below b f K s := by
  induction s with
  | nil => exact lt_of_lt_of_le (show b < H from low) le
  | cons d s ih =>
    rw [Below] at low ⊢
    exact ⟨ih low.1, low.2.1.trans_le le, low.2.2.trans_le le⟩

/-- One explicit rule attains every target up to the sharp bound. -/
theorem optimal (nn : 0 ≤ b) (le : H ≤ ((T : ℚ) + 1) * b) :
    Solvent b (rule b T) ∧ Forces b (rule b T) H T := by
  let K := ((T : ℚ) + 1) * b
  have nk : 0 ≤ K := mul_nonneg (by positivity) nn
  constructor
  · apply stop_solvent nn
    intro s _ low d _ _
    obtain ⟨room, money⟩ := plan_budget nk rfl low
    obtain ⟨nc, nf, _⟩ := plan_step d nk room money
    exact ⟨nc, nf⟩
  · intro s _ len low
    have below : Below b (plan T K) K s := below_stop.mp (below_mono le low)
    exact (plan_budget nk rfl below).1.ne len

/-- For arbitrary nonnegative initial wealth the value scales linearly. -/
theorem scaled_iff (nn : 0 ≤ b) :
    (∃ f, Solvent b f ∧ Forces b f H T) ↔ H ≤ ((T : ℚ) + 1) * b :=
  ⟨fun ⟨_, solv, hit⟩ => forced_le solv hit, fun h => ⟨_, optimal nn h⟩⟩

end Horizon

/-- The sharp worst-case target from one unit over `T` rounds is `T + 1`. -/
theorem horizon_iff {H : ℚ} {T : ℕ} :
    (∃ f, Solvent 1 f ∧ Forces 1 f H T) ↔ H ≤ (T : ℚ) + 1 := by
  simpa using (Horizon.scaled_iff (H := H) (T := T) (b := 1) zero_le_one)

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
