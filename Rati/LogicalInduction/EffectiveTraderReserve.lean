/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderGame

/-!
# The cost of preserving future trading opportunities

A trader may use the very same capital to meet successive targets.
Nevertheless each short deadline forces a reserve on the surviving
branch. To lower bound this reserve, offer a small positive discount
which prevents a jump past the next target even if the trader uses
all the available cash. The proof works over rational histories and
allows the rule to be arbitrarily discontinuous.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

variable {f : Rule} {s : List ℚ} {H L x ε b : ℚ} {N : ℕ}

theorem valid_cons {d : ℚ} (hs : Valid s) (lo : 0 ≤ d) (hi : d ≤ 1) : Valid (d :: s) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact ⟨lo, hi⟩
  exact hs q h

theorem valid_tail {d : ℚ} (h : Valid (d :: s)) : Valid s :=
  fun q hq => h q (List.mem_cons_of_mem d hq)

theorem Below.mono (h : Below b f H s) (le : H ≤ L) : Below b f L s := by
  induction s with
  | nil => exact lt_of_lt_of_le (show b < H from h) le
  | cons d s ih =>
    rw [Below] at *
    exact ⟨ih h.1, h.2.1.trans_le le, h.2.2.trans_le le⟩

theorem Forces.short (hit : Forces b f H N) (valid : Valid s) (low : Below b f H s) :
    s.length < N := by
  induction s with
  | nil => exact Nat.pos_of_ne_zero fun eq => hit [] valid eq.symm low
  | cons d s ih =>
    have earlier := ih (valid_tail valid) (by rw [Below] at low; exact low.1)
    have ne : (d :: s).length ≠ N := fun eq => hit (d :: s) valid eq low
    simp only [List.length_cons] at *
    omega

theorem Forces.relax {M : ℕ} (hit : Forces b f H N) (le : L ≤ H) (later : N ≤ M) :
    Forces b f L M :=
  fun _ valid eq low => (hit.short valid (low.mono le)).not_ge (later.trans eq.ge)

/-- The all-true continuation must still hold this much cash whenever
the highest settlement so far is strictly below `H`. -/
def Reserve (f : Rule) (H L : ℚ) : Prop :=
  ∀ s, Valid s → Below 1 f H s → L ≤ capital 1 f s

theorem Reserve.mono (h : Reserve f H L) (le : x ≤ H) : Reserve f x L :=
  fun _ valid low => h _ valid (low.mono le)

theorem Solvent.zero_reserve (safe : Solvent 1 f) (H : ℚ) : Reserve f H 0 := by
  rintro (_ | ⟨d, s⟩) valid _
  · exact safe.1
  have unit := valid d List.mem_cons_self
  exact (safe.2 _ (valid_tail valid) d unit.1 unit.2).1

theorem balance (b : ℚ) (f : Rule) (s : List ℚ) (d : ℚ) :
    (1 - d) * capital b f (d :: s) + d * branch b f s d = capital b f s := by
  rw [branch, capital]
  ring

private theorem offer (safe : Solvent 1 f) (large : 2 ≤ H) (small : L ≤ 1)
    (eps : 0 < ε) (future : Reserve f (H / ε) L)
    (valid : Valid s) (low : Below 1 f H s) (short : capital 1 f s < L + x)
    (min : ε ≤ x) (max : x * (1 + 4 / H) ≤ 1) :
    ∃ d, Valid (d :: s) ∧ Below 1 f H (d :: s) ∧
      capital 1 f (d :: s) < L + x * (1 + 4 / H) := by
  have pos : 0 < H := by linarith
  have xp := eps.trans_le min
  let d := 2 * x / H
  let y := x * (1 + 4 / H)
  have eq : y = x + 2 * d := by
    dsimp [y, d]
    ring
  have dp : 0 < d := by unfold d; positivity
  have dx : d ≤ x := (div_le_iff₀ pos).mpr (by nlinarith)
  have dx' : d * H = 2 * x := div_mul_cancel₀ _ pos.ne'
  have xy : x ≤ y := by linarith
  have xm := xy.trans max
  have unit := dx.trans xm
  have good := valid_cons valid dp.le unit
  have nn := safe.2 s valid d dp.le unit
  have bal := balance 1 f s d
  have rise : capital 1 f (d :: s) < L + y := by
    by_contra! no
    have cap : L + x ≤ (1 - d) * (L + y) := by
      have two : L + y ≤ 2 := add_le_add small max |>.trans (by norm_num)
      linarith only [eq, mul_le_mul_of_nonneg_left two dp.le]
    linarith only [short, bal, cap, mul_nonneg dp.le nn.2,
      mul_le_mul_of_nonneg_left no (sub_nonneg.mpr unit)]
  have hold : capital 1 f (d :: s) < H :=
    rise.trans_le ((add_le_add small max).trans (by linarith))
  have wider : H ≤ H / ε := (le_div_iff₀ eps).mpr
    (mul_le_of_le_one_right pos.le (min.trans xm))
  have cap : branch 1 f s d < H / ε := by
    apply lt_of_mul_lt_mul_left _ dp.le
    have two : 2 ≤ d * (H / ε) := by
      rw [← mul_div_assoc, dx', le_div_iff₀ eps]
      linarith
    linarith only [two, bal, short, small, xm, mul_nonneg (sub_nonneg.mpr unit) nn.1]
  have keep := future _ good (by rw [Below]; exact ⟨low.mono wider, hold.trans_le wider, cap⟩)
  have deny : branch 1 f s d < H := by
    apply lt_of_mul_lt_mul_left _ dp.le
    linarith only [bal, short, dx, dx', mul_le_of_le_one_right dp.le small,
      mul_le_mul_of_nonneg_left keep (sub_nonneg.mpr unit)]
  exact ⟨d, good, by rw [Below]; exact ⟨low, hold, deny⟩, rise⟩

/-- The reserve increases by `ε` if the next target is at least `H / ε`
and the current target `H` has to be hit in the first `N` trades. -/
theorem Reserve.step (safe : Solvent 1 f) (large : 2 ≤ H) (small : L ≤ 1)
    (eps : 0 < ε) (future : Reserve f (H / ε) L) (hit : Forces 1 f H N)
    (room : ε * (1 + 4 / H) ^ N ≤ 1) : Reserve f H (L + ε) := by
  have one : 1 ≤ 1 + 4 / H := by
    have pos : 0 < H := by linarith
    exact le_add_of_nonneg_right (by positivity)
  have aux (m : ℕ) (s : List ℚ) (x : ℚ) (valid : Valid s)
      (low : Below 1 f H s) (time : N ≤ s.length + m) (min : ε ≤ x)
      (cap : x * (1 + 4 / H) ^ m ≤ 1) : L + x ≤ capital 1 f s := by
    induction m generalizing s x with
    | zero =>
      exact ((hit.short valid low).not_ge (by simpa using time)).elim
    | succ m ih =>
      by_contra! short
      have max : x * (1 + 4 / H) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_self_pow₀ one (Nat.succ_ne_zero m))
          (eps.le.trans min)).trans cap
      obtain ⟨d, ok, below, next⟩ := offer safe large small eps future valid low short min max
      apply next.not_ge (ih (d :: s) _ ok below (by simp; omega)
        (min.trans (le_mul_of_one_le_right (eps.le.trans min) one)) ?_)
      rwa [mul_assoc, ← pow_succ']
  exact fun s valid low => aux N s ε valid low (Nat.le_add_left _ _) le_rfl room

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
