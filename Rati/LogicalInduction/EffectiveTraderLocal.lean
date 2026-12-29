/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderRounding
import Rati.LogicalInduction.EffectiveTraderReserve

/-!
# Simulating arbitrary strategies by locally constant ones

The trader keeps a second history of rational discounts. On seeing
today's discount it rounds so as to change the proceeds of the order
on that second history by at most half the remaining tolerance. Both
settlements change by the same amount. Investing the tolerance up front
preserves every target and every deadline, simultaneously.

Local constancy holds in the entire finite tape, including today's
quote. The radius is allowed to depend on the tape.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program

variable {f : Rule} {s t : List ℚ} {q b w H d : ℚ} {N : ℕ}

/-- Every valid tape has a positive tolerance under which all prices,
including the current quote, may vary without changing the order. -/
def LocallyConstant (f : Rule) : Prop :=
  ∀ s, Valid s → ∀ d, 0 ≤ d → d ≤ 1 → ∃ δ : ℚ, 0 < δ ∧
    ∀ t, Valid t → List.Forall₂ (fun x y => |x-y| ≤ δ) t s →
      ∀ x, 0 ≤ x → x ≤ 1 → |x-d| ≤ δ → f t x = f s d

namespace Simulation

def step (f : Rule) (d : ℚ) (v : ℚ × List ℚ) : ℚ × List ℚ :=
  (v.1 / 2, round f (v.1 / 2) v.2 d :: v.2)

def state (f : Rule) (q : ℚ) (s : List ℚ) : ℚ × List ℚ :=
  s.foldr (step f) (q, [])

def read (f : Rule) (q : ℚ) (s : List ℚ) (d : ℚ) : ℚ :=
  round f ((state f q s).1 / 2) (state f q s).2 d

theorem state_cons (f : Rule) (q d : ℚ) (s : List ℚ) : state f q (d :: s) =
    ((state f q s).1 / 2, read f q s d :: (state f q s).2) := rfl

theorem remaining (f : Rule) (pos : 0 < q) (s : List ℚ) : 0 < (state f q s).1 := by
  induction s with
  | nil => exact pos
  | cons d s ih => exact half_pos ih

theorem correct (f : Rule) (pos : 0 < q) (valid : Valid s) :
    Valid (state f q s).2 ∧ (state f q s).2.length = s.length := by
  induction s with
  | nil => exact ⟨valid, rfl⟩
  | cons d s ih =>
    obtain ⟨ok, len⟩ := ih (valid_tail valid)
    have unit := valid d List.mem_cons_self
    obtain ⟨lo, hi, _⟩ :=
      round_spec f (state f q s).2 (half_pos (remaining f pos s)) unit.1 unit.2
    rw [state_cons]
    exact ⟨valid_cons ok lo hi, congrArg Nat.succ len⟩

private theorem stable (f : Rule) (pos : 0 < q) (valid : Valid s) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ t, Valid t → List.Forall₂ (fun x y => |x-y| ≤ δ) t s →
      state f q t = state f q s := by
  induction s with
  | nil =>
    refine ⟨1, zero_lt_one, fun t _ near => ?_⟩
    cases near
    rfl
  | cons d s ih =>
    obtain ⟨r, rp, keep⟩ := ih (valid_tail valid)
    have unit := valid d List.mem_cons_self
    obtain ⟨p, pp, same⟩ :=
      round_local f (state f q s).2 (half_pos (remaining f pos s)) unit.1 unit.2
    refine ⟨min r p, lt_min rp pp, fun t ok near => ?_⟩
    obtain ⟨x, t, dx, close, rfl⟩ := List.forall₂_cons_right_iff.mp near
    have eq := keep t (valid_tail ok) (close.imp fun _ _ h => h.trans (min_le_left r p))
    have fine := ok x List.mem_cons_self
    rw [state_cons, state_cons, read, read, eq, same x fine.1 fine.2 (dx.trans (min_le_right r p))]

end Simulation

open Simulation

/-- Use fraction `w` of the simulated order, with a total allowance `w*q`
for the discrepancy in settlement proceeds. -/
def imitate (f : Rule) (q w : ℚ) : Rule := fun s d =>
  w * f (state f q s).2 (read f q s d)

theorem imitate_local (f : Rule) (pos : 0 < q) (w : ℚ) : LocallyConstant (imitate f q w) := by
  intro s valid d lo hi
  obtain ⟨r, rp, keep⟩ := Simulation.stable f pos valid
  obtain ⟨p, pp, same⟩ :=
    round_local f (state f q s).2 (half_pos (remaining f pos s)) lo hi
  refine ⟨min r p, lt_min rp pp, fun t ok close x xl xh dx => ?_⟩
  have eq := keep t ok (close.imp fun _ _ h => h.trans (min_le_left r p))
  unfold imitate Simulation.read
  rw [eq, same x xl xh (dx.trans (min_le_right r p))]

theorem imitate_capital (f : Rule) (b : ℚ) (pos : 0 < q) (nn : 0 ≤ w) (valid : Valid s) :
    w * (capital b f (state f q s).2 + (state f q s).1) ≤
      capital (w * (b + q)) (imitate f q w) s := by
  induction s with
  | nil => exact le_rfl
  | cons d s ih =>
    have unit := valid d List.mem_cons_self
    have close : |f (state f q s).2 (read f q s d) * (d - read f q s d)| ≤
        (state f q s).1 / 2 :=
      (round_spec f _ (half_pos (remaining f pos s)) unit.1 unit.2).2.2
    have paid := mul_le_mul_of_nonneg_left (abs_le.mp close).1 nn
    simp only [state_cons, capital, imitate]
    linarith only [ih (valid_tail valid), paid]

theorem imitate_bounds (f : Rule) (b : ℚ) (pos : 0 < q) (nn : 0 ≤ w) (valid : Valid s)
    (lo : 0 ≤ d) (hi : d ≤ 1) :
    w * capital b f (read f q s d :: (state f q s).2) ≤
      capital (w * (b + q)) (imitate f q w) (d :: s) ∧
    w * branch b f (state f q s).2 (read f q s d) ≤
      branch (w * (b + q)) (imitate f q w) s d := by
  have cap := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (remaining f pos (d :: s)).le) nn).trans
      (imitate_capital f b pos nn (valid_cons valid lo hi))
  refine ⟨cap, ?_⟩
  rw [branch, branch, imitate, mul_sub]
  exact sub_le_sub cap le_rfl

theorem Solvent.simulate (safe : Solvent b f) (pos : 0 < q) (nn : 0 ≤ w) :
    Solvent (w * (b + q)) (imitate f q w) := by
  refine ⟨mul_nonneg nn (add_nonneg safe.1 pos.le), fun s valid d lo hi => ?_⟩
  have unit := round_spec f (state f q s).2 (half_pos (remaining f pos s)) lo hi
  have localSafe := safe.2 _ (correct f pos valid).1 _ unit.1 unit.2.1
  obtain ⟨cap, pay⟩ := imitate_bounds f b pos nn valid lo hi
  exact ⟨(mul_nonneg nn localSafe.1).trans cap, (mul_nonneg nn localSafe.2).trans pay⟩

theorem Below.simulate (pos : 0 < q) (scale : 0 < w) (valid : Valid s)
    (low : Below (w * (b + q)) (imitate f q w) (w * H) s) :
    Below b f H (state f q s).2 := by
  induction s with
  | nil =>
    rw [Below] at low
    exact lt_trans (lt_add_of_pos_right b pos) (lt_of_mul_lt_mul_left low scale.le)
  | cons d s ih =>
    have unit := valid d List.mem_cons_self
    obtain ⟨cap, pay⟩ := imitate_bounds f b pos scale.le (valid_tail valid) unit.1 unit.2
    rw [Below] at low
    rw [state_cons]
    exact ⟨ih (valid_tail valid) low.1,
      lt_of_mul_lt_mul_left (cap.trans_lt low.2.1) scale.le,
      lt_of_mul_lt_mul_left (pay.trans_lt low.2.2) scale.le⟩

/-- The same simulation preserves all deadlines at once. At unit scale
it uses only `q` additional capital. -/
theorem Forces.simulate (hit : Forces b f H N) (pos : 0 < q) (scale : 0 < w) :
    Forces (w * (b + q)) (imitate f q w) (w * H) N := by
  intro s valid length low
  obtain ⟨ok, eq⟩ := correct f pos valid
  exact hit _ ok (eq.trans length) (low.simulate pos scale valid)

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
