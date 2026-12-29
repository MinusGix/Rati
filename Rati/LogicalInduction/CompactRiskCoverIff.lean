/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskCover
import Rati.LogicalInduction.CompactRiskPoolPositions

/-!
# From covers to cheap positions

Each payment for a dated mixture bounds the loss of the whole
position evaluated against that mixture. Each purchase can be
charged to a payment no later than its trading date. Thus a common
fee budget bounds every finite position starting on the covered
tail, even with infinitely many claims available on a single date.
-/

namespace Rati.LogicalInduction.Compact.Risk

open Finset Universal Universal.Effective
open Load (Mixture Schedule)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x : ℕ × Φ → ℚ} {a : ℕ → ℚ}
  {m N : ℕ} {c B : ℚ}

theorem Feasible.mixture (ok : Feasible W eval S x) (z : Mixture W) :
    ∑ i ∈ S, x i * z.sum i.1 (fun w => 1 - eval w i.2) ≤ z.total := by
  calc
    _ = ∑ j, z.weight * ∑ i ∈ S, x i * loss eval (z.rows j).1 (z.rows j).2 i := by
      simp_rw [Covering.sum_eq, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ _j : Fin z.size, z.weight :=
      sum_le_sum fun j _ => mul_le_of_le_one_right z.nn (ok.2 _ _ (z.live j))
    _ = z.total := by simp [Mixture.total]

/-- Each cell uses a mixture already paid for. Summing over all
purchases and then over payments counts each purchased mixture once. -/
theorem Feasible.schedule (h : Cube W eval) (ok : Feasible W eval S x) (z : Schedule W)
    (early : ∀ i ∈ S, i.1 < N) :
    ∑ i ∈ S, x i * (z.book i.1).sum i.1 (fun w => 1 - eval w i.2) ≤
      ∑ n ∈ range N, z.fee n := by
  let fresh (n : ℕ) := if (z.book n).total ≤ z.fee n then z.book n else Mixture.empty W
  have paid (n) : (fresh n).total ≤ z.fee n := by
    unfold fresh
    split
    · assumption
    simpa [Mixture.empty, Mixture.total] using z.budget.1 n
  have found (n) : ∃ j ≤ n, fresh j = z.book n := by
    induction n with
    | zero => exact ⟨0, le_rfl, ite_eq_left z.first⟩
    | succ n ih =>
      rcases z.step n with old | new
      · obtain ⟨j, le, eq⟩ := ih
        exact ⟨j, Nat.le_succ_of_le le, eq.trans old.symm⟩
      exact ⟨n + 1, le_rfl, ite_eq_left new⟩
  calc
    _ ≤ ∑ i ∈ S, ∑ n ∈ range N,
        x i * (fresh n).sum i.1 (fun w => 1 - eval w i.2) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨n, le, eq⟩ := found i.1
      rw [← eq]
      exact single_le_sum (fun t _ => mul_nonneg (ok.1 _ hi) ((fresh t).nonneg fun w live =>
        sub_nonneg.mpr (h.unit w (W.anti (Nat.zero_le _) live) i.2).2))
        (mem_range.mpr (le.trans_lt (early i hi)))
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun n _ => (ok.mixture (fresh n)).trans (paid n)

/-- A common fee budget `B` implies a packing bound `B / 2` starting
on the very same tail. Earlier dates may have unbounded demand. -/
theorem Covered.cap (h : Cube W eval) (cover : Covered W eval D c m a)
    (budget : ∀ n, ∑ i ∈ range n, a i ≤ B) : Cap W eval D c m (B / 2) := by
  rintro S x d ⟨ok, eligible⟩
  obtain ⟨z, fees, _, fit⟩ := cover S
  have le (i) (hi : i ∈ S) :
      d i ≤ (z.book i.1).sum i.1 (fun w => 1 - eval w i.2) / 2 := by
    obtain ⟨late, active, r, _, lower, upper, miss⟩ := eligible i hi
    by_contra! small
    obtain ⟨p, hp, lo, top⟩ := fit i hi late active _ _ small lower upper
    exact top.not_ge (miss p hp lo)
  let N := S.sup Prod.fst + 1
  have early (i) (hi : i ∈ S) : i.1 < N := Nat.lt_succ_of_le (le_sup hi)
  calc
    _ ≤ ∑ i ∈ S, x i * ((z.book i.1).sum i.1 (fun w => 1 - eval w i.2) / 2) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le i hi) (ok.1 i hi)
    _ ≤ B / 2 := by
      simp_rw [← mul_div_assoc, ← sum_div]
      exact div_le_div_of_nonneg_right ((ok.schedule h z early).trans
        ((sum_le_sum fun i _ => fees i).trans (budget N))) zero_le_two

/-- Uniform decay on each claim suffices for the fixed-width packing criterion.
Both sides allow discarding an initial segment of trading dates. -/
theorem tails_iff_cap (fade : Fades W eval) :
    (∀ ε : ℚ, 0 < ε → ∃ n, Cap W eval D c n ε) ↔ ∃ m B, Cap W eval D c m B := by
  constructor
  · intro small
    obtain ⟨m, cap⟩ := small 1 zero_lt_one
    exact ⟨m, 1, cap⟩
  rintro ⟨m, B, cap⟩
  by_contra fail
  obtain ⟨S, x, d, position, gain⟩ := positions_of_fades fade fail m (B + 1)
  exact (lt_add_one B).not_ge (gain.trans (cap S x d position))

/-- The same positive width works for both the packing and covering
tests. The dates on which the two guarantees start may differ. -/
theorem cap_iff_covered (h : Model W eval) (pos : 0 < c) :
    (∃ m B, Cap W eval D c m B) ↔ ∃ m a, FiniteCost a ∧ Covered W eval D c m a := by
  refine ⟨fun bound => Covering.of_tails h.cube pos ((tails_iff_cap h.fades).mpr bound), ?_⟩
  rintro ⟨m, a, ⟨_, B, paid⟩, cover⟩
  exact ⟨m, B / 2, cover.cap h.cube paid⟩

theorem Cap.cheap (h : Model W eval) (cap : Cap W eval D c m B) (pos : 0 < c) (le : c ≤ 1) :
    Cheap W eval D :=
  ⟨c, pos, le, (tails_iff_cap h.fades).mpr ⟨m, B, cap⟩⟩

theorem Covered.cheap (h : Model W eval) (cover : Covered W eval D c m a)
    (pos : 0 < c) (le : c ≤ 1) (cost : FiniteCost a) : Cheap W eval D := by
  obtain ⟨_, paid⟩ := cost.2
  exact (cover.cap h.cube paid).cheap h pos le

theorem cheap_iff_cap (h : Model W eval) :
    Cheap W eval D ↔ ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ m B, Cap W eval D c m B := by
  simp only [Cheap, tails_iff_cap h.fades]

theorem cheap_iff_covered (h : Model W eval) :
    Cheap W eval D ↔
      ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ m a, FiniteCost a ∧ Covered W eval D c m a := by
  refine ⟨Cheap.covered h.cube, ?_⟩
  rintro ⟨c, pos, le, m, a, cost, cover⟩
  exact cover.cheap h pos le cost

end Rati.LogicalInduction.Compact.Risk
