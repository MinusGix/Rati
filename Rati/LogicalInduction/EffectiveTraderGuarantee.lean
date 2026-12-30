/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderGuaranteeDef
import Rati.LogicalInduction.EffectiveTraderCriterion
import Rati.LogicalInduction.EffectiveTraderPresentation

/-!
# A tail bound from recognizable lower bounds alone

If guaranteed gains are unbounded at unit risk on every tail, search for
a sequence of disjoint blocks with summable risk and growing guaranteed
profit. Each search only tests lower bounds. A surviving world on each
settlement date then witnesses exploitation by the combined schedule.
-/

namespace Rati.LogicalInduction.Universal.Effective

open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ}

/-- Any surviving world witnesses the success of this block. -/
theorem Secures.wins {i s : ℕ} {u : Window Φ} (h : Secures W eval P i s u)
    (live : (W.atDay u.1).Nonempty) : Wins W eval (fun _ => Set.univ) P i s u := by
  obtain ⟨w, hw⟩ := live
  obtain ⟨d, gt, low⟩ := h.2.2
  exact ⟨h.1, fun n hn => ⟨trivial, h.2.1 n hn⟩, w, hw, gt.trans_le (low w hw)⟩

private theorem exists_secures (live : ∀ n, (W.atDay n).Nonempty)
    (failure : ¬ Guaranteed W eval P) (i s : ℕ) : ∃ u, Secures W eval P i s u := by
  let c : ℚ := blockRisk i / 2
  have pos : 0 < c := half_pos (blockRisk_pos i)
  have small : c < blockRisk i := half_lt_self (blockRisk_pos i)
  unfold Guaranteed at failure
  push Not at failure
  obtain ⟨T, late, m, risk, d, low, gt⟩ :=
    failure s _ (le_max_left 1 (((i : ℚ) + 1) / c))
  have progress : s ≤ m := by
    by_contra! early
    obtain ⟨w, hw⟩ := live m
    have no := low w hw
    rw [quiet late early] at no
    exact gt.not_ge (no.trans (zero_le_one.trans (le_max_left ..)))
  have large : (i : ℚ) + 1 < c * d := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp ((le_max_right ..).trans_lt gt)
  let U : Trader Φ ℚ := fun n => c • (if n ≤ m then T n else 0)
  have off (n : ℕ) (hn : n < s ∨ m < n) : U n = 0 := by
    rcases hn with early | after
    · simp [U, late n early]
    · simp [U, after.not_ge]
  obtain ⟨u, eq, same⟩ := record off
  refine ⟨u, ?_⟩
  unfold Secures
  rw [eq, same]
  refine ⟨progress, fun n hn => ⟨-c, neg_lt_neg small, ?_⟩, c * d, large, ?_⟩
  · intro w hw
    unfold U
    rw [worldProfit_smul, stopped, min_eq_left hn]
    simpa using mul_le_mul_of_nonneg_left (risk n hn w hw) pos.le
  intro w hw
  unfold U
  rw [worldProfit_smul, stopped, min_self]
  exact mul_le_mul_of_nonneg_left (low w hw) pos.le

/-- With computable prices and recognizable strict floors, safety against
computable traders bounds what any finite run can guarantee on a tail. -/
theorem guaranteed_bound [Primcodable Φ] (live : ∀ n, (W.atDay n).Nonempty)
    (comp : Computable₂ P) (floors : Floors W eval)
    (safe : IsLogicalInductorStream W eval (schedules Φ) P) : Guaranteed W eval P := by
  by_contra failure
  obtain ⟨u, alg, secure⟩ := choose_re (p := fun x : ℕ × ℕ => Secures W eval P x.1 x.2)
    (secures_re comp floors) (fun x => exists_secures live failure x.1 x.2)
  have win (i s : ℕ) := (secure (i, s)).wins (live _)
  have zero : ∀ _ : ℕ, (0 : Portfolio Φ ℚ) ∈ Set.univ := fun _ => trivial
  apply safe _ (splice_computable (u := fun i s => u (i, s)) alg)
  exact (splice_exploits (allowed := fun _ => Set.univ) zero
    (fun i s => (win i s).1) (fun i s => (win i s).valid zero)
    (fun _ _ _ => outside) (fun i s => (win i s).risk) (fun i s => (win i s).2.2)).2

end Rati.LogicalInduction.Universal.Effective
