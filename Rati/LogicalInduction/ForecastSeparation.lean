/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastUniform

/-!
# A strict separation for every uniformly fast family

A universal interpreter with a common polynomial clock cannot capture
all polynomial-time exploitation. One path evades every indexed desk
and admits another polynomial-time predictor which is always right.

The index is binary. Exponentiating eight by an arbitrary such index
would not fit the clock. On an input of length n we truncate each index
at n before enumerating rivals or producing a geometric weight.
-/

namespace Rati.LogicalInduction.Forecast

open BitCost

theorem fast_power (a : ℚ) : Fast (fun w : Word => a^w.length) := by
  have h : Fast (fun w : Word => (w.map fun _ => a).prod) :=
    (Fast.id.map' (Fast.const a)).prod
  refine h.congr fun w => ?_
  simp

def capped (d : ArrayRule) (z : Word × ℕ) : ℚ :=
  let k := (z.1.take z.2).length
  ∑ e ∈ Finset.range (k+1), d z.2 e z.1 / 8^k

theorem fast_capped {d : ArrayRule} (h : Uniform (fun z : ℕ × ℕ => d z.1 z.2)) :
    Fast (capped d) := by
  have t : Fast (fun z : Word × ℕ => z.1.take z.2) := Fast.fst.take Fast.snd
  have c : Fast (fun z : (Word × ℕ) × ℕ => d z.1.2 z.2 z.1.1) :=
    h.atInputs ((Fast.snd.comp Fast.fst).pair Fast.snd) (Fast.fst.comp Fast.fst)
  unfold capped
  simpa only [sum_range_eq] using
    (t.range_succ.map (c.div ((fast_power 8).comp (t.comp Fast.fst)))).sum

theorem fast_total {d : ArrayRule} (h : Uniform (fun z : ℕ × ℕ => d z.1 z.2)) :
    Fast (total d) := by
  have a : Fast (fun w : Word =>
      ((List.range w.length).map (fun k => capped d (w,k))).sum) :=
    (Fast.id.range.map (fast_capped h)).sum
  refine a.congr fun w => ?_
  rw [sum_range_eq]
  apply Finset.sum_congr rfl
  intro k hk
  have e := (Finset.mem_range.mp hk).le
  simp [capped, List.length_take, min_eq_left e, cohort]

theorem fast_cheaper {d : ArrayRule} (h : Uniform (fun z : ℕ × ℕ => d z.1 z.2)) :
    Fast (cheaper d) :=
  ((fast_total h).comp (Fast.id.append (Fast.const [true]))).le
    ((fast_total h).comp (Fast.id.append (Fast.const [false])))

/-- The exploit is a single printed order per day. It doubles capital
on every outcome that actually occurs. -/
theorem separation {D : Family} (h : Uniform D) :
    ∃ x : Path, (∀ e, ¬ ExploitsStream (live x) payoff (fair x) (run (D e) x)) ∧
      (∃ g : Word → Bool, Fast g ∧ ∀ n, g (past x n) = x n) ∧ ¬ Safe x := by
  have a := fast_cheaper (uniform_accounts h)
  exact ⟨resist D, avoids_family D, ⟨_, a, follow_step _⟩, predictable_unsafe a (follow_step _)⟩

/-- Even matching which paths are exploitable is impossible for one
uniform polynomial time evaluator, regardless of reindexing. -/
theorem no_complete_interpreter {D : Family} (h : Uniform D) :
    ¬ ∀ x : Path, ¬ Safe x → ∃ e, ExploitsStream (live x) payoff (fair x) (run (D e) x) := by
  intro complete
  obtain ⟨x, hx, _, bad⟩ := separation h
  obtain ⟨e, he⟩ := complete x bad
  exact hx e he

end Rati.LogicalInduction.Forecast
