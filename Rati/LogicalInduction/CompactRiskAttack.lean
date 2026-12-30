/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskAttackBudget

/-!
# A funded finite attack from a large feasible position

Buy in cells with large discounts and sell at the first small discount.
On the prescribed menus each decision is exact. The strategy is
continuous in all prices and risks at most one even off the menus.
The deadline is the day after the last cell of the position, without
any wait for further settlement or any independence of claims.
-/

namespace Rati.LogicalInduction.Compact.Risk

open Finset Attack

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m : ℕ} {c B : ℚ}

/-- The finite portfolio determines one causal trader and one deadline
for every price path fitting the menus. -/
theorem attack (h : Limits W eval) (pos : 0 < c) (goal : 0 < B) (small : (2 * B + 2) * c ≤ 1)
    (good : RelativePosition W eval D c m S x d) (large : 2 * B + 2 ≤ ∑ i ∈ S, x i * d i) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ (∀ n < m, (q.day n).orders = []) ∧
      ∃ N : ℕ, ∀ P : Market Φ ℚ, Fits D P → ∃ n < N, ∃ w ∈ W.atDay n,
        B < worldProfit P eval (q.toTrader P) w n := by
  classical
  have : Nonempty World := (h.live 0).to_subtype.map Subtype.val
  choose! w live hole using fun i hi => (good.2 i hi).2
  let L (i : ℕ × Φ) := 1 - eval (w i) i.2
  let u (i : ℕ × Φ) := c * L i
  let H (i : ℕ × Φ) := (2 * B + 2) / L i
  have lp (i) (hi : i ∈ S) : 0 < L i := by
    obtain ⟨_, p, lt, top, _⟩ := hole i hi
    exact pos_of_mul_pos_right ((p.trans lt).trans top) pos.le
  have hit (i) (hi : i ∈ S) : H i * L i = 2 * B + 2 := div_mul_cancel₀ _ (lp i hi).ne'
  have size (i) (hi : i ∈ S) : 0 < H i ∧ H i * u i ≤ 1 := by
    refine ⟨div_pos (by positivity) (lp i hi), ?_⟩
    rw [show u i = L i * c from mul_comm _ _, ← mul_assoc, hit i hi]
    exact small
  obtain ⟨f, a⟩ := masks (u := u) hole
  obtain ⟨g, b⟩ := sales a.rank a.unit
  have legal : ∀ i ∈ S, (order f g x H i).rank ≤ i.1 := fun _ hi => order_rank a b H hi
  obtain ⟨q, quiet, profit⟩ := assemble eval (fun i hi => (good.2 i hi).1) legal
  let last := S.sup Prod.fst
  have late : ∀ i ∈ S, i.1 ≤ last := fun _ hi => le_sup hi
  refine ⟨q, ?_, quiet, last + 1, ?_⟩
  · intro P n w hw
    have nn := sum_nonneg (s := S) (fun _ hi => credit_nonneg h size good.1 a b P hw hi)
    have bound := nn.trans (total (H := H) good.1 b P hw)
    rw [← profit] at bound
    linarith only [bound]
  intro P fit
  have binary i (hi : i ∈ S) : (f i).eval P = 0 ∨ (f i).eval P = 1 :=
    (a.edge P fit i hi).imp_right And.left
  rcases b.first P binary with full | ⟨i, hi, zero, one⟩
  · obtain ⟨w, hw⟩ := h.live last
    refine ⟨last, Nat.lt_succ_self _, w, hw, ?_⟩
    have bound := large.trans (collected good.1 a b fit hw late full H)
    rw [← profit] at bound
    linarith only [bound]
  have hw := live i hi
  refine ⟨i.1, Nat.lt_succ_of_le (late i hi), w i, hw, ?_⟩
  have first := winner (size i hi) good.1 a hi zero one (h.top _ (W.anti (Nat.zero_le _) hw) i.2)
  have high := first.trans_le (single_le_sum
    (fun _ hj => credit_nonneg h size good.1 a b P hw hj) hi)
  have bound := high.trans_le (total (H := H) good.1 b P hw)
  rw [← profit] at bound
  linarith only [bound, show H i * (1 - eval (w i) i.2) = 2 * B + 2 from hit i hi]

end Rati.LogicalInduction.Compact.Risk
