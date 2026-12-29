/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactCataloguePool

/-!
# One funded trader defeats a countable catalogue

For catalogue entry i start its component on date i. A component
that wins forces the weighted sum to win, since all other losses
together are bounded by the remaining budget.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Catalogue

open Profile (Bits Path)
open Profile.Syntax (Feature Legal code Code)
open OpenFrontier Universal.Effective
open Diagonal (orders discount mark)
open Existence.Language

variable {m n i j k : ℕ} {S : Menu} {P Q : Path} {H : ℕ → Text}

variable {w : Bits}

theorem capital (idle : ∀ i, Dormant i (H i)) (live : w ∈ bits.atDay n) (P : Path) :
    ∑ i ∈ range (n+1), weight i * (worldProfit P bitPayoff (order (H i) P) w n + 1) ≤
      worldProfit P bitPayoff (order (mix H) P) w n + 1 := by
  simp only [profits idle P n w live, mul_add, mul_one, sum_add_distrib]
  exact add_le_add le_rfl (budget _)

theorem credit (low : ∀ i, Profile.Funded (order (H i))) (live : w ∈ bits.atDay n)
    (P : Path) (i) :
    0 ≤ weight i * (worldProfit P bitPayoff (order (H i) P) w n + 1) :=
  mul_nonneg (positive i).le (by linarith only [low i P n w live])

theorem floor (idle : ∀ i, Dormant i (H i)) (low : ∀ i, Profile.Funded (order (H i))) :
    Profile.Funded (order (mix H)) := by
  intro P n w live
  have valid := (sum_nonneg (fun i _ => credit low live P i)).trans (capital idle live P)
  linarith only [valid]

theorem before {r : Text} (idle : Dormant k r) (P : Path)
    (early : n < k) (live : w ∈ bits.atDay n) :
    worldProfit P bitPayoff (order r P) w n = 0 := by
  have zero : mark (discount P) (fun j => (r j).eval P) (n+1) = 0 := by
    exact sum_eq_zero fun j hj => by
      dsimp only
      rw [idle P j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt early), zero_mul]
  simp [order, Diagonal.profit _ _ n live, zero, idle P n early]

theorem wins (idle : ∀ i, Dormant i (H i)) (low : ∀ i, Profile.Funded (order (H i)))
    (hit : ExploitsStream bits bitPayoff P (order (H k) P)) :
    ExploitsStream bits bitPayoff P (order (mix H) P) := by
  refine ⟨⟨1, floor idle low P⟩, fun B => ?_⟩
  obtain ⟨n, w, live, over⟩ := hit.2 ((max 0 B + 1) / weight k)
  have pos := positive k
  have late : k ≤ n := by
    by_contra! early
    rw [before (idle k) P early live] at over
    exact over.not_ge (by positivity)
  have lower := (single_le_sum (f := fun i =>
    weight i * (worldProfit P bitPayoff (order (H i) P) w n + 1))
    (fun i _ => credit low live P i) (mem_range.mpr (Nat.lt_succ_of_le late))).trans
    (capital idle live P)
  rw [div_lt_iff₀ pos] at over
  exact ⟨n, w, live, by linarith only [lower, over, le_max_right (0 : ℚ) B, pos]⟩

theorem defeat (book : ℕ → Menu) :
    ∃ C : Code, Profile.Funded C.toTrader ∧
      ∀ P, (∃ k, Follows (book k) k P) → ExploitsStream bits bitPayoff P (C.toTrader P) := by
  choose H valid idle low attack using fun k => component (book k) k
  let C := Profile.Syntax.code (rank valid)
  have eq : C.toTrader = order (mix H) :=
    funext fun P => Profile.Syntax.code_eq (rank valid) P
  refine ⟨C, eq.symm ▸ floor idle low, ?_⟩
  rintro P ⟨k, ok⟩
  rw [eq]
  exact wins idle low (attack k P ok)

end Catalogue

end Rati.LogicalInduction.Compact
