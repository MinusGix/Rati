/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniformScreen
import Rati.LogicalInduction.CompactUniformRecode

/-!
# Causal stakes and changing the published row

Two operations preserve local dependence on external instructions.
The first rescales today's orders from preceding marks. The second
substitutes a different affine price transformation at every date.
The full list of past prices may enter today's policy.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Uniform

open Adaptive
open Rati.LogicalInduction.Existence

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {e : (C → V) → ℕ → Policy Φ} {r : (C → V) → Rule Φ}
variable {D : ℕ → Φ → Set ℚ} {A : Set ℚ} {x y ε : ℚ}
open AdaptiveGraded GradedClaims
open Universal Universal.Effective

variable {P Q : Market Φ ℚ} {i k n m : ℕ}
open Moving (marks reduce)

variable {Y : Market Φ ℚ → Market Φ ℚ}

theorem reduce_read (eval : World → Φ → ℚ) (Y : Market Φ ℚ → Market Φ ℚ)
    {F : (ℕ → World → ℚ) → ℕ → ℚ}
    (past : ∀ x y n, (∀ i < n, x i = y i) → F x n = F y n)
    (h : Described e) : Described fun u k => reduce eval Y F (e u k) := by
  intro k n P u
  let H : Market Φ ℚ := fun t => if t < n then P t else 0
  obtain ⟨S, old⟩ := h.replay (max k n) H u
  obtain ⟨T, now⟩ := h k n P u
  classical
  refine ⟨S ∪ T, fun v eq => ?_⟩
  have see := old v (fun i hi => eq i (mem_union_left _ hi)) k (le_max_left ..)
  have current := now v (fun i hi => eq i (mem_union_right _ hi))
  let scale (u) := F (marks (Y H) eval ((e u k).toTrader H)) n
  have same : scale u = scale v := by
    apply past
    intro i lt
    funext w
    unfold marks worldProfit
    apply sum_congr rfl
    intro d hd
    have le := (Nat.le_of_lt_succ (mem_range.mp hd)).trans (lt.le.trans (le_max_right k n))
    exact congrArg (fun day : DayStrategy Φ ℚ =>
      portfolioProfit (Y H) eval (day.toPortfolio H) w d) (see d le)
  change (((e u k).freeze P).day n).constScale (scale u) =
    (((e v k).freeze P).day n).constScale (scale v)
  rw [same]
  exact congrArg (DayStrategy.constScale (scale v)) current

def shift (p : Market Φ ℚ) (c : ℕ → ℚ) (P : Market Φ ℚ) (n : ℕ) (j : Φ) :=
  (1 - c n) * p n j + c n * P n j

def adapt (p : Market Φ ℚ) (c : ℕ → ℚ) : Policy Φ → Policy Φ :=
  (affine p (fun n _ => c n)).policy

theorem adapt_read (p : Market Φ ℚ) (c : ℕ → ℚ) (h : Described e) :
    Described fun u i => adapt p c (e u i) :=
  (affine p (fun n _ => c n)).described h

theorem adapt_orders (p : Market Φ ℚ) (c : ℕ → ℚ) (q : Policy Φ) (P : Market Φ ℚ) :
    (adapt p c q).toTrader P = q.toTrader (shift p c P) :=
  (affine p (fun n _ => c n)).replay q P

end Uniform

end Rati.LogicalInduction.Compact
