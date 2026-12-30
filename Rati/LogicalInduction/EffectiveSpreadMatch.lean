/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadTeam

/-!
# Matching separate decisions at a threshold

Each reader uses its own answer in the expression for the spread trade.
It is enough for one of them to sell at full size when the pair sell.
If both buy, a fixed fraction of the current threshold must be earned.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Finset Reader

variable {τ : Type*} {f : ℚ → σ} {g : ℚ → τ}
  {P Q : Market (Option Φ) ℚ} {v : World} {j : ℕ → Option Φ}

structure Match (k : ℕ) (d x y : ℚ) : Prop where
  left : -((k : ℚ) + 1) ≤ x ∧ x ≤ 1
  right : -((k : ℚ) + 1) ≤ y ∧ y ≤ 1
  neg : d < 0 → x ≤ 0 ∧ y ≤ 0
  split : (d ≤ Signal.limit k ∧ (x = -((k : ℚ) + 1) ∨ y = -((k : ℚ) + 1))) ∨
    (Signal.limit k / 2 ≤ d ∧ x = 1 ∧ y = 1)

namespace Match

variable {k : ℕ} {d x y : ℚ}

theorem swap (h : Match k d x y) : Match k d y x := by
  refine ⟨h.right, h.left, fun lt => (h.neg lt).symm, ?_⟩
  exact h.split.imp (fun a => ⟨a.1, a.2.symm⟩) (fun a => ⟨a.1, a.2.symm⟩)

theorem sell (h : Match k d x y) (sale : x < 1 ∨ y < 1) :
    d ≤ Signal.limit k ∧ (x = -((k : ℚ) + 1) ∨ y = -((k : ℚ) + 1)) := by
  refine h.split.resolve_right fun high => ?_
  simp [high.2.1, high.2.2] at sale

theorem buy (h : Match k d x y) (no : ¬ (x < 1 ∨ y < 1)) :
    Signal.limit k / 2 ≤ d ∧ x = 1 ∧ y = 1 := by
  refine h.split.resolve_left fun low => ?_
  apply no
  rcases low.2 with a | b
  · left
    rw [a]
    linarith [Nat.cast_nonneg (α := ℚ) k]
  right
  rw [b]
  linarith [Nat.cast_nonneg (α := ℚ) k]

end Match

namespace Team

variable (claim : ℕ → Φ) (f : ℚ → σ) (g : ℚ → τ) (l : Orders σ Φ) (r : Orders τ Φ)

def hit (P : Market (Option Φ) ℚ) (n k : ℕ) : Bool :=
  decide (l.atPrice f (fun _ => none) P n k < 1 ∨
    r.atPrice g (fun i => some (claim i)) P n k < 1)

theorem prior : Orders.Prior (hit claim f g l r) := by
  intro P Q n eq
  funext k
  rw [hit, hit, l.agree f _ n eq, r.agree g _ n eq]

def Compatible (P : Market (Option Φ) ℚ) : Prop :=
  ∀ n k, Match k (priceGap claim P n) (l.atPrice f (fun _ => none) P n k)
    (r.atPrice g (fun i => some (claim i)) P n k)

def Reachable (P : Market (Option Φ) ℚ) : Prop :=
  ∀ n k, k ≤ n → Match k (priceGap claim P n) (l.atPrice f (fun _ => none) P n k)
    (r.atPrice g (fun i => some (claim i)) P n k)

variable {claim f g l r}

theorem count_le (h : ℕ → ℕ → Bool) (n : ℕ) : Stage.count h n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Stage.count]
    split
    · exact Nat.succ_le_succ ih
    exact Nat.le_succ_of_le ih

theorem plays_of_reachable (ok : Reachable claim f g l r P) :
    let h := hit claim f g l r
    Stage.Plays (h P) (priceGap claim P) (l.qty h f (fun _ => none) P) ∧
      Stage.Plays (h P) (priceGap claim P) (r.qty h g (fun i => some (claim i)) P) := by
  let h := hit claim f g l r
  let K := Stage.count (h P)
  have sale (n) (lt : h P n (K n)) : priceGap claim P n ≤ Signal.limit (K n) :=
    ((ok n (K n) (count_le _ n)).sell (of_decide_eq_true lt)).1
  have buy (n) (no : ¬ h P n (K n)) :=
    (ok n (K n) (count_le _ n)).buy (fun lt => no (decide_eq_true lt))
  exact ⟨⟨fun n => (ok n (K n) (count_le _ n)).left, sale, fun n a =>
    ⟨(buy n a).1, (buy n a).2.1⟩, fun n a => ((ok n (K n) (count_le _ n)).neg a).1⟩,
    ⟨fun n => (ok n (K n) (count_le _ n)).right, sale, fun n a =>
    ⟨(buy n a).1, (buy n a).2.2⟩, fun n a => ((ok n (K n) (count_le _ n)).neg a).2⟩⟩

theorem plays (ok : Compatible claim f g l r P) :
    let h := hit claim f g l r
    Stage.Plays (h P) (priceGap claim P) (l.qty h f (fun _ => none) P) ∧
      Stage.Plays (h P) (priceGap claim P) (r.qty h g (fun i => some (claim i)) P) :=
  plays_of_reachable (fun n k _ => ok n k)

/-- The two policies are chosen before prices. The one with unbounded
gain can depend on the market. Each policy individually has bounded risk. -/
theorem either_of_reachable (ok : Reachable claim f g l r P) (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0) :
    let h := hit claim f g l r
    let A := read f (fun _ => none) (l.policy claim h) P
    let B := read g (fun i => some (claim i)) (r.policy claim h) P
    ExploitsStream (worlds W) (pay eval) P A ∨ ExploitsStream (worlds W) (pay eval) P B := by
  intro h A B
  have hp := prior claim f g l r
  obtain ⟨left, right⟩ := plays_of_reachable ok
  have down₁ := Orders.risk hp left cap unit
  have down₂ := Orders.risk hp right cap unit
  by_cases bounded : ∃ k, ∀ n, Stage.count (h P) n ≤ k
  · obtain ⟨k, le⟩ := bounded
    exact .inl ⟨down₁, Orders.rises hp left le⟩
  push Not at bounded
  by_contra neither
  have peak₁ : ¬ UnboundedAboveStream (worlds W) (pay eval) P A :=
    fun high => neither (.inl ⟨down₁, high⟩)
  have peak₂ : ¬ UnboundedAboveStream (worlds W) (pay eval) P B :=
    fun high => neither (.inr ⟨down₂, high⟩)
  unfold UnboundedAboveStream at peak₁ peak₂
  push Not at peak₁ peak₂
  obtain ⟨X, bound₁⟩ := peak₁
  obtain ⟨Y, bound₂⟩ := peak₂
  obtain ⟨L, _, le⟩ := cap
  obtain ⟨k, big⟩ := exists_nat_gt (max X Y + L)
  obtain ⟨n, large, sale⟩ := Stage.large (bounded k)
  let m := Stage.count (h P) n
  have high : max X Y < (m : ℚ) - L :=
    lt_sub_iff_add_lt.mpr (big.trans_le (by exact_mod_cast large : (k : ℚ) ≤ m))
  rcases ((ok n m (count_le _ n)).sell (of_decide_eq_true sale)).2 with full | full
  · obtain ⟨w, hw, win⟩ := Orders.sale hp left le unit zero n full
    exact (max_lt_iff.mp high).1.not_ge (win.trans (bound₁ n w hw))
  obtain ⟨w, hw, win⟩ := Orders.sale hp right le unit zero n full
  exact (max_lt_iff.mp high).2.not_ge (win.trans (bound₂ n w hw))

theorem either (ok : Compatible claim f g l r P) (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0) :
    let h := hit claim f g l r
    let A := read f (fun _ => none) (l.policy claim h) P
    let B := read g (fun i => some (claim i)) (r.policy claim h) P
    ExploitsStream (worlds W) (pay eval) P A ∨ ExploitsStream (worlds W) (pay eval) P B :=
  either_of_reachable (fun n k _ => ok n k) cap unit zero

end Team

end Rati.LogicalInduction.Universal.Effective.Spread
