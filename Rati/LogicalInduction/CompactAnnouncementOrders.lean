/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameObservers

/-!
# Orders announced before a price is chosen

Scalar functions use the expression primitives on one row.
Portfolios are finite sums of fixed positions with such
multipliers. These are exactly the responses an adaptive policy
can offer after a fixed history.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

inductive Scalar (Φ : Type*) : ((Φ → ℚ) → ℚ) → Prop
  | const (c : ℚ) : Scalar Φ (fun _ => c)
  | price (j : Φ) : Scalar Φ (fun p => p j)
  | add {x y : (Φ → ℚ) → ℚ} : Scalar Φ x → Scalar Φ y → Scalar Φ (fun p => x p + y p)
  | mul {x y : (Φ → ℚ) → ℚ} : Scalar Φ x → Scalar Φ y → Scalar Φ (fun p => x p * y p)
  | max {x y : (Φ → ℚ) → ℚ} : Scalar Φ x → Scalar Φ y → Scalar Φ (fun p => Max.max (x p) (y p))
  | safeInv {x : (Φ → ℚ) → ℚ} : Scalar Φ x → Scalar Φ (fun p => 1 / Max.max 1 (x p))

inductive Bid (Φ : Type*) : Request Φ → Prop
  | fixed (q : Portfolio Φ ℚ) : Bid Φ (fun _ => q)
  | add {L M : Request Φ} : Bid Φ L → Bid Φ M → Bid Φ (fun p => L p + M p)
  | scale {x : (Φ → ℚ) → ℚ} {L : Request Φ} : Scalar Φ x → Bid Φ L → Bid Φ (fun p => x p • L p)

theorem Scalar.sub (hx : Scalar Φ x) (hy : Scalar Φ y) :
    Scalar Φ (fun p => x p - y p) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hx.add ((Scalar.const (-1)).mul hy)

theorem Scalar.abs (hx : Scalar Φ x) : Scalar Φ (fun p => |x p|) := by
  simpa only [abs_eq_max_neg, neg_one_mul] using hx.max ((Scalar.const (-1)).mul hx)

theorem Scalar.sum {u : I → (Φ → ℚ) → ℚ} (S : Finset I) (all : ∀ i ∈ S, Scalar Φ (u i)) :
    Scalar Φ (fun p => ∑ i ∈ S, u i p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Scalar.const (Φ := Φ) 0)
  | @insert i S miss ih =>
    simp only [sum_insert miss]
    exact (all i (mem_insert_self ..)).add (ih fun _ h => all _ (mem_insert_of_mem h))

theorem Scalar.cost (q : Portfolio Φ ℚ) : Scalar Φ (fun p => Universal.value p q) := by
  unfold Universal.value Finsupp.sum
  exact Scalar.sum (u := fun j p => q j * p j) q.support fun j _ =>
    (Scalar.const _).mul (.price j)

theorem Bid.sum {u : I → Request Φ} (S : Finset I) (all : ∀ i ∈ S, Bid Φ (u i)) :
    Bid Φ (fun p => ∑ i ∈ S, u i p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Bid.fixed (0 : Portfolio Φ ℚ))
  | @insert i S miss ih =>
    simp only [sum_insert miss]
    exact (all i (mem_insert_self ..)).add (ih fun _ h => all _ (mem_insert_of_mem h))

theorem Bid.cost (h : Bid Φ L) : Scalar Φ (fun p => Universal.value p (L p)) := by
  induction h with
  | fixed => exact .cost _
  | add _ _ l r => simp only [Universal.value_add]; exact l.add r
  | scale x _ ih => simp only [Universal.value_smul]; exact x.mul ih

theorem Bid.pay (h : Bid Φ L) (r : Φ → ℚ) :
    Scalar Φ (fun p => Universal.value r (L p)) := by
  induction h with
  | fixed => exact .const _
  | add _ _ l k => simp only [Universal.value_add]; exact l.add k
  | scale x _ ih => simp only [Universal.value_smul]; exact x.mul ih

theorem Bid.linear (h : Bid Φ L) (A : Portfolio Φ ℚ →ₗ[ℚ] Portfolio Φ ℚ) :
    Bid Φ (fun p => A (L p)) := by
  induction h with
  | fixed => exact .fixed _
  | add _ _ l r => simp only [map_add]; exact l.add r
  | scale x _ ih => simp only [map_smul]; exact ih.scale x

theorem Bid.finite (h : Bid Φ L) : ∃ S : Finset Φ, ∀ p, (L p).support ⊆ S := by
  classical
  induction h with
  | fixed q => exact ⟨q.support, fun _ => Subset.rfl⟩
  | add _ _ l r =>
    obtain ⟨S, left⟩ := l
    obtain ⟨T, right⟩ := r
    exact ⟨S ∪ T, fun p => Finsupp.support_add.trans (union_subset_union (left p) (right p))⟩
  | scale _ _ ih =>
    obtain ⟨S, small⟩ := ih
    exact ⟨S, fun p => Finsupp.support_smul.trans (small p)⟩

theorem Scalar.freeze (e : ExpressibleFeature Φ ℚ) (n) (H : Market Φ ℚ) :
    Scalar Φ (fun p => e.eval (Function.update H n p)) := by
  induction e with
  | const => exact .const _
  | price d j =>
    by_cases eq : d = n
    · subst d
      simp only [ExpressibleFeature.eval, Function.update_self]
      exact .price _
    simp only [ExpressibleFeature.eval, Function.update_of_ne eq]
    exact .const _
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | max _ _ u v => exact u.max v
  | safeInv _ u => exact u.safeInv

theorem Bid.day (d : DayStrategy Φ ℚ) (n) (H : Market Φ ℚ) :
    Bid Φ (fun p => d.toPortfolio (Function.update H n p)) := by
  obtain ⟨l⟩ := d
  unfold DayStrategy.toPortfolio
  induction l with
  | nil => exact .fixed 0
  | cons a l ih =>
    have one := (Bid.fixed (Finsupp.single a.1 (1:ℚ))).scale (Scalar.freeze a.2 n H)
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one] at one
    exact one.add ih

theorem Bid.policy (u : Policy Φ) (n) (H : Market Φ ℚ) : Bid Φ (request u.toTrader n H) := by
  rw [Game.policy_order]
  exact day _ _ _

theorem Scalar.compile (h : Scalar Φ x) (n : ℕ) :
    ∃ e : ExpressibleFeature Φ ℚ, e.rank ≤ n ∧ ∀ P, e.eval P = x (P n) := by
  induction h with
  | const c => exact ⟨.const c, Nat.zero_le _, fun _ => rfl⟩
  | price j => exact ⟨.price n j, le_rfl, fun _ => rfl⟩
  | add _ _ l r | mul _ _ l r | max _ _ l r =>
    obtain ⟨a, ha, ra⟩ := l
    obtain ⟨b, hb, rb⟩ := r
    first
    | exact ⟨.add a b, max_le ha hb, fun P => congrArg₂ (· + ·) (ra P) (rb P)⟩
    | exact ⟨.mul a b, max_le ha hb, fun P => congrArg₂ (· * ·) (ra P) (rb P)⟩
    | exact ⟨.max a b, max_le ha hb, fun P => congrArg₂ Max.max (ra P) (rb P)⟩
  | safeInv _ ih =>
    obtain ⟨a, ha, ra⟩ := ih
    exact ⟨.safeInv a, ha, fun P => congrArg (fun t => 1 / Max.max 1 t) (ra P)⟩

theorem Bid.compile (h : Bid Φ L) (n : ℕ) :
    ∃ s : DayStrategy Φ ℚ, s.rank ≤ n ∧ ∀ P, s.toPortfolio P = L (P n) := by
  induction h with
  | fixed q =>
    obtain ⟨z, _, run⟩ := Panel.script (fun _ => q) (fun _ => .const 1) fun _ => Nat.zero_le _
    exact ⟨z.day n, z.causal n, fun P => (run P n).trans (one_smul ℚ _)⟩
  | add _ _ l r =>
    obtain ⟨a, ha, ra⟩ := l
    obtain ⟨b, hb, rb⟩ := r
    exact ⟨a.add b, by rw [DayStrategy.rank_add]; exact max_le ha hb, fun P => by
      rw [DayStrategy.toPortfolio_add, ra, rb]⟩
  | scale x _ ih =>
    obtain ⟨e, he, re⟩ := x.compile n
    obtain ⟨b, hb, rb⟩ := ih
    exact ⟨b.scale e, DayStrategy.rank_scale_le _ _ he hb, fun P => by
      rw [DayStrategy.toPortfolio_scale, re, rb]⟩

end Announcement

end Rati.LogicalInduction.Compact
