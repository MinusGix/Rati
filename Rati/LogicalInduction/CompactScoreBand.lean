/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreCompression

/-!
# Compression under a moving accuracy requirement

The fresh price may be constrained to any interval, separately for
each date. Either the smallest allowed errors already defeat the
tests, or the exact criterion uses the largest allowed squared error
as a common multiplier. Only endpoint prices are needed for the
lower bound.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Profile OpenFrontier Effective
open Diagonal (orders discount mark)

variable {f g : ℕ → ℚ} {w : ℕ → ℕ → ℚ} {i j k m n : ℕ}
  {u v : Bits} {P Q : Path}

structure Band where
  lo : ℕ → ℚ
  hi : ℕ → ℚ
  low : ∀ t, 0 ≤ lo t
  le : ∀ t, lo t ≤ hi t
  high : ∀ t, hi t ≤ 1

namespace Band

variable (b : Band)

def allowed : Set Path := {P | Reader.UnitPrices P ∧
  ∀ t, b.lo t ≤ discount P t ∧ discount P t ≤ b.hi t}

def base (t : ℕ) := b.lo t ^ 2

def room (t : ℕ) := b.hi t ^ 2

def weight (f : ℕ → ℚ) (t : ℕ) := f t * b.room t

def scaled (w : ℕ → ℕ → ℚ) := fun i => b.weight (w i)

def relative (P : Path) (t : ℕ) := error P t / b.room t

theorem valid (unit : UnitRange f) : UnitRange (b.weight f) := by
  intro t
  have le : b.room t ≤ 1 := pow_le_one₀ ((b.low t).trans (b.le t)) (b.high t)
  exact ⟨mul_nonneg (unit t).1 (sq_nonneg _),
    (mul_le_of_le_one_right (unit t).1 le).trans (unit t).2⟩

theorem weights (h : Weights w) : Weights (b.scaled w) := fun i => b.valid (h i)

theorem bounds (hp : P ∈ b.allowed) (t : ℕ) :
    b.base t ≤ error P t ∧ error P t ≤ b.room t :=
  ⟨pow_le_pow_left₀ (b.low t) (hp.2 t).1 2,
    pow_le_pow_left₀ ((b.low t).trans (hp.2 t).1) (hp.2 t).2 2⟩

theorem relative_unit (hp : P ∈ b.allowed) : UnitRange (b.relative P) := by
  intro t
  have nn : 0 ≤ b.room t := sq_nonneg _
  refine ⟨div_nonneg (sq_nonneg _) nn, ?_⟩
  rcases nn.eq_or_lt with eq | pos
  · simp [relative, ← eq]
  exact (div_le_one pos).mpr (b.bounds hp t).2

theorem convert (hp : P ∈ b.allowed) (f : ℕ → ℚ) :
    Pass f (error P) ↔ Pass (b.weight f) (b.relative P) := by
  have eq (t) : b.weight f t * b.relative P t = f t * error P t := by
    rcases (show 0 ≤ b.room t from sq_nonneg _).eq_or_lt with eq | pos
    · have zero := le_antisymm ((b.bounds hp t).2.trans_eq eq.symm)
        (show 0 ≤ error P t from sq_nonneg _)
      simp [relative, zero]
    rw [weight, relative, mul_assoc, mul_div_cancel₀ _ pos.ne']
  simp only [Pass, eq]

theorem pooled (w : ℕ → ℕ → ℚ) (k : ℕ) :
    b.weight (average w k) = average (b.scaled w) k := by
  funext t
  simp only [weight, average, pool, scaled, ← sum_mul]
  ring

def chart (u : Bits) : Path := fun n _ => 1 - if u n then b.hi n else b.lo n

theorem readable (n j) : Reads fun u => b.chart u n j :=
  (Reads.get n).map fun z : Bool => 1 - if z then b.hi n else b.lo n

theorem chart_in (u : Bits) : b.chart u ∈ b.allowed := by
  constructor
  · intro n j
    unfold chart
    split <;> constructor <;> linarith only [b.low n, b.le n, b.high n]
  intro t
  simp only [discount, chart, sub_sub_cancel]
  split
  · exact ⟨b.le _, le_rfl⟩
  exact ⟨le_rfl, b.le _⟩

private theorem chart_bounds (unit : UnitRange f) (u : Bits) (t : ℕ) :
    b.weight f t * mask ℚ u t ≤ f t * error (b.chart u) t ∧
      f t * error (b.chart u) t ≤ b.weight f t * mask ℚ u t + f t * b.base t := by
  have nn := (unit t).1
  have low : 0 ≤ f t * b.base t := mul_nonneg nn (sq_nonneg _)
  unfold base at low
  cases eq : u t <;>
    simp [mask, error, discount, chart, eq, weight, room, base, low]

theorem selected (unit : UnitRange f) (cheap : Pass f b.base) (u : Bits) :
    Pass f (error (b.chart u)) ↔ Pass (b.weight f) (mask ℚ u) := by
  constructor
  · intro ok
    exact ok.of_eventually_le (fun t => mul_nonneg (b.valid unit t).1 (mask_unit _ _).1)
      ⟨0, fun t _ => (b.chart_bounds unit u t).1⟩
  intro ok
  exact (FiniteCost.add ok cheap).of_eventually_le
    (fun t => mul_nonneg (unit t).1 (sq_nonneg _)) ⟨0, fun t _ => (b.chart_bounds unit u t).2⟩

theorem one (h : Weights w) (basis : Basis (b.scaled w)) :
    ∃ k, ∀ P ∈ b.allowed, Protects bits bitPayoff (tests w) P ↔
      ¬ ExploitsStream bits bitPayoff P (trader (average w k) P) := by
  obtain ⟨k, cover⟩ := basis
  refine ⟨k, fun P hp => ?_⟩
  unfold tests
  rw [family h, safe (h.average _), b.convert hp, b.pooled]
  exact (forall_congr' fun i => b.convert hp (w i)).trans
    (sufficient (b.weights h) cover (b.relative_unit hp))

theorem necessary (h : Weights w) (base_ok : PassAll w b.base)
    (yes : Compress w b.allowed) : Basis (b.scaled w) := by
  obtain ⟨_, _, read, ok⟩ := yes
  refine chart_basis (b.weights h) b.readable read fun u => ?_
  exact ((ok _ (b.chart_in u)).trans (family h _)).trans
    (forall_congr' fun i => b.selected (h i) (base_ok i) u)

theorem exists_iff (h : Weights w) :
    (∃ P ∈ b.allowed, Protects bits bitPayoff (tests w) P) ↔ PassAll w b.base := by
  constructor
  · rintro ⟨P, hp, ok⟩ i
    exact ((family h P).mp ok i).of_eventually_le
      (fun t => mul_nonneg (h i t).1 (sq_nonneg _))
      ⟨0, fun t _ => mul_le_mul_of_nonneg_left (b.bounds hp t).1 (h i t).1⟩
  intro ok
  have eq : error (b.chart fun _ => false) = b.base := by
    funext t
    simp [error, discount, chart, base]
  exact ⟨_, b.chart_in (fun _ => false), (family h _).mpr (by rw [eq]; exact ok)⟩

theorem all_iff (h : Weights w) :
    (∀ P ∈ b.allowed, Protects bits bitPayoff (tests w) P) ↔ PassAll w b.room := by
  constructor
  · intro ok
    have eq : error (b.chart fun _ => true) = b.room := by
      funext t
      simp [error, discount, chart, room]
    exact eq ▸ (family h _).mp (ok _ (b.chart_in (fun _ => true)))
  intro yes P hp
  exact (family h P).mpr fun i => (yes i).of_eventually_le
    (fun t => mul_nonneg (h i t).1 (sq_nonneg _))
    ⟨0, fun t _ => mul_le_mul_of_nonneg_left (b.bounds hp t).2 (h i t).1⟩

theorem fail (h : Weights w) (bad : ¬ PassAll w b.base) : Compress w b.allowed := by
  obtain ⟨i, miss⟩ := not_forall.mp bad
  refine singleton (Syntax.local_orders (program (w i))) fun P hp => ?_
  exact ⟨fun yes => protects_iff.mp yes i, fun yes => (miss (FiniteCost.of_eventually_le
    ((safe (h i) P).mp yes) (fun t => mul_nonneg (h i t).1 (sq_nonneg _))
    ⟨0, fun t _ => mul_le_mul_of_nonneg_left (b.bounds hp t).1 (h i t).1⟩)).elim⟩

theorem compress_iff (h : Weights w) :
    Compress w b.allowed ↔ (PassAll w b.base → Basis (b.scaled w)) := by
  refine ⟨fun yes base => b.necessary h base yes, fun ok => ?_⟩
  by_cases base : PassAll w b.base
  · obtain ⟨k, one⟩ := b.one h (ok base)
    exact singleton (Syntax.local_orders (program (average w k))) one
  exact b.fail h base

end Band

end Score

end Rati.LogicalInduction.Compact
