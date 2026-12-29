/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveQuote
import Rati.LogicalInduction.QuoteEnergy
import Rati.LogicalInduction.QuoteStep

/-!
# A shared arithmetic program for learning a portfolio from a price vector

The same program builds legal price features or computes rational positions
directly. Its state is a vector of cumulative errors and a second vector
accumulating the errors *before* each step. The direct evaluator stores
these vectors, so it need not reevaluate earlier expressions.

The arithmetic here is exact. No bound on the bit length of rational
intermediate values is assumed.
-/

namespace Rati.LogicalInduction.QuoteDescent

/-- Operations permitted on the current quote. -/
structure Gates (α : Type*) where
  lit : ℚ → α
  add : α → α → α
  mul : α → α → α
  high : α → α → α
  divide : α → α

namespace Gates

variable {α : Type*} (g : Gates α)

/-- Evaluation commutes with each gate. -/
structure Sound (read : α → ℚ) : Prop where
  lit : ∀ c, read (g.lit c) = c
  add : ∀ a b, read (g.add a b) = read a + read b
  mul : ∀ a b, read (g.mul a b) = read a * read b
  high : ∀ a b, read (g.high a b) = max (read a) (read b)
  divide : ∀ a, read (g.divide a) = (max 1 (read a))⁻¹

def rat : Gates ℚ := ⟨id, (· + ·), (· * ·), max, fun a => (max 1 a)⁻¹⟩

theorem rat_sound : rat.Sound id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

abbrev Wire (Φ : Type*) (day : ℕ) :=
  {f : ExpressibleFeature Φ ℚ // f.rank ≤ day}

def symbolic (Φ : Type*) (day : ℕ) : Gates (Wire Φ day) where
  lit c := ⟨.const c, Nat.zero_le _⟩
  add a b := ⟨.add a.val b.val, max_le a.property b.property⟩
  mul a b := ⟨.mul a.val b.val, max_le a.property b.property⟩
  high a b := ⟨.max a.val b.val, max_le a.property b.property⟩
  divide a := ⟨.safeInv a.val, a.property⟩

theorem symbolic_sound {Φ : Type*} (day : ℕ) (P : Market Φ ℚ) :
    (symbolic Φ day).Sound (fun f => f.val.eval P) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun a => by simp [symbolic, ExpressibleFeature.eval, one_div]⟩

def neg (x : α) := g.mul (g.lit (-1)) x
def sub (x y : α) := g.add x (g.neg y)
def low (x y : α) := g.neg (g.high (g.neg x) (g.neg y))
def sum {k} (f : Fin k → α) :=
  ((List.finRange k).map f).foldr g.add (g.lit 0)
def top {m} (f : Fin (m + 1) → α) :=
  ((List.finRange (m + 1)).map f).foldr g.high (f 0)

namespace Sound

variable {g} {read : α → ℚ} (ok : g.Sound read)

include ok

theorem neg (x : α) : read (g.neg x) = -read x := by
  rw [Gates.neg, ok.mul, ok.lit, neg_one_mul]

theorem sub (x y : α) : read (g.sub x y) = read x - read y := by
  rw [Gates.sub, ok.add, ok.neg, sub_eq_add_neg]

theorem low (x y : α) : read (g.low x y) = min (read x) (read y) := by
  rw [Gates.low, ok.neg, ok.high, ok.neg, ok.neg]
  rcases le_total (read x) (read y) with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

theorem sum {k} (f : Fin k → α) :
    read (g.sum f) = ∑ i, read (f i) := by
  have h (l : List α) : read (l.foldr g.add (g.lit 0)) = (l.map read).sum := by
    induction l with
    | nil => exact ok.lit _
    | cons x l ih => rw [List.foldr_cons, ok.add, ih, List.map_cons, List.sum_cons]
  rw [Gates.sum, h, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _)]
  simp

theorem top {m} (f : Fin (m + 1) → α) :
    read (g.top f) =
      ((List.finRange (m + 1)).map (fun i => read (f i))).foldr max (read (f 0)) := by
  unfold Gates.top
  induction List.finRange (m + 1) with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ok.high, ih, List.map_cons, List.foldr_cons]

end Sound

/-- Materialize a stage before using its entries repeatedly. -/
@[noinline] def keep {k : ℕ} (f : Fin k → α) : Vector α k := Vector.ofFn f

@[simp] theorem keep_apply {k : ℕ} (f : Fin k → α) (i : Fin k) : (keep f).get i = f i := by
  simp [keep, Vector.get]
  rfl

variable {m k : ℕ} (rule : Blend) (A : Fin (m + 1) → Fin (k + 1) → ℚ)
    (v : Fin (k + 1) → α) (τ : ℚ)

/-- The priority variant fills one unit of weight from left to right.
All the comparisons between row indices are fixed at compile time. -/
def allocate (weights : Fin (m + 1) → α) (i : Fin (m + 1)) : α :=
  let used := g.sum fun j => if j < i then weights j else g.lit 0
  g.low (weights i) (g.high (g.lit 0) (g.sub (g.lit 1) used))

/-- Continuous response to the accumulated vector. Only near-maximal
rows receive positive mass. At least one has raw weight one. -/
def update (u : Fin (k + 1) → α) : Vector α (k + 1) :=
  let scores := keep fun i => g.sum fun j => g.mul (u j) (g.lit (A i j))
  let largest := g.top scores.get
  let weights := keep fun i =>
    g.high (g.lit 0) (g.sub (g.add (g.lit 1) (scores.get i)) largest)
  let project := match rule with
    | .proportional =>
      let scale := g.divide (g.sum weights.get)
      fun j => g.mul (g.sum fun i => g.mul (weights.get i) (g.lit (A i j))) scale
    | .priority =>
      let chosen := keep (g.allocate weights.get)
      fun j => g.sum fun i => g.mul (chosen.get i) (g.lit (A i j))
  keep fun j =>
    let clipped := g.high (g.lit (-1)) (g.low (g.lit 1) (u j))
    g.sub (g.sub (v j) (project j)) (g.mul (g.lit τ) clipped)

def advance (old : Vector α (k + 1) × Vector α (k + 1)) :=
  let delta := g.update rule A v τ old.1.get
  (keep fun j => g.add (old.1.get j) (delta.get j), keep fun j => g.add (old.2.get j) (old.1.get j))

/-- Maintain the current error and the unscaled sum in a single pass. -/
def run (t : ℕ) :=
  (g.advance rule A v τ)^[t] (keep fun _ => g.lit 0, keep fun _ => g.lit 0)

/-- Signed quantities to sell. -/
def sell (T : ℕ) : Vector α (k + 1) :=
  let total := (g.run rule A v τ T).2
  keep fun j => g.mul (g.lit (2 / (T : ℚ)^2)) (total.get j)

namespace Sound

variable {g} {read : α → ℚ} (ok : g.Sound read)

include ok

theorem allocate (weights : Fin (m + 1) → α) (i : Fin (m + 1)) :
    read (g.allocate weights i) = portion (fun j => read (weights j)) i := by
  simp only [Gates.allocate, ok.sum, ok.sub, ok.low, ok.high, ok.lit, portion, before,
    apply_ite read]

theorem update (u : Fin (k + 1) → α) (j : Fin (k + 1)) :
    read ((g.update rule A v τ u).get j) =
      step rule A (fun i => read (v i)) τ (fun i => read (u i)) j := by
  cases rule <;>
    simp only [Gates.update, keep_apply, ok.allocate, ok.sub, ok.mul, ok.sum, ok.divide,
      ok.high, ok.low, ok.add, ok.lit, ok.top, step, prediction, raw, mass, peak, score, clip] <;>
    rfl

theorem run (t : ℕ) :
    let f := step rule A (fun i => read (v i)) τ
    (∀ j, read ((g.run rule A v τ t).1.get j) = state f t j) ∧
    (∀ j, read ((g.run rule A v τ t).2.get j) = ∑ s ∈ Finset.range t, state f s j) := by
  induction t with
  | zero => simp [Gates.run, ok.lit, state]
  | succ t ih =>
    obtain ⟨p,q⟩ := ih
    unfold Gates.run at p q
    constructor
    · intro j
      simp only [Gates.run, Function.iterate_succ_apply', advance, keep_apply,
        ok.add, p, ok.update, state]
    · intro j
      simp only [Gates.run, Function.iterate_succ_apply', advance, keep_apply,
        ok.add, p, q, Finset.sum_range_succ]

theorem sell (T : ℕ) (j : Fin (k + 1)) :
    read ((g.sell rule A v τ T).get j) =
      portfolio (step rule A (fun i => read (v i)) τ) T j := by
  rw [Gates.sell, keep_apply, ok.mul, ok.lit, (ok.run rule A v τ T).2, portfolio]

end Sound

end Gates

end Rati.LogicalInduction.QuoteDescent
