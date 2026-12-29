/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontierApproxBlock

/-!
# A Boolean language with arbitrarily accurate product replication

A fixed precision parameter d gives one countable language. Use a new block
of 9d claims at each stage. Every pair of claims is eventually selected as
parents, including claims introduced to encode earlier conjunctions.
All permitted worlds satisfy every approximation simultaneously.
-/

namespace Rati.LogicalInduction.BooleanFrontier

namespace Approx

abbrev Atom (d : ℕ) := ℕ × Slot d
abbrev Seeds (d : ℕ) := ℕ → Seed d
abbrev Policy (d : ℕ) := Option (Atom d → Bool)
abbrev World (d : ℕ) := Policy d × Seeds d

variable {d : ℕ} [NeZero d]

/-- Each pair recurs arbitrarily late. Early references to a future
claim read the initial zero, which has no effect on the guarantee. -/
def parents (n : ℕ) : Atom d × Atom d :=
  (Encodable.decode (Nat.unpair n).1).getD default

theorem later (a b : Atom d) (t : ℕ) : ∃ n ≥ t, parents n = (a, b) := by
  refine ⟨Nat.pair (Encodable.encode (a, b)) t, Nat.right_le_pair .., ?_⟩
  simp [parents]

def input (v : Atom d → Bool) (n : ℕ) : Bool :=
  decide (v (parents n).1 = v (parents n).2)

/-- Only the new block is written. Previous blocks remain unchanged. -/
def stage (w : World d) : ℕ → Atom d → Bool
  | 0, _ => false
  | n + 1, a =>
    let prev := stage w n
    if a.1 = n then
      output (w.1.map (fun f => f a)) a.2 (w.2 n) (input prev n)
    else prev a

def truth (w : World d) (a : Atom d) : Bool := stage w (a.1 + 1) a

def eval (w : World d) (a : Atom d) : ℚ := bit (truth w a)

theorem boolean (w : World d) (a : Atom d) : eval w a = 0 ∨ eval w a = 1 := by
  unfold eval bit
  split <;> simp

theorem frozen (w : World d) (a : Atom d) {n : ℕ} (hn : a.1 + 1 ≤ n) :
    stage w n a = truth w a := by
  induction hn with
  | refl => rfl
  | @step n h ih => simp only [stage, ne_of_lt (show a.1 < n from h), ↓reduceIte, ih]

theorem fresh (w : World d) (n : ℕ) (k : Slot d) :
    truth w (n, k) =
      output (w.1.map (fun f => f (n, k))) k (w.2 n) (input (stage w n) n) := by
  simp only [truth, stage, ↓reduceIte]

/-- For bits x,y the product is (x+y+[x=y]−1)/2. Replicating equality
halves the error on the product. The stock weights are nonnegative and
sum to 11/2 independently of d, with a cash holding of −5/2. -/
noncomputable def basket (a b : Atom d) (n : ℕ) : Gamble (Atom d) ℚ :=
  (1 / 2 : ℚ) • (((0, Finsupp.single a 1) + (0, Finsupp.single b 1) + (-5, 0) :
    Gamble (Atom d) ℚ) + (d : ℚ)⁻¹ •
      ∑ k : Slot d, ((0, Finsupp.single (n, k) 1) : Gamble (Atom d) ℚ))

omit [NeZero d] in
theorem basket_value (a b : Atom d) (n : ℕ) (p : Atom d → ℚ) :
    value (basket a b n) p = 1 / 2 * (p a + p b + -5 + (d : ℚ)⁻¹ * ∑ k, p (n, k)) := by
  simp only [basket, value_add, value_cash, value_scale, value_sum]
  simp [value]

theorem product_error (a b : Atom d) :
    ∃ n, ∀ w : World d,
      |value (basket a b n) (eval w) - eval w a * eval w b| ≤ 1 / (2 * d : ℚ) := by
  obtain ⟨n, large, pair⟩ := later a b (max (a.1 + 1) (b.1 + 1))
  refine ⟨n, fun w => ?_⟩
  have product : bit (input (stage w n) n) =
      1 - eval w a - eval w b + 2 * eval w a * eval w b := by
    simp only [input, pair, frozen w a ((le_max_left ..).trans large),
      frozen w b ((le_max_right ..).trans large), eval]
    cases truth w a <;> cases truth w b <;> decide +kernel
  have err := total_error (fun k => w.1.map (fun f => f (n, k))) (w.2 n)
    (input (stage w n) n)
  have sum : ∑ k, eval w (n, k) =
      ∑ k, bit (output (w.1.map (fun f => f (n, k))) k (w.2 n) (input (stage w n) n)) := by
    simp only [eval, fresh]
  rw [product, ← sum] at err
  have pos : 0 < (d : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have eq : value (basket a b n) (eval w) - eval w a * eval w b =
      ((∑ k, eval w (n, k)) - d *
        (4 + (1 - eval w a - eval w b + 2 * eval w a * eval w b))) / (2 * d) := by
    rw [basket_value]
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 * d)]
  exact div_le_div_of_nonneg_right err (by positivity)

theorem products : ApproxProducts (Set.range (eval (d := d))) (1 / (2 * d : ℚ)) := by
  intro a b
  obtain ⟨n, err⟩ := product_error a b
  exact ⟨basket a b n, by rintro _ ⟨w, rfl⟩; exact err w⟩

/-- Fixing the override slot in all blocks leaves an arbitrary independent
bit in each block. In particular, the profile set is infinite. -/
theorem infinite (d : ℕ) [NeZero d] : (Set.range (eval (d := d))).Infinite := by
  let k : Slot d := default
  let w := fun n : ℕ => ((some (fun a => decide (a.1 = n)), fun _ => (0, k)) : World d)
  have label (n i) : eval (w n) (i, k) = if i = n then 1 else 0 := by
    simp [eval, fresh, output, w, bit]
  have inj : Function.Injective (fun n => eval (w n)) := by
    intro i j eq
    have h : eval (w i) (i, k) = eval (w j) (i, k) := congrFun eq (i, k)
    by_contra ne
    simp [label, ne] at h
  exact (Set.infinite_range_of_injective inj).mono (by rintro _ ⟨i, rfl⟩; exact ⟨w i, rfl⟩)

end Approx
end Rati.LogicalInduction.BooleanFrontier
