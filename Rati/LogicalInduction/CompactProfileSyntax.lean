/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfilePairs
import Rati.LogicalInduction.Features

/-!
# Interpolation using the original trading language

On binary price paths, a causal order on the current claim is a
finite function of bits. Polynomial interpolation compiles it into
an actual expressible feature of the right rank. The sequence of
formulas may require arbitrary advice and the size can be exponential.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier Universal.Effective
open Diagonal (discount mark orders)

namespace Syntax

abbrev Feature := ExpressibleFeature ℕ ℚ
abbrev Code := ExprStrategy ℕ ℚ

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {P Q : Path} {f g : Bits → Bits}
variable {a : Path → ℕ → ℚ} {H : ℕ → Feature}

theorem feature_reads (x : Feature) :
    Reads fun p : ℕ × ℕ → ℚ => x.eval (Function.curry p) := by
  induction x with
  | const c => exact Reads.const c
  | price d i => exact Reads.get (d, i)
  | add _ _ b c => exact (b.pair c).map fun z => z.1 + z.2
  | mul _ _ b c => exact (b.pair c).map fun z => z.1 * z.2
  | max _ _ b c => exact (b.pair c).map fun z => max z.1 z.2
  | safeInv _ b => exact b.map fun z => 1 / max 1 z

theorem local_orders (s : Code) : Local s.toTrader := by
  intro n
  change Reads fun p : ℕ × ℕ → ℚ => (s.day n).toPortfolio (Function.curry p)
  generalize s.day n = d
  obtain ⟨l⟩ := d
  induction l with
  | nil => exact Reads.const 0
  | cons x xs ih =>
    exact ((feature_reads x.2).pair ih).map fun z => Finsupp.single x.1 z.1 + z.2

/-- Evaluate each possible last bit using one fewer bit of history. -/
def interpolate : ℕ → (Bits → ℚ) → Feature
  | 0, t => .const (t fun _ => false)
  | k + 1, t =>
    let q : Feature := .price k k
    let b := interpolate k (fun u => t (Function.update u k false))
    let c := interpolate k (fun u => t (Function.update u k true))
    .add b (.mul q (c.sub b))

theorem rank (t : Bits → ℚ) (le : n ≤ m + 1) : (interpolate n t).rank ≤ m := by
  induction n generalizing t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have lower (v) := ih v (show k ≤ m + 1 by omega)
    simp only [interpolate, ExpressibleFeature.rank, ExpressibleFeature.rank_sub, max_le_iff]
    exact ⟨lower _, Nat.le_of_succ_le_succ le, lower _, lower _⟩

theorem interpolate_eq (t : Bits → ℚ) (agree : ∀ u v, Same n u v → t u = t v) (u : Bits) :
    (interpolate n t).eval (quote u) = t u := by
  induction n generalizing t with
  | zero => exact agree _ _ fun _ h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    have branch (b : Bool) : (interpolate k (fun v => t (Function.update v k b))).eval
        (quote u) = t (Function.update u k b) := by
      refine ih _ (fun v w eq => agree _ _ ?_)
      intro j lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | earlier
      · simp
      simp [Function.update_of_ne earlier.ne, eq _ earlier]
    have actual : t (Function.update u k (u k)) = t u := by simp
    simp only [interpolate, ExpressibleFeature.eval, ExpressibleFeature.eval_sub, branch]
    cases bit : u k <;> simp [quote, bit] at actual ⊢ <;> linarith only [actual]

def Legal (H : ℕ → Feature) := ∀ n, (H n).rank ≤ n

def code {H : ℕ → Feature} (legal : Legal H) : Code where
  day n := ⟨[(n, H n)]⟩
  causal n := max_le (legal n) (Nat.zero_le _)

theorem code_eq (legal : Legal H) (P : Path) :
    (code legal).toTrader P = orders (fun n => (H n).eval P) := by
  funext n
  simp [code, ExprStrategy.toTrader, DayStrategy.toPortfolio, orders]

def formula (a : Path → ℕ → ℚ) (n : ℕ) := interpolate (n+1) fun u => a (quote u) n

theorem legal (a : Path → ℕ → ℚ) : Legal (formula a) := fun _ => rank _ le_rfl

theorem exact_quote (causal : IsCausal (fun P => orders (a P))) (u : Bits) (n : ℕ) :
    (formula a n).eval (quote u) = a (quote u) n := by
  apply interpolate_eq
  intro v w same
  have eq : ∀ i ≤ n, quote v i = quote w i := by
    intro i le
    funext j
    simp only [quote, same i (Nat.lt_succ_of_le le)]
  simpa only [orders, Finsupp.single_eq_same] using
    congrArg (fun x : ℕ →₀ ℚ => x n) (causal _ _ _ eq)

theorem copy (causal : IsCausal (fun P => orders (a P))) (u : Bits) :
    (code (legal a)).toTrader (quote u) = orders (a (quote u)) := by
  rw [code_eq]
  exact congrArg orders (funext (exact_quote causal u))

end Syntax

end Rati.LogicalInduction.Compact.Profile
