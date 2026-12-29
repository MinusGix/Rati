/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceLanguage

/-!
# Compiling a family without inspecting the whole parameter

Interpolate on the diagonal binary prices. An entire day's formula
depends only on finitely many external readings because its values
at the finitely many binary histories do. The reserve adjustment
preserves every order that cannot lose at an endpoint.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

namespace Language

open Profile.Syntax
open Diagonal (orders)
variable {C : Programs I}

def Current (T : Family I) :=
  ∀ u i P n, T u i P n = Finsupp.single n (T u i P n n)

def OnDiagonal (T : Family I) :=
  ∀ u i P Q n, (∀ j ≤ n, P j j = Q j j) → T u i P n = T u i Q n

def Free (T : Family I) :=
  ∀ u i v n, T u i (quote v) n n * (quote v n n - 1) ≤ 0 ∧
    T u i (quote v) n n * quote v n n ≤ 0

def quantity (T : Family I) (u : Bits) (i : I) (P : Path) (n : ℕ) := T u i P n n

def emit (T : Family I) : Programs I := fun u i => code (legal (quantity T u i))

def secure (T : Family I) : Programs I := fun u i => code (legal (quantity T u i)).protect

theorem interpolate_read (n) (a : Bits → Bits → ℚ) (see : ∀ v, Reads fun u => a u v) :
    Reads (fun u => interpolate n (a u)) := by
  induction n generalizing a with
  | zero => exact (see _).map ExpressibleFeature.const
  | succ k ih =>
    have branch (b : Bool) := ih (fun u v => a u (Function.update v k b)) (fun _ => see _)
    exact ((branch false).pair (branch true)).map fun p =>
      p.1.add ((ExpressibleFeature.price k k).mul (p.2.sub p.1))

theorem formula_read (h : Local T) (i : I) (n : ℕ) :
    Reads fun u => formula (quantity T u i) n := by
  apply interpolate_read (n+1) (fun u v => T u i (quote v) n n)
  exact fun v => (h.compose (f := id) (g := fun _ => quote v) Reads.get
    (fun _ _ => Reads.const _) i n).map fun x => x n

theorem emit_read (h : Local T) : Described (emit T) :=
  fun i n => (formula_read h i n).map fun f => DayStrategy.mk [(n, f)]

theorem secure_read (h : Local T) : Described (secure T) :=
  fun i n => (formula_read h i n).map fun f => DayStrategy.mk [(n, protect (fun _ => f) n)]

theorem secure_floor (T : Family I) : Funded (traders (secure T)) :=
  fun u i => Profile.Syntax.funded (legal (quantity T u i))

theorem interpolate_same (eq : ∀ j, P j j = Q j j) (n) (f : Bits → ℚ) :
    (interpolate n f).eval P = (interpolate n f).eval Q := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [interpolate, ExpressibleFeature.eval, ExpressibleFeature.eval_sub, eq, ih]

theorem clean (ok : Admits binary P) (n) : P n n = quote (tape P) n n := by
  rcases ok n n with h | h <;> simp [quote, tape, Profile.bit, h]

theorem endpoint_eq (diag : OnDiagonal T) (u : Bits) (i : I) (ok : Admits binary P) (n : ℕ) :
    (formula (quantity T u i) n).eval P = T u i P n n := by
  unfold formula
  rw [interpolate_same (clean ok)]
  calc
    _ = quantity T u i (quote (tape P)) n := by
      apply interpolate_eq
      intro v w same
      exact congrArg (fun z : ℕ →₀ ℚ => z n) (diag u i _ _ n fun j le => by
        simp only [quote, same j (Nat.lt_succ_of_le le)])
    _ = _ := by rw [quantity, ← diag u i P _ n (fun j _ => clean ok j)]

theorem emit_copy (small : Current T) (diag : OnDiagonal T)
    (u : Bits) (i : I) (ok : Admits binary P) :
    traders (emit T) u i P = T u i P := by
  unfold traders emit
  rw [code_eq]
  funext n
  simp only [orders, endpoint_eq diag u i ok]
  exact (small u i P n).symm

theorem secure_copy (small : Current T) (diag : OnDiagonal T) (free : Free T)
    (u : Bits) (i : I) (ok : Admits binary P) :
    traders (secure T) u i P = T u i P := by
  unfold traders secure
  rw [preserve]
  · exact emit_copy small diag u i ok
  intro n
  rw [endpoint_eq diag u i ok, diag u i P _ n (fun j _ => clean ok j), clean ok n]
  exact free u i _ _

end Language

end Existence

end Rati.LogicalInduction.Compact
