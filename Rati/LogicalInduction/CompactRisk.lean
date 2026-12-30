/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandWindow
import Rati.LogicalInduction.EffectiveLoadExistence

/-!
# A packing test for prices of dependent claims

A position is indexed by trading date and claim. Its possible
loss from face value is tested against one world at a time,
including every earlier purchase that can still lose there.
The test counts only discounts immediately below missing intervals.
The list of claims, and even the list quoted today, may be infinite.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

def Known (W : WorldStream World) (eval : World → Φ → ℚ) (i : ℕ × Φ) :=
  ∀ w ∈ W.atDay i.1, eval w i.2 = 1

def Open (W : WorldStream World) (eval : World → Φ → ℚ) (i : ℕ × Φ) :=
  ¬ Known W eval i

/-- Each claim approaches face value uniformly over the remaining
worlds. There is no uniformity across claims and no prescribed rate. -/
def Fades (W : WorldStream World) (eval : World → Φ → ℚ) :=
  ∀ j, ∀ ε : ℚ, 0 < ε → ∃ n, ∀ w ∈ W.atDay n, 1 - eval w j ≤ ε

theorem fades_of_final (done : ∀ j, ∃ n, ∀ w ∈ W.atDay n, eval w j = 1) :
    Fades W eval := by
  intro j ε pos
  obtain ⟨n, eq⟩ := done j
  exact ⟨n, fun w hw => by simpa [eq w hw] using pos.le⟩

/-- Every finite set of claims can simultaneously come as close
to face value as requested in some world still live today. -/
def Face (W : WorldStream World) (eval : World → Φ → ℚ) :=
  ∀ n, ∀ S : Finset Φ, ∀ ε : ℚ, 0 < ε →
    ∃ w ∈ W.atDay n, ∀ j ∈ S, 1 - eval w j ≤ ε

theorem Fades.face (fade : Fades W eval) (live : ∀ n, (W.atDay n).Nonempty) :
    Face W eval := by
  intro n S ε pos
  choose date small using fun j => fade j ε pos
  obtain ⟨w, hw⟩ := live (max n (S.sup date))
  exact ⟨w, W.anti (le_max_left ..) hw, fun j hj => small j w
    (W.anti ((le_sup (f := date) hj).trans (le_max_right ..)) hw)⟩

/-- Hypotheses of the positive argument once the tail costs
are small. The face need not be the unique possible limit. -/
structure Cube (W : WorldStream World) (eval : World → Φ → ℚ) : Prop where
  unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1
  near : Face W eval

theorem Cube.live (h : Cube W eval) (n) : (W.atDay n).Nonempty := by
  obtain ⟨w, hw, _⟩ := h.near n ∅ 1 one_pos
  exact ⟨w, hw⟩

theorem Cube.cases (_h : Cube W eval) (i : ℕ × Φ) :
    Known W eval i ∨ Open W eval i := Classical.em _

structure Model (W : WorldStream World) (eval : World → Φ → ℚ) : Prop where
  unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1
  live : ∀ n, (W.atDay n).Nonempty
  fades : Fades W eval

theorem Model.cube (h : Model W eval) : Cube W eval :=
  ⟨h.unit, h.fades.face h.live⟩

/-- These bounds suffice for the obstruction, even if the quoted
claims can remain uncertain forever. -/
structure Limits (W : WorldStream World) (eval : World → Φ → ℚ) : Prop where
  top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1
  bound : ∀ j, ∃ K, ∀ w ∈ W.atDay 0, 1 - eval w j ≤ K
  live : ∀ n, (W.atDay n).Nonempty

structure Ceiling (W : WorldStream World) (eval : World → Φ → ℚ) : Prop
    extends Limits W eval where
  fades : Fades W eval

theorem Model.ceiling (h : Model W eval) : Ceiling W eval where
  top w hw j := (h.unit w hw j).2
  bound j := ⟨1, fun w hw => sub_le_self _ (h.unit w hw j).1⟩
  live := h.live
  fades := h.fades

def loss (eval : World → Φ → ℚ) (n : ℕ) (w : World) (i : ℕ × Φ) : ℚ :=
  if i.1 ≤ n then 1 - eval w i.2 else 0

def Feasible (W : WorldStream World) (eval : World → Φ → ℚ)
    (S : Finset (ℕ × Φ)) (x : ℕ × Φ → ℚ) :=
  (∀ i ∈ S, 0 ≤ x i) ∧
    ∀ n, ∀ w ∈ W.atDay n, ∑ i ∈ S, x i * loss eval n w i ≤ 1

def Hole (A : Set ℚ) (c l : ℚ) :=
  ∃ r, 0 < l ∧ l < r ∧ r < c ∧ ∀ p ∈ A, l < 1 - p → r ≤ 1 - p

def Position (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (c : ℚ) (m : ℕ) (S : Finset (ℕ × Φ)) (x d : ℕ × Φ → ℚ) :=
  Feasible W eval S x ∧
    ∀ i ∈ S, m ≤ i.1 ∧ Open W eval i ∧ Hole (D i.1 i.2) c (d i)

def Cap (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (c : ℚ) (m : ℕ) (B : ℚ) :=
  ∀ S x d, Position W eval D c m S x d → ∑ i ∈ S, x i * d i ≤ B

/-- At a purchase, the gap must lie within a common fraction of
some loss still possible on that day. The witness can vary per cell.
To test aggregate risk, all purchases are marked in the same world. -/
def RelativePosition (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (c : ℚ) (m : ℕ) (S : Finset (ℕ × Φ)) (x d : ℕ × Φ → ℚ) :=
  Feasible W eval S x ∧ ∀ i ∈ S, m ≤ i.1 ∧
    ∃ w ∈ W.atDay i.1, Hole (D i.1 i.2) (c * (1 - eval w i.2)) (d i)

def RelativeCap (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (c : ℚ) (m : ℕ) (B : ℚ) :=
  ∀ S x d, RelativePosition W eval D c m S x d → ∑ i ∈ S, x i * d i ≤ B

def Affordable (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ m B, RelativeCap W eval D c m B

def Cheap (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ ε : ℚ, 0 < ε → ∃ m, Cap W eval D c m ε

def Precise (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  ∃ m, ∀ n ≥ m, ∀ j, Known W eval (n, j) →
    ∀ ε : ℚ, 0 < ε → ∃ p ∈ D n j, |1 - p| ≤ ε

def Viable (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  (∀ n j, (D n j).Nonempty) ∧ Precise W eval D ∧ Cheap W eval D

def Admissible (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  (∀ n j, (D n j).Nonempty) ∧ Precise W eval D ∧ Affordable W eval D

def Fits (D : ℕ → Φ → Set ℚ) (P : Market Φ ℚ) := ∀ n j, P n j ∈ D n j

def Backed (W : WorldStream World) (eval : World → Φ → ℚ) (q : ExprStrategy Φ ℚ) :=
  ∀ (P : Market Φ ℚ) n, ∀ w ∈ W.atDay n, -1 ≤ worldProfit P eval (q.toTrader P) w n

def Forces (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (q : ExprStrategy Φ ℚ) :=
  ∀ B : ℚ, ∃ N : ℕ, ∀ P : Market Φ ℚ, Fits D P →
    ∃ n < N, ∃ w ∈ W.atDay n, B < worldProfit P eval (q.toTrader P) w n

/-- A common payment schedule. Each finite set of cells may have
its own sequence of mixtures, subject to the same bound on fees. -/
def Covered (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (c : ℚ) (m : ℕ) (a : ℕ → ℚ) :=
  ∀ S : Finset (ℕ × Φ), ∃ z : Load.Schedule W,
    (∀ n, z.fee n ≤ a n) ∧ (∀ n, (z.book n).mass n ≤ c / 2) ∧
    ∀ i ∈ S, m ≤ i.1 → Open W eval i →
      Band.Window (D i.1 i.2) ((z.book i.1).sum i.1 (fun w => 1 - eval w i.2) / 2) c

end Risk

end Rati.LogicalInduction.Compact
