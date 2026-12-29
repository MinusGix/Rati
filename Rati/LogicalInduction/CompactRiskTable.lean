/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRisk
import Rati.LogicalInduction.CompactSelection

/-!
# Keeping all finite price tests compatible

Finite sets of constraints admit schedules of dated worlds sharing
one fee budget. For a given cell and precision, retain a representative
that covers that cell. For any finite set of requested accuracies there
is then a single schedule that agrees to all those accuracies.
No limiting world or real-valued price vector is needed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

open Load (Schedule)
open GradedClaims (bin rounded rounded_error)
open Filter

variable {a : ℕ → ℚ} {j : Φ} {k : ℕ}

def tailMenus (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (m n : ℕ) (j : Φ) : Set ℚ :=
  {p | m ≤ n → Open W eval (n, j) → p ∈ D n j}

def width (z : Schedule W) (eval : World → Φ → ℚ) (n : ℕ) (j : Φ) :=
  (z.book n).sum n (fun w => 1 - eval w j) / 2

structure Table (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (c : ℚ) (a : ℕ → ℚ) where
  row : Finset (ℕ × Φ) → Schedule W
  fee : ∀ S n, (row S).fee n ≤ a n
  small : ∀ S n, ((row S).book n).mass n ≤ c / 2
  cell : ℕ → (ℕ × Φ) → Finset (ℕ × Φ)
  room : ∀ n i, Band.Window (D n i.2) (width (row (cell n i)) eval n i.2) c
  agree : ∀ T : Finset (ℕ × ℕ × Φ), ∃ S, ∀ ni ∈ T,
    let n := ni.1
    let i := ni.2
    let u := (row (cell n i)).book n
    let v := (row S).book n
    |v.mass n - u.mass n| + |v.valueAt eval n i.2 - u.valueAt eval n i.2| ≤ 1 / ((i.1 : ℚ) + 1)

private def precision (k : ℕ) := 4 * (k + 1)

private theorem difference {x y : ℚ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (eq : bin (precision k) x = bin (precision k) y) :
    |x - y| ≤ 2 / (4 * ((k : ℚ) + 1)) := by
  have pos : 0 < (precision k : ℚ) := by unfold precision; positivity
  have same : rounded (precision k) x = rounded (precision k) y := by rw [rounded, rounded, eq]
  have first := rounded_error pos hx
  rw [same] at first
  have last := rounded_error pos hy
  rw [abs_sub_comm] at last
  apply (abs_sub_le x (rounded (precision k) y) y).trans
  refine (add_le_add first last).trans ?_
  rw [← add_div, show (1 : ℚ) + 1 = 2 by norm_num]
  have denom : (precision k : ℚ) = 4 * ((k : ℚ) + 1) := by unfold precision; push_cast; rfl
  rw [denom]

private def codes (eval : World → Φ → ℚ) (n : ℕ) (i : ℕ × Φ) (z : Schedule W) :=
  (bin (precision i.1) ((z.book n).mass n),
    bin (precision i.1) ((z.book n).valueAt eval n i.2))

theorem Covered.table (given : Covered W eval D c m a) (h : Cube W eval) (le : c ≤ 1) :
    Nonempty (Table W eval (tailMenus W eval D m) c a) := by
  classical
  choose row fee small room using given
  let u := Ultrafilter.of (atTop : Filter (Finset (ℕ × Φ)))
  have chooseCell (n : ℕ) (i : ℕ × Φ) : ∃ F, (n, i.2) ∈ F ∧
      ∀ᶠ S in u, codes eval n i (row S) = codes eval n i (row F) := by
    obtain ⟨q, _, fixed⟩ := settle (u := u) (f := fun S => codes eval n i (row S))
      (s := univ) (Eventually.of_forall fun _ => mem_univ _)
    have large : ∀ᶠ S : Finset (ℕ × Φ) in u, {(n, i.2)} ≤ S :=
      (eventually_ge_atTop ({(n, i.2)} : Finset (ℕ × Φ))).filter_mono (Ultrafilter.of_le _)
    obtain ⟨F, inc, eq⟩ := (large.and fixed).exists
    exact ⟨F, inc (mem_singleton_self _), fixed.mono fun _ h => h.trans eq.symm⟩
  choose cell fits approximate using chooseCell
  refine ⟨⟨row, fee, small, cell, fun n i l r lo gap hi => ?_, fun T => ?_⟩⟩
  · by_cases eligible : m ≤ n ∧ Open W eval (n, i.2)
    · obtain ⟨p, ok, left, right⟩ :=
        room _ _ (fits n i) eligible.1 eligible.2 l r lo gap hi
      exact ⟨p, fun _ _ => ok, left, right⟩
    obtain ⟨d, left, right⟩ := exists_between gap
    exact ⟨1 - d, fun late live => (eligible ⟨late, live⟩).elim, by simpa, by simpa⟩
  have all : ∀ᶠ S in u, ∀ ni ∈ T, codes eval ni.1 ni.2 (row S) =
      codes eval ni.1 ni.2 (row (cell ni.1 ni.2)) :=
    (eventually_all_finset T).mpr fun ni _ => approximate _ _
  obtain ⟨S, joint⟩ := all.exists
  refine ⟨S, ?_⟩
  rintro ⟨n, k, j⟩ mem
  have nn (F) : 0 ≤ ((row F).book n).mass n ∧ ((row F).book n).mass n ≤ 1 :=
    ⟨Load.Mixture.mass_nn .., (small F n).trans (by linarith)⟩
  have unit (F) : 0 ≤ ((row F).book n).valueAt eval n j ∧
      ((row F).book n).valueAt eval n j ≤ 1 := by
    obtain ⟨l, r⟩ := ((row F).book n).value_bounds h.unit n j
    exact ⟨l, r.trans (nn F).2⟩
  have eq := joint _ mem
  refine (add_le_add (difference (k := k) (nn _) (nn _) (congrArg Prod.fst eq))
    (difference (k := k) (unit _) (unit _) (congrArg Prod.snd eq))).trans ?_
  apply le_of_eq
  rw [← add_div, div_mul_eq_div_div]
  norm_num

end Risk

end Rati.LogicalInduction.Compact
