/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastCopies

/-!
# Replaying a learned library of partitions

A candidate has a causal router and an expert for each label. Only the
router sees other labels' observations. The family may have countably
many candidates and labels, with a common polynomial evaluation bound.
-/

namespace Rati.LogicalInduction.Forecast.Routing

open BitCost

def panel (s : Router) (E : ℕ → Rule) : Rule := fun w => E (s w) (record s (s w) w)

theorem proper_panel (s : Router) {E : ℕ → Rule} (h : ∀ i, Proper (E i)) :
    Proper (panel s E) := fun _ => h _ _

variable {S : ℕ → Router} {E : ℕ × ℕ → Rule}

theorem uniform_record (hs : Uniform S) :
    Uniform (fun i => fun w => record (S i) (S i w) w) := by
  have a : Fast (fun z : (ℕ × Word) × ℕ => S z.1.1 (z.1.2.take z.2)) :=
    hs.atInputs (Fast.fst.comp Fast.fst) ((Fast.snd.comp Fast.fst).take Fast.snd)
  have b : Fast (fun z : (ℕ × Word) × ℕ => S z.1.1 z.1.2) :=
    hs.atInputs (Fast.fst.comp Fast.fst) (Fast.snd.comp Fast.fst)
  have r : Fast (fun z : (ℕ × Word) × ℕ => read z.1.2 z.2) :=
    fast_read.comp ((Fast.snd.comp Fast.fst).pair Fast.snd)
  have h : Fast (fun z : (ℕ × Word) × ℕ =>
      if S z.1.1 (z.1.2.take z.2) = S z.1.1 z.1.2 then [read z.1.2 z.2] else []) :=
    Fast.ite (P := fun z : (ℕ × Word) × ℕ => S z.1.1 (z.1.2.take z.2) = S z.1.1 z.1.2)
      (a.eqNat b) r.single (Fast.const [])
  exact Fast.snd.range.flatMap h

theorem uniform_panel (hs : Uniform S) (he : Uniform E) :
    Uniform (fun k => panel (S k) (fun i => E (k,i))) :=
  he.atInputs (Fast.fst.pair hs) (uniform_record hs)

theorem fast_panel {s : Router} {e : ℕ → Rule} (hs : Fast s) (he : Uniform e) :
    Fast (panel s e) := by
  have u : Uniform (fun _ : ℕ => s) := hs.comp Fast.snd
  exact he.atInputs hs ((uniform_record u).atInputs (Fast.const 0) Fast.id)

/-- A label itself can convey information. The two experts ignore
even their local observations. -/
def choice (g : Word → Bool) : Router := fun w => if g w then 1 else 0

def constants (i : ℕ) : Rule := fun _ => if i = 1 then 1 else 0

theorem uniform_constants : Uniform constants :=
  Fast.ite (P := fun z : ℕ × Word => z.1 = 1)
    (Fast.fst.eqNat (Fast.const 1)) (Fast.const 1) (Fast.const 0)

theorem proper_constants (i : ℕ) : Proper (constants i) := fun _ => by
  by_cases h : i = 1 <;> simp [constants, h]

theorem fast_choice {g : Word → Bool} (hg : Fast g) : Fast (choice g) :=
  hg.choose (Fast.const 1) (Fast.const 0)

theorem choice_eq (g : Word → Bool) :
    panel (choice g) constants = fun w => bit (g w) := by
  funext w
  by_cases h : g w <;> simp [panel, choice, constants, bit, h]

/-- On the pairs example the extra bit in the label lets even constant
experts recover the entire gain of a shared observer. -/
def reveal (w : Word) : ℕ := if parity w = 1 then choice last w else 2

def static (i : ℕ) : Rule := if i = 2 then coin else constants i

theorem fast_reveal : Fast reveal :=
  Fast.ite (P := fun w => parity w = 1)
    (fast_parity.eqNat (Fast.const 1)) (fast_choice fast_last) (Fast.const 2)

theorem uniform_static : Uniform static := by
  have h : Uniform (fun i => fun w => if i = 2 then coin w else constants i w) :=
    Fast.ite (P := fun z : ℕ × Word => z.1 = 2)
      (Fast.fst.eqNat (Fast.const 2)) (fast_coin.comp Fast.snd) uniform_constants
  refine Fast.congr h fun z => ?_
  by_cases e : z.1 = 2 <;> simp [static, e]

theorem proper_static (i : ℕ) : Proper (static i) := by
  unfold static
  split
  · exact fun _ => by norm_num [coin]
  · exact proper_constants i

theorem reveal_eq : panel reveal static = focus parity 1 copy := by
  funext w
  by_cases h : parity w = 1 <;> by_cases b : last w <;>
    simp [panel, reveal, choice, static, constants, bit, focus, copy, coin, h, b]

theorem reveal_wins (x : Path) : Wins (capital coin (panel reveal static)) (duplicate x) := by
  rw [reveal_eq]
  exact copy_wins x

/-- The factorization holds for any prefix and any cover of just
the labels used on that prefix. -/
theorem panel_factor (s : Router) (E : ℕ → Rule) (w : Word) {C : Finset ℕ}
    (cover : ∀ j < w.length, s (w.take j) ∈ C) :
    capital coin (panel s E) w = ∏ i ∈ C, capital coin (E i) (record s i w) := by
  induction w using List.reverseRecOn with
  | nil => simp [record]
  | append_singleton w b ih =>
    have here := cover w.length (by simp)
    rw [List.take_left] at here
    have prior (j : ℕ) (hj : j < w.length) : s (w.take j) ∈ C := by
      simpa only [List.take_append_of_le_length hj.le] using cover j (by simp; omega)
    rw [capital_snoc, ih prior]
    rw [← Finset.mul_prod_erase _ _ here, ← Finset.mul_prod_erase _ _ here, mul_right_comm]
    congr 1
    · rw [record_snoc, ite_eq_left rfl, capital_snoc]
      rfl
    · exact Finset.prod_congr rfl fun i hi => by
        simp only [record_snoc, ite_eq_right (Finset.mem_erase.mp hi).1.symm, List.append_nil]

theorem decompose (s : Router) (e : ℕ → Rule) (i : ℕ) :
    focus s i (panel s e) = isolate s i (e i) := by
  funext w
  by_cases h : s w = i <;> simp [isolate, focus, panel, h]

/-- Some single local expert captures an unbounded gain whenever a
panel using only finitely many labels wins. -/
theorem winner {s : Router} {e : ℕ → Rule} {x : Path} {C : Finset ℕ}
    (cover : ∀ n, s (past x n) ∈ C) (good : ∀ i, Proper (e i))
    (win : Wins (capital coin (panel s e)) x) :
    ∃ i ∈ C, Wins (capital coin (isolate s i (e i))) x := by
  simpa only [decompose] using winning_label cover (proper_panel s good) win

theorem reveal_gap (x : Path) :
    ∃ i ∈ ({0, 1, 2} : Finset ℕ), ¬ Isolated reveal i (duplicate x) := by
  have cover (n : ℕ) : reveal (past (duplicate x) n) ∈ ({0, 1, 2} : Finset ℕ) := by
    unfold reveal choice
    split_ifs <;> simp
  obtain ⟨i, hi, h⟩ := winner cover proper_static (reveal_wins x)
  exact ⟨i, hi, fun safe =>
    safe (static i) (uniform_static.atInputs (Fast.const i) Fast.id) (proper_static i) h⟩

end Rati.LogicalInduction.Forecast.Routing
