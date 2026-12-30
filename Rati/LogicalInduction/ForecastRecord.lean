/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastRouting

/-!
# Isolated submarkets and selected histories

An isolated expert receives the sequence of past bits bearing its label.
It cannot read the global date, the gaps between its observations or the
bits assigned to other concepts. The router sees the full past. Its
selection is causal, and replaying its earlier decisions is charged.
-/

namespace Rati.LogicalInduction.Forecast.Routing

open BitCost

def record (s : Router) (i : ℕ) (w : Word) : Word :=
  (List.range w.length).flatMap fun j =>
    if s (w.take j) = i then [read w j] else []

def isolate (s : Router) (i : ℕ) (f : Rule) : Rule :=
  focus s i (fun w => f (record s i w))

def Isolated (s : Router) (i : ℕ) (x : Path) : Prop :=
  ∀ f : Rule, Fast f → Proper f → ¬ Wins (capital coin (isolate s i f)) x

/-- The selected histories consist of precisely the prefixes of y.
This rules out starvation. -/
def Extracts (s : Router) (i : ℕ) (x y : Path) : Prop :=
  Set.range (fun n => record s i (past x n)) = Set.range (past y)

variable {s : Router} {i : ℕ} {x y : Path} {f : Rule}

theorem fast_record (hs : Fast s) (i : ℕ) : Fast (record s i) := by
  have h : Fast (fun z : Word × ℕ =>
      if s (z.1.take z.2) = i then [read z.1 z.2] else []) :=
    Fast.ite (P := fun z : Word × ℕ => s (z.1.take z.2) = i)
      ((hs.comp (Fast.fst.take Fast.snd)).eqNat (Fast.const i)) fast_read.single (Fast.const [])
  exact Fast.id.range.flatMap h

theorem fast_isolate (hs : Fast s) (i : ℕ) (hf : Fast f) : Fast (isolate s i f) :=
  fast_focus hs i (hf.comp (fast_record hs i))

theorem record_snoc (s : Router) (i : ℕ) (w : Word) (b : Bool) :
    record s i (w ++ [b]) = record s i w ++ if s w = i then [b] else [] := by
  unfold record
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, List.take_left, end_bit]
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  refine List.map_congr_left fun j hj => ?_
  have h := List.mem_range.mp hj
  simp only [List.take_append_of_le_length h.le, read, List.getElem?_append_left h]

theorem local_capital (s : Router) (i : ℕ) (f : Rule) (w : Word) :
    capital coin (isolate s i f) w = capital coin f (record s i w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    unfold isolate at *
    rw [record_snoc]
    by_cases h : s w = i
    · rw [active h, ite_eq_left h, capital_snoc, ih]
      rfl
    · rw [idle h, ite_eq_right h, List.append_nil, ih]

theorem Shared.isolated (h : Shared s i x) (hs : Fast s) : Isolated s i x :=
  fun _ hf good => h _ (hf.comp (fast_record hs i)) (fun _ => good _)

theorem Extracts.wins (h : Extracts s i x y) (f : Rule) :
    Wins (capital coin (isolate s i f)) x ↔ Wins (capital coin f) y := by
  constructor
  · intro win M
    obtain ⟨n, hn⟩ := win M
    rw [local_capital] at hn
    obtain ⟨k, eq⟩ := (show record s i (past x n) ∈ Set.range (past y) from
      h ▸ Set.mem_range_self (f := fun j => record s i (past x j)) n)
    exact ⟨k, by rwa [eq]⟩
  · intro win M
    obtain ⟨n, hn⟩ := win M
    have mem : past y n ∈ Set.range (fun j => record s i (past x j)) := by
      rw [show _ = _ from h]
      exact Set.mem_range_self _
    obtain ⟨k, eq⟩ := mem
    change record s i (past x k) = _ at eq
    exact ⟨k, by rwa [local_capital, eq]⟩

theorem Extracts.iff_safe (h : Extracts s i x y) : Isolated s i x ↔ Safe y := by
  rw [safe_iff_prediction]
  exact forall_congr' fun f => forall_congr' fun _ => forall_congr' fun _ =>
    not_congr (h.wins f)

theorem selected (h : Extracts s i x y) (hs : Fast s) (hx : Safe x) : Safe y :=
  h.iff_safe.mp ((shared_of_safe hs hx i).isolated hs)

end Rati.LogicalInduction.Forecast.Routing
