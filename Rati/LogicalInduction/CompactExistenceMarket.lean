/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceUpper
import Rati.LogicalInduction.CompactProfilePrices

/-!
# Upper bound on the existence problem for rational markets

One binary sequence parametrizes the traders. Every order must
read only finitely many parameter bits and quote cells at each
input. A second sequence of natural numbers codes all quote cells.
The menu of prices can differ at each cell and may be infinite.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

abbrev Input := ℕ → Bool × ℚ
abbrev Family (I : Type*) := Bits → I → Strategy
abbrev Prices := ℕ → ℕ → Set ℚ

def parameter (x : Input) : Bits := fun i => (x i).1
def market (x : Input) : Path := fun i j => (x (Nat.pair i j)).2

def merge (u : Bits) (P : Path) : Input := fun i => (u i, P i.unpair.1 i.unpair.2)

def Local {I : Type*} (T : Family I) :=
  ∀ i n, Reads fun x : Input => T (parameter x) i (market x) n

def Admits (D : Prices) (P : Path) := ∀ n j, P n j ∈ D n j

def region {I : Type*} (T : Family I) (D : Prices) : Set Bits :=
  {u | ∃ P, Admits D P ∧ Protects bits bitPayoff (T u) P}

def rational : Prices := fun _ _ => {q | 0 ≤ q ∧ q ≤ 1}
def binary : Prices := fun _ _ => {q | q = 0 ∨ q = 1}

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}

theorem parameter_merge (u : Bits) (P : Path) : parameter (merge u P) = u := rfl

theorem market_merge (u : Bits) (P : Path) : market (merge u P) = P := by
  funext i j
  simp [market, merge]

theorem param_reads (i) : Reads fun x => parameter x i := (Reads.get i).map Prod.fst

theorem price_reads (i j) : Reads fun x => market x i j :=
  (Reads.get (Nat.pair i j)).map Prod.snd

theorem Local.compose {α : Type*} {f : (ℕ → α) → Bits} {g : (ℕ → α) → Path}
    (locality : Local T) (bits : ∀ i, Reads fun x => f x i)
    (prices : ∀ i j, Reads fun x => g x i j) (i : I) (n : ℕ) :
    Reads fun x => T (f x) i (g x) n := by
  have read (j) : Reads fun x => merge (f x) (g x) j :=
    (bits j).pair (prices j.unpair.1 j.unpair.2)
  have h := (locality i n).comp (u := fun x => merge (f x) (g x)) read
  simp only [parameter_merge, market_merge] at h
  exact h

theorem Local.fixed (h : Local T) (u : Bits) : LocalOrders (T u) := by
  intro i n
  have all (j) : Reads fun x : ℕ × ℕ → ℚ => merge u (Function.curry x) j :=
    (Reads.const _).pair (Reads.get _)
  have ok := (h i n).comp (u := fun x => merge u (Function.curry x)) all
  simp only [parameter_merge, market_merge] at ok
  exact ok

abbrev Raw := ℕ → Bool × ℕ

def data (x : Raw) : Bits := fun i => (x i).1
def priceAt (t : Bool × ℕ) : ℚ := (Encodable.decode t.2).getD 0
def quotes (x : Raw) : Path := fun i j => priceAt (x (Nat.pair i j))

theorem data_reads (i) : Reads fun x => data x i := (Reads.get i).map Prod.fst

theorem quotes_read (i j) : Reads fun x => quotes x i j :=
  (Reads.get (Nat.pair i j)).map priceAt

theorem chart (u : Bits) (P : Path) : ∃ a, quotes (pack u a) = P := by
  refine ⟨fun i => Encodable.encode (P i.unpair.1 i.unpair.2), ?_⟩
  funext i j
  simp [quotes, priceAt, pack]

theorem menus (D : Prices) : Closed {x | Admits D (quotes x)} := by
  let A (z : ℕ × ℕ) := {x | quotes x z.1 z.2 ∈ D z.1 z.2}
  have eq : {x | Admits D (quotes x)} = {x | ∀ z, x ∈ A z} :=
    Set.ext fun _ => ⟨fun h z => h _ _, fun h i j => h (i, j)⟩
  rw [eq]
  exact Closed.all fun z => closed_of_reads (quotes_read z.1 z.2) (fun q => q ∈ D z.1 z.2)

theorem fixed_prices [Countable I] (locality : Local T) :
    Borel {x | Protects bits bitPayoff (T (data x)) (quotes x)} := by
  let L := records (fun _ : I => fun _ : Raw => bits) (fun _ => bitPayoff)
    (fun _ => quotes) (fun i x => T (data x) i (quotes x))
  have read : Pointwise L :=
    (records_daily (fun _ => quotes_read) (locality.compose data_reads quotes_read)
      (fun _ n => Reads.const (bits.atDay n))).pointwise
  have eq : {x | Protects bits bitPayoff (T (data x)) (quotes x)} =
      {x | Safe L x} := Set.ext fun _ => protects_iff
  rw [eq]
  exact safe_borel read

theorem upper [Countable I] (locality : Local T) (D : Prices) :
    Analytic (region T D) := by
  let V := {x | Admits D (quotes x)} ∩
    {x | Protects bits bitPayoff (T (data x)) (quotes x)}
  have good : Borel V := (Borel.basic (menus D)).and (fixed_prices locality)
  have eq : region T D = projected V := by
    ext u
    constructor
    · rintro ⟨P, hp, ok⟩
      obtain ⟨a, same⟩ := chart u P
      refine ⟨a, ?_⟩
      change Admits D (quotes (pack u a)) ∧ Protects bits bitPayoff (T u) (quotes (pack u a))
      rw [same]
      exact ⟨hp, ok⟩
    rintro ⟨a, hp, ok⟩
    exact ⟨_, hp, ok⟩
  rw [eq]
  exact good.both.1.project

end Existence

end Rati.LogicalInduction.Compact
