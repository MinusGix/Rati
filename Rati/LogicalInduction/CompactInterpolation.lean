/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Features
import Rati.LogicalInduction.CompactReads

/-!
# A finite grid makes every local causal quantity expressible

With a finite menu at every cell, pointwise finite observation
gives a uniform finite set of cells. Discard future
cells by causality and interpolate over the remaining menus. The
claim type is arbitrary. With a supplied finite read set, only
the menus on that set need to be finite.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Interpolation

abbrev Board (Φ : Type*) := ℕ × Φ → ℚ
abbrev Grid (Φ : Type*) := ℕ × Φ → Set ℚ

variable {Φ : Type*} {D : Grid Φ} {n : ℕ} {s : Finset (ℕ × Φ)} {c : ℕ × Φ}
  {f g : Board Φ → ℚ} {x : Board Φ}

def Fits (D : Grid Φ) (x : Board Φ) := ∀ c, x c ∈ D c

def Depends (D : Grid Φ) (s : Finset (ℕ × Φ)) (f : Board Φ → ℚ) :=
  ∀ x y, Fits D x → Fits D y → (∀ c ∈ s, x c = y c) → f x = f y

def Express (D : Grid Φ) (n : ℕ) (f : Board Φ → ℚ) :=
  ∃ H : ExpressibleFeature Φ ℚ, H.rank ≤ n ∧ ∀ x, Fits D x → H.eval (Function.curry x) = f x

theorem Express.const (q : ℚ) : Express D n (fun _ => q) :=
  ⟨.const q, Nat.zero_le _, fun _ _ => rfl⟩

theorem Express.add (a : Express D n f) (b : Express D n g) :
    Express D n (fun x => f x + g x) := by
  obtain ⟨H, rank, h⟩ := a
  obtain ⟨G, bound, ok⟩ := b
  exact ⟨.add H G, max_le rank bound, fun x yes => congrArg₂ (· + ·) (h x yes) (ok x yes)⟩

theorem Express.mul (a : Express D n f) (b : Express D n g) :
    Express D n (fun x => f x * g x) := by
  obtain ⟨H, rank, h⟩ := a
  obtain ⟨G, bound, ok⟩ := b
  exact ⟨.mul H G, max_le rank bound, fun x yes => congrArg₂ (· * ·) (h x yes) (ok x yes)⟩

theorem Express.congr (a : Express D n f) (h : ∀ x, Fits D x → f x = g x) :
    Express D n g := by
  obtain ⟨H, rank, ok⟩ := a
  exact ⟨H, rank, fun x yes => (ok _ yes).trans (h x yes)⟩

theorem Express.sum {u : Finset ℚ} {a : ℚ → Board Φ → ℚ}
    (h : ∀ q ∈ u, Express D n (a q)) :
    Express D n (fun x => ∑ q ∈ u, a q x) := by
  induction u using Finset.induction_on with
  | empty => simpa using (Express.const (D := D) (n := n) 0)
  | @insert q u fresh ih =>
    simp only [sum_insert fresh]
    exact (h q (mem_insert_self ..)).add (ih fun p hp => h p (mem_insert_of_mem hp))

theorem Express.prod {u : Finset ℚ} {a : ℚ → Board Φ → ℚ}
    (h : ∀ q ∈ u, Express D n (a q)) :
    Express D n (fun x => ∏ q ∈ u, a q x) := by
  induction u using Finset.induction_on with
  | empty => simpa using (Express.const (D := D) (n := n) 1)
  | @insert q u fresh ih =>
    simp only [prod_insert fresh]
    exact (h q (mem_insert_self ..)).mul (ih fun p hp => h p (mem_insert_of_mem hp))

/-- Lagrange basis at a single price. -/
theorem point (time : c.1 ≤ n) (small : (D c).Finite) (q : ℚ) :
    Express D n (fun x => if x c = q then 1 else 0) := by
  let L (r : ℚ) (x : Board Φ) := (x c - r) * (q - r)⁻¹
  have test (r) : Express D n (L r) := by
    have part : Express D n (fun x => x c - r) :=
      ⟨(ExpressibleFeature.price c.1 c.2).sub (.const r), by
        simp [ExpressibleFeature.rank_sub, ExpressibleFeature.rank, time],
        fun _ _ => ExpressibleFeature.eval_sub ..⟩
    exact part.mul (.const _)
  apply (Express.prod (a := L) (u := small.toFinset.erase q) (fun r _ => test r)).congr
  intro x yes
  by_cases eq : x c = q
  · rw [ite_eq_left eq]
    exact prod_eq_one fun r hr => by
      unfold L
      rw [eq]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (mem_erase.mp hr).1.symm)
  rw [ite_eq_right eq]
  exact prod_eq_zero (mem_erase.mpr ⟨eq, small.mem_toFinset.mpr (yes c)⟩) (by simp [L])

theorem interpolate (time : ∀ c ∈ s, c.1 ≤ n) (thin : ∀ c ∈ s, (D c).Finite)
    (locality : Depends D s f) :
    Express D n f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    by_cases existsBoard : ∃ x, Fits D x
    · obtain ⟨x, yes⟩ := existsBoard
      exact (Express.const (f x)).congr fun y ok => locality x y yes ok (by simp)
    exact (Express.const 0).congr fun y ok => (existsBoard ⟨y, ok⟩).elim
  | @insert c s fresh ih =>
    let G (q : ℚ) (x : Board Φ) := f (Function.update x c q)
    have fits {q} (ok : q ∈ D c) {x} (yes : Fits D x) : Fits D (Function.update x c q) := by
      intro z
      by_cases eq : z = c
      · simpa [eq] using ok
      rw [Function.update_of_ne eq]
      exact yes z
    have branch (q) (ok : q ∈ D c) : Express D n (G q) := by
      refine ih (fun z m => time z (mem_insert_of_mem m))
        (fun z m => thin z (mem_insert_of_mem m)) ?_
      intro x y hx hy eq
      refine locality _ _ (fits ok hx) (fits ok hy) fun z hz => ?_
      rcases mem_insert.mp hz with rfl | mem
      · simp
      have ne : z ≠ c := fun same => fresh (same ▸ mem)
      simp only [Function.update_of_ne ne, eq z mem]
    let part (q : ℚ) (x : Board Φ) := (if x c = q then 1 else 0) * G q x
    have small := thin c (mem_insert_self ..)
    have combine (q) (ok : q ∈ small.toFinset) : Express D n (part q) :=
      (point (time _ (mem_insert_self ..)) small q).mul (branch q (small.mem_toFinset.mp ok))
    apply (Express.sum combine).congr
    intro x yes
    rw [sum_eq_single_of_mem (x c) (small.mem_toFinset.mpr (yes c))]
    · simp [part, G]
    intro r _ ne
    simp [part, ne.symm]

theorem finite_rule (read : Reads f)
    (early : ∀ x y : Board Φ, (∀ c, c.1 ≤ n → x c = y c) → f x = f y)
    (thin : ∀ c, (D c).Finite) : Express D n f := by
  obtain ⟨s, see⟩ := read.uniform (fun c => (thin c).toFinset)
  refine interpolate (s := s.filter fun c => c.1 ≤ n) (fun _ h => (mem_filter.mp h).2)
    (fun c _ => thin c) ?_
  intro x y yes _ eq
  let z (c : ℕ × Φ) := if c.1 ≤ n then y c else x c
  refine (see x (fun c => (thin c).mem_toFinset.mpr (yes c)) z ?_).trans
    (early z y fun _ le => ite_eq_left le)
  intro c hc
  unfold z
  split
  next le => exact eq c (mem_filter.mpr ⟨hc, le⟩)
  rfl

end Interpolation

end Rati.LogicalInduction.Compact
