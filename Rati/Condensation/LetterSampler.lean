/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LetterRounding

/-!
# A finite table for every nearby admissible vector of moments

The empty moment must be one and impossible combinations must
have zero mass. No further feasibility assumptions on the grid
entries are needed.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open Consensus
open BitMoments (Small bits adjust)
variable {J D E : Type} [Fintype J] [Fintype D] [DecidableEq D] [Fintype E]
    {ρ : J → Law D} {n k r N t b : ℕ} {w : J → ℝ} {α : Law E}
    {v : Small k r → ℝ}

def empty (k r : ℕ) : Small k r := ⟨∅,by simp [SignedFilter.small]⟩

omit [Fintype D] in
theorem Frame.grid (F : Frame D n k) {x : ℝ} (h : Radix N b x)
    (a : Finset (Fin k)) (y) : Radix N b (x * F.test a y) := by
  rcases F.cases a y with e|e <;> rw [e]
  · rw [mul_zero]; exact .zero
  rw [mul_one]; exact h

structure Nearby (F : Frame D n k) (ρ : J → Law D) (w : J → ℝ)
    (N t b : ℕ) (v : Small k r → ℝ) : Prop where
  grid : ∀ i, Radix N b (v i)
  total : v (empty k r) = 1
  impossible : ∀ i, ¬ F.Legal i.val → v i = 0
  close : ∀ i, |v i - moment F ρ w i| ≤ tolerance N t

theorem Budget.sample (a : Budget ρ n k r N t) {F : Frame D n k} (g : Weights w)
    (h : 6 * t ≤ b) (p : α.IsUniform) (c : Fintype.card E = N ^ b)
    (e : Nearby F ρ w N t b v) :
    ∃ f : E → Fin n → D, ∀ i : Small k r, α.p.expect (fun y => F.test i.val (f y)) = v i := by
  obtain ⟨d,m,l,z⟩ := a.round F g h
  let u (i : Small k r) := v i -
    ((∑ s : Small k r, reserve N t * F.test i.val (F.decode (bits s.val))) +
    ∑ j, m j * F.test i.val (d.get j))
  have grid (i : Small k r) : Radix N b (u i) :=
    (e.grid i).sub ((Radix.sum fun _ _ => F.grid (reserve_grid a.base h) _ _).add
      (Radix.sum fun j _ => F.grid (l j).1 _ _))
  have zero (i : Small k r) (b : ¬ F.Legal i.val) : u i = 0 := by
    simp only [u,e.impossible i b,F.impossible b,mul_zero,sum_const_zero,add_zero,sub_zero]
  have pos (s : Small k r) : 0 ≤ reserve N t + adjust u s :=
    a.adjust_bound (fun i => (abs_sub_le _ _ _).trans (add_le_add (e.close i) (z i))) s
  let y : Small k r ⊕ d.Ω → ℝ := Sum.elim (fun s => reserve N t + adjust u s) m
  let out : Small k r ⊕ d.Ω → Fin n → D := Sum.elim (fun s => F.decode (bits s.val)) d.get
  have hit (i : Small k r) : ∑ j, y j * F.test i.val (out j) = v i := by
    simp only [Fintype.sum_sum_type,y,out,Sum.elim_inl,Sum.elim_inr,add_mul,sum_add_distrib]
    rw [Frame.adjust_identity zero]
    unfold u
    ring
  have total : ∑ i, y i = 1 := by
    have h := hit (empty k r)
    rw [e.total] at h
    simpa only [empty,F.empty,mul_one] using h
  have denom : HasDenominator (Fintype.card E) y := by
    rw [c]
    intro i
    have z : Radix N b (y i) ∧ 0 ≤ y i := by
      cases i with
      | inl s => exact ⟨(reserve_grid a.base h).add (adjust_grid grid s),pos s⟩
      | inr j => exact l j
    simpa only [Nat.cast_pow] using z.1.nat z.2
  obtain ⟨f,tbl⟩ := p.sample total denom
  refine ⟨out ∘ f,fun i => ?_⟩
  have x := α.group_on f univ (fun _ => mem_univ _) (fun j => F.test i.val (out j))
  rw [tbl,hit] at x
  exact x.symm

end Rati.Condensation.Law.Marginal.Table
