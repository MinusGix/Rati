/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordScores

/-!
# Real specializations of the ring of source masses

A probability vector respects the relations of the source iff
every integer score of mean zero still has mean zero. The forward
map evaluates a score. For the converse we may choose its length
and coefficients arbitrarily.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Sampling
open Finset Function Rati.Learning

variable {E : Type} [Fintype E] {σ : Law E} {p : E → ℝ} {m n : ℕ}

def Compatible (σ : Law E) (p : E → ℝ) :=
  ∀ {n : ℕ} (f : (Fin n → E) → ℤ), value σ.p f = 0 → value p f = 0

theorem Compatible.unique (h : Compatible σ p) (s : p ∈ simplex E)
    {f : (Fin m → E) → ℤ} {g : (Fin n → E) → ℤ} (a : value σ.p f = value σ.p g) :
    value p f = value p g := by
  wlog l : m ≤ n generalizing m n f g
  · exact (this a.symm (le_of_not_ge l)).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  let F (w) := f (w ∘ BitPoly.firstBlock m k)
  have u : value σ.p (fun w => F w - g w) = 0 := by
    rw [value_sub,value_pad (source_mem σ),a,sub_self]
  have b := h _ u
  rwa [value_sub,value_pad s,sub_eq_zero] at b

theorem Compatible.hom (h : Compatible σ p) (s : p ∈ simplex E) :
    ∃ φ : sourceRing σ →+* ℝ, ∀ (x : sourceRing σ) {n : ℕ} (f : (Fin n → E) → ℤ),
      value σ.p f = x.val → φ x = value p f := by
  have u (x : sourceRing σ) : ∃ n : ℕ, ∃ f : (Fin n → E) → ℤ, value σ.p f = x.val := by
    obtain ⟨n,f,a,_⟩ := score x.property
    exact ⟨n,f,a⟩
  choose k f t using u
  let g (x : sourceRing σ) := value p (f x)
  have w (x : sourceRing σ) {n : ℕ} (v : (Fin n → E) → ℤ) (e : value σ.p v = x.val) :
      g x = value p v := h.unique s ((t x).trans e.symm)
  have c (x : ℤ) : g x = x := by
    have a : value σ.p (fun _ : Fin 0 → E => x) = ((x : sourceRing σ) : ℝ) := by
      rw [value_const (source_mem σ),Subring.coe_intCast]
    exact (w _ _ a).trans (value_const s x)
  refine ⟨{ toFun := g
            map_zero' := by simpa using c 0
            map_one' := by simpa using c 1
            map_mul' := ?_
            map_add' := ?_ },w⟩
  · intro x y
    unfold g
    rw [← value_blocks]
    exact w _ _ (by rw [value_blocks,t,t]; rfl)
  · intro x y
    obtain ⟨n,a,b⟩ := Filter.Eventually.exists ((score x.property).pad.and (score y.property).pad)
    obtain ⟨v,e,_⟩ := a
    obtain ⟨u,d,_⟩ := b
    have e' : value σ.p v = x.val := e
    have d' : value σ.p u = y.val := d
    rw [w x v e',w y u d',← value_add]
    exact w _ _ (by rw [value_add,e',d']; rfl)

open Classical in
theorem value_letter (p : E → ℝ) (e : E) :
    value p (fun w : Fin 1 → E => if w 0 = e then 1 else 0) = p e := by
  rw [value,sum_eq_single (fun _ => e)]
  · simp
  · intro w _ a
    have b : w 0 ≠ e := fun l => a (funext fun i => (congrArg w (Subsingleton.elim i 0)).trans l)
    simp [b]
  simp

open Classical in
theorem Compatible.factors (h : Compatible σ p) (s : p ∈ simplex E) :
    ∃ φ : sourceRing σ →+* ℝ, ∀ e, φ (weight σ e) = p e := by
  obtain ⟨φ,a⟩ := h.hom s
  exact ⟨φ,fun e => (a (weight σ e) _ (value_letter σ.p e)).trans (value_letter p e)⟩

end Rati.Condensation.Law.Marginal.Arithmetic.Sampling
