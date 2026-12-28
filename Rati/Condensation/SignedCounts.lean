/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PositiveMass
import Rati.Condensation.PositiveExtension

/-!
# One signed table for all requested letters

Normalize by changing a single coordinate. Mixing with the uniform
distribution on a fresh block keeps the conditional means and gives
strictly positive expectations at every possible empirical law.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Sampling
open Finset Function Rati.Learning

open Filter BitPoly
variable {E D : Type} [Fintype E] [Fintype D] {σ : Law E} {κ : Law D} {n r N : ℕ}
    {f : D → (Fin n → E) → ℤ}

structure Counts (σ : Law E) (κ : Law D) (r N : ℕ) (f : D → (Fin n → E) → ℤ) : Prop where
  total : ∀ w, ∑ d, f d w = (N : ℤ)
  mean : ∀ d, Realizes σ r (N * κ.p d) (f d)

theorem normalize (a : ∀ d, Signed σ r (κ.p d)) :
    ∃ (n : ℕ) (f : D → (Fin n → E) → ℤ), Counts σ κ r 1 f := by
  classical
  have y : ∀ᶠ m : ℕ in atTop, ∀ d, ∃ g : (Fin m → E) → ℤ, Realizes σ r (κ.p d) g :=
    eventually_all.mpr fun d => (a d).eventually
  obtain ⟨m,h⟩ := y.exists
  choose g e using h
  obtain ⟨b⟩ := κ.nonempty
  let v (w : Fin m → E) := 1 - ∑ d, g d w
  have z : Realizes σ r 0 v := by
    have u := (Realizes.const σ m r 1).sub
      (Realizes.sum (s := univ) (q := κ.p.prob) (f := g) (fun i _ => e i))
    simpa only [v,Int.cast_one,κ.p.sum_eq_one,sub_self] using u
  refine ⟨m,fun d w => g d w + if d = b then v w else 0,?_,?_⟩
  · intro w
    simp [sum_add_distrib,v]
  intro d
  by_cases u : d = b
  · simpa [u] using (e b).add z
  simpa [u] using e d

def combine (a : Factor σ r) (f : D → (Fin n → E) → ℤ) (d : D)
    (w : Fin (a.len + n) → E) :=
  (Fintype.card D : ℤ) * times a.coeff (f d) w +
    ((a.base : ℤ) - a.coeff (w ∘ firstBlock a.len n))

theorem Counts.combine (h : Counts σ κ r 1 f) (a : Factor σ r) :
    Counts σ κ r (Fintype.card D * a.base) (Sampling.combine a f) := by
  constructor
  · intro w
    simp only [Sampling.combine,times,sum_add_distrib,← mul_sum,h.total,sum_const,card_univ,
      nsmul_eq_mul,Nat.cast_one,Nat.cast_mul]
    ring
  intro d
  have e := (Realizes.const σ a.len r a.base).sub a.mean
  have z : Realizes σ r 0 (fun w : Fin (a.len + n) → E =>
      (a.base : ℤ) - a.coeff (w ∘ firstBlock a.len n)) := by
    simp only [Int.cast_natCast,sub_self] at e
    exact OrthogonalBelow.pad e n
  have t := ((a.mean.blocks (h.mean d)).scale (Fintype.card D)).add z
  simp only [Int.cast_natCast,Nat.cast_one,one_mul,add_zero,← mul_assoc] at t
  rw [Nat.cast_mul]
  exact t

theorem combine_value (a : Factor σ r) (f : D → (Fin n → E) → ℤ)
    (d : D) (p : E → ℝ) (s : p ∈ simplex E) :
    value p (combine a f d) =
      (a.base : ℝ) * mix (Fintype.card D * value p (f d)) (a.ratio p) := by
  have l : (a.base : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  unfold combine
  rw [value_add,value_scale,times_value,value_sub,value_const s,value_pad s]
  simp only [Factor.ratio,mix,Int.cast_natCast]
  field_simp

theorem Counts.positive (h : Counts σ κ r 1 f) (g : ∀ d, Positive σ (κ.p d)) :
    ∃ (m N : ℕ) (v : D → (Fin m → E) → ℤ), 0 < N ∧ Counts σ κ r N v ∧
      ∀ d, ∀ p ∈ simplex E, 0 < value p (v d) := by
  have := κ.nonempty
  have l : 0 < (Fintype.card D : ℝ) := by positivity
  obtain ⟨b,t⟩ := mix_simplex (σ := σ) r
    (fun d p => Fintype.card D * value p (f d))
    (fun d => continuous_const.mul (value_cts (f d)))
    (fun p s c d => mul_pos l ((g d).evaluate s c (by simpa using (h.mean d).mean)))
  refine ⟨_,_,_,Nat.mul_pos Fintype.card_pos b.pos,h.combine b,fun d p s => ?_⟩
  rw [combine_value _ _ _ p s]
  exact mul_pos (Nat.cast_pos.mpr b.pos) (t p s d)

end Rati.Condensation.Law.Marginal.Arithmetic.Sampling
