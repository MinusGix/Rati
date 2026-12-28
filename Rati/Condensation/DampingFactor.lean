/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedBlocks
import Rati.Condensation.WeightRelations

/-!
# Damping outside the real specializations

A failed relation gives a factor in the unit interval which is
strictly smaller than one at the point in question. Powering the
relation on fresh blocks preserves any fixed inspection order.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Sampling
open Finset Function Rati.Learning

variable {E : Type} [Fintype E] {σ : Law E} {p : E → ℝ} {r : ℕ}

structure Factor (σ : Law E) (r : ℕ) where
  len : ℕ
  base : ℕ
  pos : 0 < base
  coeff : (Fin len → E) → ℤ
  mean : Realizes σ r base coeff
  bounds : ∀ p ∈ simplex E, value p coeff ∈ Set.Icc 0 (base : ℝ)

namespace Factor

def ratio (b : Factor σ r) (p : E → ℝ) := value p b.coeff / b.base

theorem cont (b : Factor σ r) : Continuous b.ratio :=
  (value_cts b.coeff).div_const _

theorem unit (b : Factor σ r) (s : p ∈ simplex E) : b.ratio p ∈ Set.Icc 0 1 := by
  have a : 0 < (b.base : ℝ) := Nat.cast_pos.mpr b.pos
  exact ⟨div_nonneg (b.bounds p s).1 a.le,(div_le_one a).mpr (b.bounds p s).2⟩

def identity (σ : Law E) (r : ℕ) : Factor σ r where
  len := 0
  base := 1
  pos := one_pos
  coeff := fun _ => 1
  mean := by simpa using Realizes.const σ 0 r 1
  bounds := fun _ s => by simp [value_const s]

theorem identity_ratio (s : p ∈ simplex E) : (identity σ r).ratio p = 1 := by
  simp [ratio,identity,value_const s]

def mul (a b : Factor σ r) : Factor σ r where
  len := a.len + b.len
  base := a.base * b.base
  pos := Nat.mul_pos a.pos b.pos
  coeff := times a.coeff b.coeff
  mean := by rw [Nat.cast_mul]; exact a.mean.blocks b.mean
  bounds := by
    intro p s
    obtain ⟨l,u⟩ := a.bounds p s
    obtain ⟨m,v⟩ := b.bounds p s
    rw [times_value,Nat.cast_mul]
    exact ⟨mul_nonneg l m,mul_le_mul u v m (Nat.cast_nonneg _)⟩

theorem mul_ratio (a b : Factor σ r) (p : E → ℝ) :
    (a.mul b).ratio p = a.ratio p * b.ratio p := by
  simp only [ratio,mul,times_value,Nat.cast_mul,div_mul_div_comm]

theorem power (a : Factor σ r) (s : p ∈ simplex E) (k : ℕ) :
    ∃ b : Factor σ r, b.ratio p = a.ratio p ^ k := by
  induction k with
  | zero => exact ⟨identity _ _,by rw [identity_ratio s,pow_zero]⟩
  | succ k ih =>
    obtain ⟨b,v⟩ := ih
    exact ⟨b.mul a,by rw [mul_ratio,v,pow_succ]⟩

theorem detect (r : ℕ) (s : p ∈ simplex E) (h : ¬ Compatible σ p) :
    ∃ a : Factor σ r, a.ratio p < 1 := by
  unfold Compatible at h
  push Not at h
  obtain ⟨_,f,v,w⟩ := h
  obtain ⟨n,u,z,d⟩ := vanish_power v ((r+1)*2)
  obtain ⟨C,t⟩ := (compact_simplex E).bddAbove_image (value_cts u).continuousOn
  obtain ⟨M,a⟩ := exists_nat_gt (max 0 C)
  have l : 0 < (M : ℝ) := (le_max_left _ _).trans_lt a
  let g := fun x => (M : ℤ) - u x
  have e (q) (k : q ∈ simplex E) : value q g = (M : ℝ) - (value q f ^ (r+1))^2 := by
    rw [value_sub,value_const k,d,pow_mul,Int.cast_natCast]
  have b : Realizes σ r M g := by
    unfold Realizes
    convert (z.mono (show r+1 ≤ (r+1)*2 by omega)).scale (-1) using 1
    funext x
    simp [g]
  have c (q) (k : q ∈ simplex E) : value q g ∈ Set.Icc 0 (M : ℝ) := by
    refine ⟨?_,by rw [e q k]; exact sub_le_self _ (sq_nonneg _)⟩
    rw [value_sub,value_const k,Int.cast_natCast]
    exact sub_nonneg.mpr ((t (Set.mem_image_of_mem (fun p => value p u) k)).trans
      ((le_max_right _ _).trans a.le))
  refine ⟨⟨n,M,Nat.cast_pos.mp l,g,b,c⟩,(div_lt_one l).mpr ?_⟩
  rw [e p s]
  exact sub_lt_self _ (sq_pos_of_ne_zero (pow_ne_zero _ w))

end Factor

end Rati.Condensation.Law.Marginal.Arithmetic.Sampling
