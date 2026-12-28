/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchReserve

/-!
# The same mask works at every real noise

Rounding the two true marks down gives a sharper existence bound.
It only needs a grid extending to the larger mark at the peak.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

open EventGrid TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {x y : ℝ} {n : Noise} {N : ℕ}

/-- Use either the gate or the ordered flags on the supplied events. -/
theorem fixed_trial (n : Noise) (a : Weak.HasEvent μ x) (b : Weak.HasEvent ν y) :
    fixedValue n μ ν ≤ upperEnd n x y := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  refine le_min ((fixed_bounds n μ ν).2.trans (min_le_left _ _)) ?_
  exact (fixed_le (law n μ ν).push_id (raw_decodes obs (priority u v))).trans_eq
    (worst_eq n μ ν u v)

/-- Supply a smaller event at a cost of less than one step. -/
theorem take_below (h : 0 < N) {t : ℝ} (g : Initial μ N ⌊t * N⌋₊)
    (l : 0 ≤ x) (u : x ≤ t) :
    ∃ z ∈ Icc 0 x, Weak.HasEvent μ z ∧ x - z < mesh N := by
  let i := ⌊x * N⌋₊
  have a : 0 < (N:ℝ) := Nat.cast_pos.mpr h
  have e := g i (Nat.floor_mono (mul_le_mul_of_nonneg_right u a.le))
  refine ⟨i / (N:ℝ),⟨by positivity,(div_le_iff₀ a).mpr (Nat.floor_le (mul_nonneg l a.le))⟩,e,?_⟩
  rw [mesh,sub_lt_iff_lt_add', ← add_div,lt_div_iff₀ a]
  exact Nat.lt_floor_add_one _

/-- Real-mark bound with a common preselected law. -/
theorem grid_loss (h : 0 < N) (g : Initial μ N ⌊star.r * N⌋₊) (n : Noise) :
    fixedValue n μ μ - optimum n < 0.6 * mesh N := by
  obtain ⟨a,b⟩ := maxima n
  obtain ⟨u,hx,x,dx⟩ := take_below h g (first_mem n).1
    (a.trans (by linarith only [star.hq.2,star.hr.1]))
  obtain ⟨v,hy,y,dy⟩ := take_below h g (other_mem n).1 b
  have l : Below n u v := ⟨hx,hy⟩
  linarith only [dx,dy,(fixed_trial n x y).trans l.loss]

/-- Uniform in the noise. The laws need not vary with it. -/
theorem common (h : 0 < N) :
    ∃ (A : Type) (_ : Fintype A) (α : Law A), α.H id < reserveCost star.r ∧
      (∀ k : ℕ, ⌊star.r * N⌋₊ < 2^k → Fintype.card A ≤ k+1) ∧ Serves α N ∧
      ∀ n : Noise, fixedValue n α α - optimum n < 0.6 * mesh N := by
  have ht : star.r ∈ Ioc (0 : ℝ) (1/2) :=
    ⟨by linarith only [star.hr.1],by linarith only [star.hr.2]⟩
  obtain ⟨A,_,α,g,s,k⟩ := Initial.build h ht
  exact ⟨A,inferInstance,α,k,s,reaches h le_rfl g,grid_loss h g⟩

theorem uniform_loss (n : Noise) (N : ℕ) [NeZero N] :
    fixedValue n (uniform (Fin N)) (uniform (Fin N)) - optimum n < 0.6 * mesh N := by
  have g : EventGrid (uniform (Fin N)) N := by simpa using uniform_grid (Fin N)
  refine grid_loss g.1 (fun i l => g.covers i (l.trans ?_)) n
  have h : star.r ≤ 1 := by linarith only [star.hr.2]
  exact (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg N) h)).trans_eq
    (Nat.floor_natCast _)

end Rati.Condensation.NoisyParity.Masks.Priority.Search
