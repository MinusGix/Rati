/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicDecisions

/-!
# How much of the decision advantage can one binary task see?

The effective total weight cannot exceed the agreement mass,
and neither single weight can exceed one half. These three
constraints give the exact scale of a binary guess.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState Rati.Math

variable (n : Noise) {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]
  {K : Channel (Bool × Bool) Y ℝ} {L : Channel (Bool × Bool) Z ℝ}
  (k : Available n K) (l : Available n L)

theorem half_flip : (1 - n.p) * agreementFlip n.p = n.p / 2 := by
  have h : 0 < 1 - n.p := by linarith only [n.small]
  unfold agreementFlip
  field_simp

include k l

theorem binary_iff {ε : ℝ} :
    ε ∈ upperBounds (values n Bool K L) ↔
      ∀ w ∈ band n, Binary (diagonal K) (diagonal L) w ε := by
  constructor
  · intro h w g v b
    exact sub_le_iff_le_add'.mp (h ((values_iff n k l Bool _).mpr ⟨v,⟨w,g,b⟩,rfl⟩))
  intro h r f
  obtain ⟨v,⟨w,g,b⟩,rfl⟩ := (values_iff n k l Bool r).mp f
  exact sub_le_iff_le_add'.mpr (h w g v b)

theorem guess_mem {t a : ℝ} (v : t ∈ Icc 0 1) (p : 0 ≤ a) (q : a ≤ 1 - n.p)
    (x : a * t ≤ 1 / 2) (y : a * (1 - t) ≤ 1 / 2) :
    a * gap (diagonal K) (diagonal L) t ∈ values n Bool K L := by
  obtain ⟨w,b,e,f⟩ := band_fit n x y (by linarith only [q])
  let s := fun i : Bool => if i then a * t else a * (1 - t)
  refine (values_iff n k l Bool _).mpr ⟨guess s,⟨w,b,fun i j => ?_⟩,?_⟩
  · rw [guess]
    split
    · cases i
      · exact ⟨mul_nonneg p v.1,e⟩
      exact ⟨mul_nonneg p (sub_nonneg.mpr v.2),f⟩
    exact ⟨le_rfl,band_nonneg n _ b i⟩
  rw [TwoState.gain_guess,TwoState.gain_guess,add_sub_add_right_eq_sub,gap,curve,curve,mul_sub,
    ← gain_scale _ _ _ _ p,← gain_scale _ _ _ _ p]
  rfl

/-- A positive discrepancy is maximized at an interior prior. -/
theorem best_guess (p : 0 < K.deficiency L) :
    ∃ t ∈ Ioo (agreementFlip n.p) (1 - agreementFlip n.p),
      gap (diagonal K) (diagonal L) t = K.deficiency L := by
  obtain ⟨G,rfl⟩ := (attainable_iff_bit n _).mp k
  obtain ⟨H,rfl⟩ := (attainable_iff_bit n _).mp l
  rw [uniform_diagonal n k l,diagonal_readout,diagonal_readout,TwoState.exact] at p ⊢
  obtain ⟨y,e⟩ := finMax_exists (fun y =>
    gap (G.comp (common n)) (H.comp (common n)) (cut (G.comp (common n)) y))
  rw [e,lt_max_iff] at p
  have a := p.resolve_left (lt_irrefl _)
  rw [e,max_eq_right a.le]
  refine ⟨_,?_,rfl⟩
  by_contra s
  exact a.ne' (gap_outside G H (flip_range n) (by
    by_cases b : cut (G.comp (common n)) y ≤ agreementFlip n.p
    · exact Or.inl b
    exact Or.inr (le_of_not_gt fun r => s ⟨lt_of_not_ge b,r⟩)))

end Rati.Condensation.NoisyParity.Words.Public
