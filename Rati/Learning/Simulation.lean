/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.RandomRules
import Rati.Learning.Minimax

/-!
# Uniform simulation error bounds the cost of every decision
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math

variable {Θ Y Z A R : Type*} [Fintype Y] [Fintype Z] [Fintype A]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A single simulator with total variation error at most ε in
every state. The state is unavailable to the simulator. -/
def Simulates (K : Channel Θ Y R) (L : Channel Θ Z R) (ε : R) :=
  ∃ G : Channel Y Z R, ∀ θ, tvDist (L θ) ((G.comp K) θ) ≤ ε

variable {K : Channel Θ Y R} {L : Channel Θ Z R} {ε : R}

theorem simulates_zero : K.Simulates L 0 ↔ K.BlackwellDominates L := by
  constructor
  · rintro ⟨G,h⟩
    refine ⟨G,?_⟩
    ext θ z
    have t := h θ
    rw [tvDist] at t
    have k := nonpos_of_mul_nonpos_right t (by norm_num : (0 : R) < 1 / 2)
    have b := Finset.single_le_sum (f := fun i => |L θ i - G.comp K θ i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp (b.trans k))).symm
  rintro ⟨G,rfl⟩
  exact ⟨G,fun _ => (tvDist_self _).le⟩

variable [Fintype Θ] [Nonempty A]

/-- Sum of row ranges. With payoffs in [0,1] weighted by any
prior this is at most one. -/
def spread (u : Θ → A → R) : R := ∑ θ, (finMax (u θ) - finMin (u θ))

/-- Every fixed decision after L has a deterministic counterpart
after K with at most the simulation penalty in total payoff. -/
theorem Simulates.transfer (h : K.Simulates L ε) (u : Θ → A → R) (d : Z → A) :
    ∃ a, L.payoff u d ≤ K.payoff u a + ε * spread u := by
  obtain ⟨G,t⟩ := h
  let v : Θ → Z → R := fun θ z => u θ (d z)
  obtain ⟨a,b⟩ := deterministic G K v
  refine ⟨d ∘ a,le_trans ?_ (add_le_add_left b _)⟩
  change L.score v ≤ (G.comp K).score v + ε * spread u
  rw [← sub_le_iff_le_add',score,score,spread,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => ?_
  have z := abs_expect_sub_le_tvDist_of_bounds (L θ) (G.comp K θ) (v θ)
    (fun j => finMin_le (u θ) (d j)) (fun j => le_finMax (u θ) (d j))
  rw [mul_comm ε]
  exact (le_abs_self _).trans (z.trans (mul_le_mul_of_nonneg_left (t θ)
    (sub_nonneg.mpr (finMin_le_finMax (u θ)))))

end Rati.Learning.Channel
