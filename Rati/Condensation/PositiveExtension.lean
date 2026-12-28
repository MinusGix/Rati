/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DampingFactor

/-!
# Simultaneous positivity on the whole simplex

Damp towards a uniform law. Multiplying two factors preserves
positivity wherever either one worked. Compactness turns locally
successful choices into a single global one.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Sampling
open Finset Function Rati.Learning

open Filter Topology
variable {E D : Type} [Fintype E] [Finite D] {σ : Law E} {r : ℕ} {p : E → ℝ}

def mix (x t : ℝ) := x * t + (1-t)

theorem mix_mul {x a b : ℝ} (u : 0 < mix x a) (v : b ∈ Set.Icc (0 : ℝ) 1) :
    0 < mix x (a*b) := by
  have e : mix x (a*b) = mix x a * b + (1-b) := by unfold mix; ring
  rw [e]
  rcases v.1.eq_or_lt with h|h
  · simp [← h]
  exact add_pos_of_pos_of_nonneg (mul_pos u h) (sub_nonneg.mpr v.2)

theorem mix_point (r : ℕ) (s : p ∈ simplex E) (F : D → (E → ℝ) → ℝ)
    (h : Compatible σ p → ∀ d, 0 < F d p) :
    ∃ b : Factor σ r, ∀ d, 0 < mix (F d p) (b.ratio p) := by
  by_cases c : Compatible σ p
  · exact ⟨.identity _ _,fun d => by simpa [mix,Factor.identity_ratio s] using h c d⟩
  obtain ⟨a,t⟩ := Factor.detect r s c
  have w : ∀ᶠ k : ℕ in atTop, ∀ d, 0 < mix (F d p) (a.ratio p ^ k) := by
    apply eventually_all.mpr
    intro d
    have l : Continuous (mix (F d p)) := by unfold mix; fun_prop
    exact ((l.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one
      (a.unit s).1 t)).eventually (lt_mem_nhds (by simp [mix]))
  obtain ⟨k,z⟩ := w.exists
  obtain ⟨b,u⟩ := a.power s k
  exact ⟨b,by rw [u]; exact z⟩

theorem mix_simplex (r : ℕ) (F : D → (E → ℝ) → ℝ) (c : ∀ d, Continuous (F d))
    (h : ∀ p ∈ simplex E, Compatible σ p → ∀ d, 0 < F d p) :
    ∃ b : Factor σ r, ∀ p ∈ simplex E, ∀ d, 0 < mix (F d p) (b.ratio p) := by
  let Good (S : Set (E → ℝ)) :=
    ∃ b : Factor σ r, ∀ q ∈ S, q ∈ simplex E → ∀ d, 0 < mix (F d q) (b.ratio q)
  suffices Good (simplex E) by
    obtain ⟨a,u⟩ := this
    exact ⟨a,fun q s => u q s s⟩
  refine (compact_simplex E).induction_on (p := Good) ⟨.identity _ _,by simp⟩
    (fun _ _ a ⟨b,u⟩ => ⟨b,fun q t => u q (a t)⟩) ?_ ?_
  · rintro _ _ ⟨a,u⟩ ⟨b,v⟩
    refine ⟨a.mul b,fun q k s d => ?_⟩
    rw [Factor.mul_ratio]
    rcases k with k|k
    · exact mix_mul (u q k s d) (b.unit s)
    rw [mul_comm]
    exact mix_mul (v q k s d) (a.unit s)
  intro q s
  obtain ⟨b,l⟩ := mix_point r s F (h q s)
  have w : ∀ᶠ y in 𝓝 q, ∀ d, 0 < mix (F d y) (b.ratio y) := by
    refine eventually_all.mpr fun d => ?_
    have a : Continuous (fun y => mix (F d y) (b.ratio y)) :=
      ((c d).mul b.cont).add (continuous_const.sub b.cont)
    exact (a.tendsto q).eventually (lt_mem_nhds (l d))
  exact ⟨_,mem_nhdsWithin_of_mem_nhds w,b,fun _ k _ => k⟩

end Rati.Condensation.Law.Marginal.Arithmetic.Sampling
