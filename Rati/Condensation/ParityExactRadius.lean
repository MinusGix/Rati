/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityExactMasks

/-!
# Attaining the optimal simulation radius on both sides

The allowed price is slightly above the limiting rate. Both errors
can be set at the limiting radius itself for every large block.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment Filter Channel

variable (n : Noise) {D : Type} [Fintype D] [Nonempty D]
    (K : Channel (Bool × Bool) D ℝ) {a : ℝ}

/-- The approximating experiment has the original target alphabet.
Every small subword realizes independent copies of this one channel. -/
theorem closest_exact :
    ∃ L : Channel (Bool × Bool) D ℝ, ExactAt (square n) read L (binaryRate n.p) ∧
      ∀ i, tvDist (K i) (L i) ≤ (bitChannel n).deficiency K := by
  obtain ⟨G,h⟩ := (best_simulation (bitChannel n) K).1
  refine ⟨_,exact_of_bit n (G.comp (bitChannel n)) ⟨G,rfl⟩,fun i => ?_⟩
  exact h i

theorem exact_radius :
    (bitChannel n).deficiency K ≤ a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      Code (square n) read K k (binaryRate n.p + ε) a a := by
  classical
  constructor
  · intro m ε e
    obtain ⟨L,h,d⟩ := closest_exact n K
    have s : K.Simulates L a := ⟨Channel.id,fun i => by
      rw [id_comp,tvDist_symm]
      exact (d i).trans m⟩
    have t : L.Simulates K a := ⟨Channel.id,fun i => by
      rw [id_comp]
      exact (d i).trans m⟩
    filter_upwards [h.fixed e (le_refl 1)] with k c i
    obtain ⟨F,S,j,m,ν,z,g,u,l,f,b⟩ := c.sampled le_rfl
    exact ⟨F,S,j,m,ν,z,g,u,l,by simpa only [zero_add] using f.trans t,
      by simpa only [add_zero] using s.trans b⟩
  intro c
  rw [← simulates_iff_deficiency,← region_iff_bit]
  apply of_approx
  intro ε e
  obtain ⟨k,f,h⟩ := ((eventually_gt_atTop 0).and (c _ e)).exists
  have : NeZero k := ⟨f.ne'⟩
  exact (Code.region h).mono le_rfl (le_add_of_nonneg_right e.le)

theorem exact_masked_radius {U V : ℕ → Type} [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    (α : ∀ k, Law (U k)) (β : ∀ k, Law (V k)) :
    (bitChannel n).deficiency K ≤ a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      CodeOn (((square n).iid k).prod_fst ((α k).prod (β k))) (masked (words k read)) K
        (binaryRate n.p + ε) a a := by
  constructor
  · intro b ε e
    filter_upwards [(exact_radius n K).mp b _ e] with k c i
    exact Code.refine c _ (fun _ _ _ h => congrArg Prod.fst h) (info_masked _ _ _ _).le
  intro c
  rw [← simulates_iff_deficiency,← region_iff_bit]
  apply of_approx
  intro ε e
  obtain ⟨k,f,h⟩ := ((eventually_gt_atTop 0).and (c _ e)).exists
  have : NeZero k := ⟨f.ne'⟩
  exact (CodeOn.region (x := read) h (fun _ _ _ g => congrArg Prod.fst g)
    (info_masked _ _ _ _).le (masked_gain _ _ _ _)).mono le_rfl (le_add_of_nonneg_right e.le)

end Rati.Condensation.NoisyParity.Words
