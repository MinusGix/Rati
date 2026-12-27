/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicBand
import Rati.Learning.TwoStateSeparation

/-!
# Decision gains at the actual noisy-parity prior

Both signals may be arbitrary attainable public observations.
The restriction to weighted agreement tests is exact at every
number of actions. Three actions always attain the optimum.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel

variable (n : Noise) {Y Z : Type} [Fintype Y] [Fintype Z]
  {K : Channel (Bool × Bool) Y ℝ} {L : Channel (Bool × Bool) Z ℝ}

/-- Gains at the source prior using the given actions and unit rewards. -/
def values (A : Type) [Fintype A] [Nonempty A]
    (K : Channel (Bool × Bool) Y ℝ) (L : Channel (Bool × Bool) Z ℝ) : Set ℝ :=
  {r | ∃ u : Bool × Bool → A → ℝ, UnitPayoff u ∧
    r = L.bayesValue (prior n) u - K.bayesValue (prior n) u}

theorem weighted_values (A : Type) [Fintype A] [Nonempty A] (r : ℝ) :
    r ∈ values n A K L ↔ ∃ u ∈ tests (A := A) {(prior n).prob},
      r = L.optimum u - K.optimum u := by
  constructor
  · rintro ⟨u,b,rfl⟩
    exact ⟨weighted (prior n) u,⟨_,mem_singleton _,fun x a =>
      ⟨mul_nonneg ((prior n).nonneg x) (b x a).1,
        mul_le_of_le_one_right ((prior n).nonneg x) (b x a).2⟩⟩,rfl⟩
  rintro ⟨v,⟨w,f,g⟩,rfl⟩
  obtain rfl : w = (prior n).prob := f
  obtain ⟨u,h,e⟩ := test_rows (prior n).nonneg g
  have a : weighted (prior n) u = v := funext fun x => funext (e x)
  exact ⟨u,fun x j => ⟨h.1 x j,h.2 x j⟩,by rw [bayesValue,bayesValue,a]⟩

theorem subset (A : Type) [Fintype A] [Nonempty A] :
    values n A K L ⊆ K.gains L (prior n).prob := by
  rintro _ ⟨u,h,rfl⟩
  exact (gains_iff _ _ _).mpr ⟨A,_,_,u,h,rfl⟩

variable [Nonempty Y] [Nonempty Z] (k : Available n K) (l : Available n L)
include k l

theorem values_iff (A : Type) [Fintype A] [Nonempty A] (r : ℝ) :
    r ∈ values n A K L ↔ ∃ v ∈ tests (A := A) (band n),
      r = (diagonal L).optimum v - (diagonal K).optimum v := by
  have e := Intermediate.actions pick (diagonal K) (diagonal L) A {(prior n).prob} r
  rw [restore n l,restore n k,← weighted_values] at e
  rw [e,← tests_band]

theorem gains_band :
    K.gains L (prior n).prob = (diagonal K).gainsOn (diagonal L) (band n) := by
  ext r
  rw [gains_iff,gainsOn,mem_iUnion₂]
  constructor
  · rintro ⟨A,i,j,u,b,rfl⟩
    obtain ⟨v,⟨w,f,g⟩,e⟩ := (values_iff n k l A _).mp ⟨u,b,rfl⟩
    exact ⟨w,f,by rw [e]; exact mem_gains _ _ g⟩
  rintro ⟨w,f,A,i,j,v,g,rfl⟩
  obtain ⟨u,b,e⟩ := (values_iff n k l A _).mpr ⟨v,⟨w,f,g⟩,rfl⟩
  exact ⟨A,i,j,u,b,e⟩

theorem mean_iff {ε : ℝ} :
    (∃ G, K.meanError L G (prior n).prob ≤ ε) ↔
      (diagonal K).SimulatesOn (diagonal L) (band n) ε := by
  rw [fixed_iff _ (prior n).nonneg,gains_band n k l]
  exact (gainsOn_iff (Band.convex _ _ _) (band_nonneg n)).symm

theorem three : ∃ r ∈ values n (Option Bool) K L, IsGreatest (K.gains L (prior n).prob) r := by
  obtain ⟨u,b,h⟩ := Intermediate.sharp_three pick (diagonal K) (diagonal L)
    (convex_singleton (prior n).prob) (by simpa using (prior n).nonneg)
    isCompact_singleton (singleton_nonempty _)
  rw [restore n k,restore n l] at h
  exact ⟨_,(weighted_values n (Option Bool) _).mpr ⟨u,b,rfl⟩,by simpa [gainsOn] using h⟩

theorem upper :
    (1 - n.p) * K.deficiency L ∈ upperBounds (K.gains L (prior n).prob) := by
  rw [gains_band n k l,uniform_diagonal n k l]
  obtain ⟨G,g⟩ := (best_simulation (diagonal K) (diagonal L)).1
  apply SimulatesOn.bound
  refine ⟨G,fun w f => (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (g i) (band_nonneg n w f i)).trans_eq ?_⟩
  rw [← Finset.sum_mul,Fintype.sum_bool,add_comm,f.2]

end Rati.Condensation.NoisyParity.Words.Public
