/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelDivisibility
import Rati.Condensation.ParityParallelAtomBounds

/-!
# The sharp noise threshold for recovering every mask comparison
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

open Rati.Condensation.Bracket

/-- Testing the entire budget region at this single noise decides
every comparison of finite private mask pairs at every noise. -/
def UniversalTest (n : Noise) : Prop :=
  ∀ {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
    {μ : Law U} {ν : Law V} {σ : Law W} {τ : Law Z},
      Reproduces n μ ν σ τ → ∀ m, Reproduces m μ ν σ τ

/-- A fair coin and a deterministic mask have identical separate
budget regions up to and including the last exposure. -/
theorem fair_hidden (n : Noise) :
    Reproduces n (uniform Bool) (uniform Bool) (uniform Unit) (uniform Unit) ↔
      n.p ≤ lastExposure.p := by
  rw [grid_order (uniform_grid _) (uniform_grid _) (uniform_grid _) (uniform_grid _),
    ← (not_lt (a := lastExposure.p)),last_test,not_lt]
  norm_num

/-- Up to three uniform outcomes per side have exactly the unmasked
minimax price at every noise. The entire budget region already
distinguishes two outcomes from one above the last exposure. -/
theorem small_minimum (n : Noise) (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (u : Fintype.card U ≤ 3) (v : Fintype.card V ≤ 3) :
    IsLeast (maxExcess '' available n (uniform U) (uniform V)) (plain n) := by
  have low : ∀ z ∈ available n (uniform U) (uniform V), plain n ≤ maxExcess z := by
    intro z hz
    by_contra! lt
    have h := (uniform_iff U V).mp ⟨n,z,hz,lt⟩
    omega
  have r : Reproduces n (uniform Unit) (uniform Unit) (uniform U) (uniform V) :=
    (grid_order (uniform_grid _) (uniform_grid _) (uniform_grid _) (uniform_grid _)).mpr
      (by simp)
  obtain ⟨a,ha,eq⟩ := (plain_minimum n (uniform Unit) (uniform Unit)).1
  obtain ⟨b,hb,le⟩ := r _ ha
  refine ⟨⟨b,hb,((maxExcess_mono le).trans_eq eq).antisymm (low _ hb)⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact low z hz

theorem universal_iff (n : Noise) : UniversalTest n ↔ lastExposure.p < n.p := by
  constructor
  · intro test
    by_contra! le
    have a := test ((fair_hidden n).mpr le) quarter
    exact (last_test.mpr quarter_test).not_ge ((fair_hidden quarter).mp a)
  intro hi _ _ _ _ _ _ _ _ _ _ _ _ h
  exact all_iff.mpr ((reproduce_iff (last_test.mp hi)).mp h)

def lastLo : ℚ := 0.198560673145404992
def lastHi : ℚ := 0.198560673145404995

private def a : Noise := ⟨lastLo,by norm_num [lastLo],by norm_num [lastLo]⟩
private def b : Noise := ⟨lastHi,by norm_num [lastHi],by norm_num [lastHi]⟩

theorem last_bracket : lastExposure.p ∈ Ioo (lastLo : ℝ) lastHi := by
  have t : (1/2 : ℚ) ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have u := (Trial.cost_estimates (n := a) (p := lastLo) rfl t t).2.1
  have v := (Trial.cost_estimates (n := b) (p := lastHi) rfl t t).2.1
  have low : binEntropy a.p < side a.p (1 / 2) := by
    have d := (binary_spec (Trial.noise_mem (n := a) (p := lastLo) rfl)).lt u (by decide +kernel)
    simpa only [a,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using d
  have high : side b.p (1 / 2) < binEntropy b.p := by
    have d := v.lt (binary_spec (Trial.noise_mem (n := b) (p := lastHi) rfl)) (by decide +kernel)
    simpa only [b,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using d
  refine ⟨?_,last_test.mpr high⟩
  have le : a.p ≤ lastExposure.p := le_of_not_gt fun gt => low.not_ge (last_test.mp gt).le
  exact le.lt_of_ne fun e => low.ne (by
    rw [e]
    exact (exposure_eq _).symm)

end Rati.Condensation.NoisyParity.Masks.Parallel
