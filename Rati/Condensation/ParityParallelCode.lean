/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelRegion

/-!
# A finite space of separate encoders for fixed laws
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V}

/-- Each sender names its own cell. This is one fixed finite space of
codes even if the two original alphabets are unspecified. -/
abbrev Code (U V : Type) :=
  (Bool × U → Set (Bool × U)) × (Bool × V → Set (Bool × V))

def table (n : Noise) (μ : Law U) (ν : Law V) (c : Code U V) :=
  tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send c.1 c.2)

def price (n : Noise) (μ : Law U) (ν : Law V) (c : Code U V) := maxExcess (table n μ ν c)

theorem table_mem (n : Noise) (μ : Law U) (ν : Law V) (c : Code U V) :
    table n μ ν c ∈ available n μ ν := by
  let s := send c.1 c.2
  let ρ := law n μ ν
  refine ⟨_,inferInstance,ρ,id,_,raw obs s,ρ.push_id,raw_decodes obs s,
    separate_of (f := c.1) (g := c.2) (by simp [raw,s]),?_⟩
  exact (raw_excesses ρ obs s).trans (sharedCosts_eq ρ.push_id (f := s) (fun _ _ => Iff.rfl))

private def name {I A : Type} (f : I → A) (i : I) := {j | f j = f i}

private theorem names {I A : Type} (f : I → A) (i j : I) :
    name f i = name f j ↔ f i = f j := by
  constructor
  · intro e
    exact (show i ∈ name f j from e ▸ (show i ∈ name f i from rfl))
  intro e
  simp [name,e]

theorem code_le {z : ℝ × ℝ × ℝ} (h : z ∈ available n μ ν) :
    ∃ c : Code U V, table n μ ν c ≤ z := by
  obtain ⟨_,_,ρ,_,_,_,push,dec,⟨_,_,_,_,f,g,same⟩,rfl⟩ := h
  refine ⟨(name f,name g),?_⟩
  have a := sharedCosts_eq push (f := send (name f) (name g))
    (fun i j => (same i j).trans (by simp [send,names]))
  exact a.symm.trans_le (sharedCosts_le ρ dec)

/-- Strict improvement with the given laws and alphabet-free separate encoders. -/
def Beats (n : Noise) (μ : Law U) (ν : Law V) (t : ℝ) :=
  ∃ z ∈ available n μ ν, maxExcess z < t

theorem beats_iff {t : ℝ} : Beats n μ ν t ↔ ∃ c, price n μ ν c < t := by
  constructor
  · rintro ⟨z,h,lt⟩
    obtain ⟨c,b⟩ := code_le h
    exact ⟨c,(maxExcess_mono b).trans_lt lt⟩
  rintro ⟨c,h⟩
  exact ⟨_,table_mem n μ ν c,h⟩

theorem fixed_min (n : Noise) (μ : Law U) (ν : Law V) :
    ∃ c, IsLeast (maxExcess '' available n μ ν) (price n μ ν c) := by
  classical
  have ne : Nonempty (Code U V) := ⟨(fun _ => ∅,fun _ => ∅)⟩
  obtain ⟨c,_,p⟩ := Finset.univ.exists_min_image (price n μ ν) Finset.univ_nonempty
  refine ⟨c,⟨_,table_mem n μ ν c,rfl⟩,?_⟩
  rintro _ ⟨_,ok,rfl⟩
  obtain ⟨b,h⟩ := code_le ok
  exact (p b (Finset.mem_univ _)).trans (maxExcess_mono h)

end Rati.Condensation.NoisyParity.Masks.Parallel
