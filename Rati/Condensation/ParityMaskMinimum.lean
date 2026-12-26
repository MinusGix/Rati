/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPadded

/-!
# A minimum over all finite independent private masks

Compactness of the padded tables gives an actual minimizer at every
flip probability. In particular, even a sequence of increasingly large
mask alphabets cannot approach the harmonic lower bound at fixed noise.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open TwoReader

/-- Optimize over the two mask laws as well as the slots and finite extension. -/
def optimum (n : Noise) := sInf (Padded.scores n)

theorem optimum_le {U V E : Type} [Fintype U] [Fintype V] [Fintype E] {n : Noise}
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a) :
    optimum n ≤ worst ρ (fun i => obs i ∘ proj) a := by
  obtain ⟨I,J,_,_,x,y,s,hi,hj,le⟩ := Axis.reduce_model push dec
  have mem : Axis.cost n x y s ∈ Padded.scores n :=
    (Padded.mem_scores n).mpr ⟨I,J,inferInstance,inferInstance,x,y,s,hi,hj,rfl⟩
  exact (csInf_le (Padded.compact_scores n).bddBelow mem).trans le

variable (n : Noise)

/-- Independent masks of at most three values each, raw private records and
at most sixteen shared values realize the optimum, with no hidden randomness. -/
theorem optimum_attained :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (μ : Law U) (ν : Law V)
      (s : World U V → Fin 16), Fintype.card U ≤ 3 ∧ Fintype.card V ≤ 3 ∧
        Decodes obs (raw obs s) ∧ worst (law n μ ν) obs (raw obs s) = optimum n := by
  let x := Axis.ofMask (uniform Unit)
  let t := fun _ : (Bool × Unit) × (Bool × Unit) => (0 : Fin 16)
  have ne : (Padded.scores n).Nonempty :=
    ⟨_, (Padded.mem_scores n).mpr ⟨_,_,inferInstance,inferInstance,x,x,t,
      by simp [Fintype.card_prod],by simp [Fintype.card_prod],rfl⟩⟩
  have mem : optimum n ∈ Padded.scores n := (Padded.compact_scores n).sInf_mem ne
  obtain ⟨I,J,_,_,l,r,s,hi,hj,eq⟩ := (Padded.mem_scores n).mp mem
  obtain ⟨U,V,_,_,μ,ν,f,le,_,hu,hv⟩ := Axis.to_masks n l r s
  exact ⟨U,V,inferInstance,inferInstance,μ,ν,f,by omega,by omega,raw_decodes obs f,
    le_antisymm ((raw_worst _ _ _).trans_le (le.trans_eq eq))
      (optimum_le (law n μ ν).push_id (raw_decodes obs f))⟩

theorem optimum_bounds : harmonicBound n < optimum n ∧ optimum n ≤ n.target := by
  obtain ⟨U,V,_,_,μ,ν,_,_,_,dec,eq⟩ := optimum_attained n
  obtain ⟨_,_,dec',eq'⟩ := attainable n μ ν
  exact ⟨(harmonic_lt (law n μ ν).push_id dec).trans_eq eq,
    (optimum_le (law n μ ν).push_id dec').trans_eq eq'⟩

theorem helps_iff_optimum_lt : Helps n ↔ optimum n < n.target := by
  constructor
  · rintro ⟨U,V,E,_,_,_,μ,ν,ρ,proj,Y,a,push,dec,lt⟩
    exact (optimum_le push dec).trans_lt lt
  · intro lt
    obtain ⟨U,V,_,_,μ,ν,f,_,_,dec,eq⟩ := optimum_attained n
    exact ⟨U,V,World U V,inferInstance,inferInstance,inferInstance,μ,ν,law n μ ν,id,_,
      raw obs f,(law n μ ν).push_id,dec,eq.trans_lt lt⟩

/-- The threshold follows from the four-report bound proved in ParitySolution. -/
theorem optimum_eq_iff (bound : FourReportBound) :
    optimum n = n.target ↔ n.p ≤ Priority.star.p := by
  rw [← not_lt, ← sharp_iff.mp bound n, helps_iff_optimum_lt]
  exact ⟨fun eq => eq.not_lt, fun h => le_antisymm (optimum_bounds n).2 (not_lt.mp h)⟩

end Rati.Condensation.NoisyParity.Masks
