/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTableClass
import Rati.Condensation.ParityMaskMinimum

/-!
# Compact minima under local preprocessing
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Set Local TwoReader

namespace TableClass

variable (P : TableClass) (n : Noise) {I J S : Type} [Fintype I] [Fintype J]
  {z : ℝ × ℝ × ℝ}

/-- The minimum is over a compact family of four-by-four tables. -/
def value := sInf (P.scores n)

theorem small_table :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (x : Axis A) (y : Axis B)
      (s : A × B → Fin 16), Fintype.card A ≤ 4 ∧ Fintype.card B ≤ 4 ∧
      P.accepts s ∧ Axis.cost n x y s = P.value n :=
  (P.mem_scores n).mp ((P.compact_scores n).sInf_mem (P.nonempty n))

theorem table_lower (x : Axis I) (y : Axis J) {s : I × J → S} (h : P.accepts s) :
    P.value n ≤ Axis.cost n x y s := by
  obtain ⟨A,B,_,_,a,b,t,i,j,p,le⟩ := P.reduce n x y h
  exact (csInf_le (P.compact_scores n).bddBelow
    ((P.mem_scores n).mpr ⟨A,B,inferInstance,inferInstance,a,b,t,i,j,p,rfl⟩)).trans le

theorem lower (h : z ∈ P.protocol.attainable n) : P.value n ≤ maxExcess z := by
  obtain ⟨U,V,_,_,μ,ν,_,_,_,_,_,_,push,dec,⟨T,f,k,e⟩,rfl⟩ := h
  exact (P.table_lower n (Axis.ofMask μ) (Axis.ofMask ν) k).trans
    (maxExcess_mono (Protocol.table_le push dec e))

theorem sent {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V)
    {s : World U V → S} (h : P.accepts s) :
    sharedCosts (law n μ ν) obs s ∈ P.protocol.attainable n := by
  have e : sharedCosts (law n μ ν) obs s = tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) s :=
    sharedCosts_eq (law n μ ν).push_id (s := s) (f := s) (fun _ _ => Iff.rfl)
  rw [e]
  exact P.protocol.of_available (P.protocol.sent n μ ν s ⟨S,s,h,fun _ _ => Iff.rfl⟩)

/-- No matter how large the local inputs of the original protocol,
the price is attained with two independent masks of at most three
outcomes each, sixteen public labels and raw private records. -/
theorem attained :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (μ : Law U) (ν : Law V)
      (s : World U V → Fin 16), Fintype.card U ≤ 3 ∧ Fintype.card V ≤ 3 ∧ P.accepts s ∧
      worst (law n μ ν) obs (raw obs s) = P.value n := by
  obtain ⟨A,B,_,_,x,y,s,i,j,h,e⟩ := P.small_table n
  obtain ⟨U,V,_,_,μ,ν,f,g,m,a,b⟩ := Axis.realize n x y
  let t := s ∘ Prod.map f g
  have k : P.accepts t := P.localize h f g
  refine ⟨U,V,inferInstance,inferInstance,μ,ν,t,by omega,by omega,k,le_antisymm ?_ ?_⟩
  · rw [raw_worst]
    exact (Axis.cost_of_sampling s m).trans_eq e
  rw [worst_eq_maxExcess,raw_excesses]
  exact P.lower n (P.sent n μ ν k)

theorem minimum : IsLeast (maxExcess '' P.protocol.attainable n) (P.value n) := by
  obtain ⟨U,V,_,_,μ,ν,s,_,_,k,e⟩ := P.attained n
  rw [worst_eq_maxExcess,raw_excesses] at e
  exact ⟨⟨_,P.sent n μ ν k,e⟩,by rintro _ ⟨z,h,rfl⟩; exact P.lower n h⟩

theorem unrestricted : optimum n ≤ P.value n := by
  obtain ⟨U,V,_,_,μ,ν,s,_,_,_,e⟩ := P.attained n
  exact (optimum_le (law n μ ν).push_id (raw_decodes obs s)).trans_eq e

theorem eq_iff : P.value n = optimum n ↔
    ∃ z ∈ P.protocol.attainable n, maxExcess z = optimum n := by
  refine ⟨fun e => e ▸ (P.minimum n).1,?_⟩
  rintro ⟨z,h,e⟩
  exact le_antisymm ((P.lower n h).trans_eq e) (P.unrestricted n)

/-- Comparing the admissible partitions on small tables suffices to
compare the values on all finite masks and arbitrary extensions. -/
theorem compare (Q : TableClass)
    (h : ∀ {A B : Type} [Fintype A] [Fintype B] {s : A × B → Fin 16},
      Fintype.card A ≤ 4 → Fintype.card B ≤ 4 → Q.accepts s → P.accepts s) :
    P.value n ≤ Q.value n := by
  obtain ⟨A,B,_,_,x,y,s,i,j,k,e⟩ := Q.small_table n
  exact (P.table_lower n x y (h i j k)).trans_eq e

end TableClass

end Rati.Condensation.NoisyParity.Masks
