/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCompression
import Rati.Condensation.ParityLowNoise

/-!
# Equivalence with tables of at most sixteen cells

Reveal an independent random seed to the first reader, compress the two
axes, and relabel the at most sixteen surviving messages. Conversely sample
both axes with independent finite masks. Neither step increases the cost.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real TwoReader

namespace Axis

variable {I J E K S U V : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype K]
    [Fintype U] [Fintype V] {n : Noise} {μ : Law U} {ν : Law V}

private def unpack (z : World (U × K) V) : World U V × K :=
  (((z.1.1, z.1.2.1), z.2), z.1.2.2)

private theorem unpack_push (κ : Law K) :
    (law n (μ.prod κ) ν).Push ((law n μ ν).prod κ) unpack := by
  rintro ⟨⟨⟨b,u⟩,c,v⟩,k⟩
  rw [Law.mass, Finset.sum_eq_single ((b,u,k),c,v)]
  · rw [ite_eq_left (by rfl)]
    simp only [law_apply, Law.prod_apply]
    ring
  · intro z _ ne
    exact ite_eq_right (fun h => ne (by
      simpa [unpack, Prod.ext_iff, and_assoc, and_left_comm, and_comm] using h))
  · simp

/-- Revealing the seed preserves the parity bit on each side. -/
theorem reveal_bits {ρ : Law E} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) (s : E → S) :
    ∃ (I : Type) (_ : Fintype I) (x : Axis I) (e : I × (Bool × V) → E),
      (table n x (ofMask ν)).Push ρ e ∧
      Function.FactorsThrough ((obs false ∘ proj) ∘ e) Prod.fst ∧
      (∀ w, (proj (e w)).1.1 = x.bit w.1) ∧
      (∀ w, (proj (e w)).2 = w.2) ∧
      cost n x (ofMask ν) (s ∘ e) ≤ objective ρ (fun i => obs i ∘ proj) s := by
  obtain ⟨K,_,κ,read,lift,base⟩ := push.independent_seed
  let x := ofMask (μ.prod κ)
  let y := ofMask ν
  let e : World (U × K) V → E := read ∘ unpack
  have h : (table n x y).Push ρ e :=
    ((ofMask_push n (μ.prod κ) ν).comp (unpack_push κ)).comp lift
  have reads : Function.FactorsThrough ((obs false ∘ proj) ∘ e) Prod.fst := by
    intro w z eq
    simp only [Function.comp_apply, e, base, obs, unpack, Bool.false_eq_true, ↓reduceIte, eq]
  refine ⟨_,inferInstance,x,e,h,reads,fun w => by simp [e,base,unpack,x,ofMask],
    fun w => by simp [e,base,unpack],?_⟩
  have a := h.refine_given s (x := obs false ∘ proj) (y := Prod.fst) reads
  have b := h.refine_given s (x := obs true ∘ proj) (y := Prod.snd) (by
    intro w z eq
    simp only [Function.comp_apply, e, base, obs, unpack, ↓reduceIte, eq])
  rw [objective, info_reports push]
  unfold cost
  dsimp only
  rw [h.H]
  exact max_le_max (max_le_max a b)
    (sub_le_sub (add_le_add (add_le_add le_rfl a) b) le_rfl)

/-- A fresh left mask can carry all the previously hidden randomness.
Retain the map back to the extension so equality can be studied
before either axis is compressed. The right reader is unchanged. -/
theorem reveal {ρ : Law E} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) (s : E → S) :
    ∃ (I : Type) (_ : Fintype I) (x : Axis I) (e : I × (Bool × V) → E),
      (table n x (ofMask ν)).Push ρ e ∧
      Function.FactorsThrough ((obs false ∘ proj) ∘ e) Prod.fst ∧
      (∀ w, (proj (e w)).2 = w.2) ∧
      cost n x (ofMask ν) (s ∘ e) ≤ objective ρ (fun i => obs i ∘ proj) s := by
  obtain ⟨I,inst,x,e,h,reads,_,right,le⟩ := reveal_bits push s
  exact ⟨I,inst,x,e,h,reads,right,le⟩

/-- Relabel without changing the partition or its price. -/
theorem relabel_same (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S)
    (hi : Fintype.card I ≤ 4) (hj : Fintype.card J ≤ 4) :
    ∃ t : I × J → Fin 16, (∀ w z, t w = t z ↔ s w = s z) ∧ cost n x y t = cost n x y s := by
  classical
  have small : Fintype.card (Set.range s) ≤ Fintype.card (Fin 16) := by
    apply (Fintype.card_range_le s).trans
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul hi hj
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le small
  let t := f ∘ Set.rangeFactorization s
  have same (a b) : t a = t b ↔ s a = s b :=
    f.injective.eq_iff.trans Subtype.ext_iff
  let α := table n x y
  have given {B : Type} (g : I × J → B) : α.given t g = α.given s g := by
    have h : α.H (fun w => (t w,g w)) = α.H (fun w => (s w,g w)) :=
      α.H_congr (by simp [same])
    rw [Law.given, Law.given, h]
  exact ⟨t, same, by unfold cost; dsimp only; rw [given, given, α.H_congr same]⟩

private theorem relabel (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S)
    (hi : Fintype.card I ≤ 4) (hj : Fintype.card J ≤ 4) :
    ∃ t : I × J → Fin 16, cost n x y t = cost n x y s := by
  obtain ⟨t,_,eq⟩ := relabel_same n x y s hi hj
  exact ⟨t,eq⟩

/-- Arbitrary alphabets, extensions and exactly decodable private slots
are all covered. Both axes and the shared alphabet are bounded in the result. -/
theorem reduce_model {ρ : Law E} {proj : E → World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : Axis I) (y : Axis J)
      (s : I × J → Fin 16), Fintype.card I ≤ 4 ∧ Fintype.card J ≤ 4 ∧
      cost n x y s ≤ worst ρ (fun i => obs i ∘ proj) a := by
  obtain ⟨I,_,x,e,_,_,_,h⟩ := reveal push (a Finset.univ)
  obtain ⟨A,B,_,_,l,r,t,ha,hb,k⟩ := reduce n x (ofMask ν) (a Finset.univ ∘ e)
  obtain ⟨u,eq⟩ := relabel n l r t ha hb
  exact ⟨A,B,inferInstance,inferInstance,l,r,u,ha,hb,eq.trans_le (k.trans
    (h.trans (lower ρ dec)))⟩

/-- Sampling the two axes separately on independent masks can only
improve the cost, since each report recovers its own axis. -/
theorem cost_of_sampling {x : Axis I} {y : Axis J} (s : I × J → S)
    {l : Bool × U → I} {r : Bool × V → J}
    (h : (law n μ ν).Push (table n x y) (fun w => (l w.1, r w.2))) :
    objective (law n μ ν) obs (s ∘ fun w => (l w.1, r w.2)) ≤ cost n x y s := by
  let e := fun w : World U V => (l w.1, r w.2)
  have a := h.refine_given s (x := Prod.fst) (y := obs false)
    (fun _ _ eq => congrArg l (Sum.inl.inj eq))
  have b := h.refine_given s (x := Prod.snd) (y := obs true)
    (fun _ _ eq => congrArg r (Sum.inr.inj eq))
  rw [objective, info_eq]
  unfold cost
  dsimp only
  rw [show (law n μ ν).H (s ∘ e) = _ from h.H s]
  exact max_le_max (max_le_max a b)
    (sub_le_sub (add_le_add (add_le_add le_rfl a) b) le_rfl)

theorem to_masks (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (μ : Law U) (ν : Law V)
      (t : World U V → S), objective (law n μ ν) obs t ≤ cost n x y s ∧
      (∀ z, (law n μ ν).mass t z = (table n x y).mass s z) ∧
      Fintype.card U + 1 ≤ Fintype.card I ∧ Fintype.card V + 1 ≤ Fintype.card J := by
  obtain ⟨U,V,_,_,μ,ν,l,r,h,hu,hv⟩ := realize n x y
  let e := fun w : World U V => (l w.1, r w.2)
  exact ⟨U,V,inferInstance,inferInstance,μ,ν,s ∘ e,cost_of_sampling s h,h.mass s,hu,hv⟩

end Axis
end Rati.Condensation.NoisyParity.Masks
