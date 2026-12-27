/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityProtocol
import Rati.Condensation.ParityPadded

/-!
# Communication constraints and the four-report reduction
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Set Local TwoReader

/-- A family of partitions stable under arbitrary local preprocessing
and changes of names. Restrictions on the number and order of messages
are examples. A constant transcript is always available. -/
structure TableClass where
  accepts : ∀ {I J S : Type}, (I × J → S) → Prop
  constant : ∀ {I J S : Type} (a : S), accepts (fun _ : I × J => a)
  localize : ∀ {I J K L S : Type} {s : I × J → S}, accepts s →
    ∀ (f : K → I) (g : L → J), accepts (s ∘ Prod.map f g)
  rename : ∀ {I J S T : Type} {s : I × J → S} {t : I × J → T}, accepts s →
    (∀ w z, t w = t z ↔ s w = s z) → accepts t

namespace TableClass
open Padded

variable (P : TableClass) (n : Noise) {I J S : Type} [Fintype I] [Fintype J]

def protocol : Protocol where
  accepts := fun {U V _ _} π s => ∃ (T : Type) (f : World U V → T), P.accepts f ∧
    ∀ w z, s w = s z ↔ f (π w) = f (π z)
  rename := by
    rintro _ _ _ _ _ _ _ _ ⟨T,f,h,m⟩ l
    exact ⟨T,f,h,fun w z => (l w z).trans (m w z)⟩

/-- Both applications of support reduction act locally. In particular
the transmission rules have the same alphabets and can still be run. -/
theorem reduce (x : Axis I) (y : Axis J) {s : I × J → S} (h : P.accepts s) :
    ∃ (K L : Type) (_ : Fintype K) (_ : Fintype L) (a : Axis K) (b : Axis L)
      (t : K × L → Fin 16), Fintype.card K ≤ 4 ∧ Fintype.card L ≤ 4 ∧
      P.accepts t ∧ Axis.cost n a b t ≤ Axis.cost n x y s := by
  obtain ⟨K,_,a,_,f,rfl,i,l,_⟩ := Axis.reduce_rows_map n x y s
  let u := s ∘ Prod.map f id
  obtain ⟨L,_,b,_,g,rfl,j,r,_⟩ := Axis.reduce_rows_map n y a (u ∘ Prod.swap)
  let v := u ∘ Prod.swap ∘ Prod.map g id
  obtain ⟨t,k,e⟩ := Axis.relabel_same n a b (v ∘ Prod.swap) i j
  have a' : P.accepts t := P.rename (P.localize h f g) k
  exact ⟨K,L,inferInstance,inferInstance,a,b,t,i,j,a',
    e.trans_le ((Axis.cost_swap n a b v).trans_le
      (r.trans ((Axis.cost_swap n y a u).trans_le l)))⟩

def scores : Set ℝ :=
  ⋃ b : Bits, ⋃ c : Bits, ⋃ s : {s : Labels // P.accepts s},
    Padded.cost n b c s.val '' (allowed b ×ˢ allowed c)

theorem compact_scores : IsCompact (P.scores n) := by
  classical
  exact isCompact_iUnion fun b => isCompact_iUnion fun c => isCompact_iUnion fun s =>
    ((compact b).prod (compact c)).image (continuous_cost n b c s.val)

/-- Padding must also respect the communication constraint. Duplicate
an existing row and column in the unused zero-mass positions. -/
theorem mem_scores {w : ℝ} : w ∈ P.scores n ↔
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (x : Axis A) (y : Axis B)
      (s : A × B → Fin 16), Fintype.card A ≤ 4 ∧ Fintype.card B ≤ 4 ∧
      P.accepts s ∧ Axis.cost n x y s = w := by
  classical
  simp only [scores, mem_iUnion, mem_image]
  constructor
  · rintro ⟨b,c,s,⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨A,_,x,e,i,l⟩ := Padded.restrict hu
    obtain ⟨B,_,y,f,j,r⟩ := Padded.restrict hv
    exact ⟨A,B,inferInstance,inferInstance,x,y,_,i,j,P.localize s.property e f,
      (cost_eq n l r s.val).symm⟩
  rintro ⟨A,B,_,_,x,y,s,i,j,h,rfl⟩
  obtain ⟨b,u,e,hu,l⟩ := pad x i
  obtain ⟨c,v,f,hv,r⟩ := pad y j
  have : Nonempty A := by by_contra! empty; simpa using x.marginal.p.sum_eq_one
  have : Nonempty B := by by_contra! empty; simpa using y.marginal.p.sum_eq_one
  let t := s ∘ Prod.map (Function.invFun e) (Function.invFun f)
  have same : t ∘ Prod.map e f = s := by
    funext w
    exact congrArg s (Prod.ext (Function.leftInverse_invFun e.injective w.1)
      (Function.leftInverse_invFun f.injective w.2))
  refine ⟨b,c,⟨t,P.localize h _ _⟩,(u,v),⟨hu,hv⟩,?_⟩
  exact (cost_eq n l r t).trans (congrArg _ same)

theorem nonempty : (P.scores n).Nonempty := by
  let x := Axis.ofMask (uniform Unit)
  exact ⟨_, (P.mem_scores n).mpr ⟨_,_,inferInstance,inferInstance,x,x,_,
    by simp [Fintype.card_prod],by simp [Fintype.card_prod],P.constant 0,rfl⟩⟩

end TableClass

end Rati.Condensation.NoisyParity.Masks
