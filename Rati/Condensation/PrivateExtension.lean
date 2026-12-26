/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrivateRecords
import Rati.Condensation.RefinementInformation
import Rati.Condensation.RandomizedLabel

/-!
# Reproduce all shared signals and preserve every group’s excess
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I D F : Type} [Fintype I] [Fintype D] [Fintype F]
  {Y Z : I → Type} {σ : Law D} {ν : Law F} {p : D → F}
  {y : (i : I) → F → Y i} {z : (i : I) → D → Z i}

/-- Each new observation refines the old one. The new detail adds
no shared dependence and tells its reader nothing more about the old
world, which may contain encoders, decisions and hidden randomness. -/
structure PrivateExtension (σ : Law D) (z : (i : I) → D → Z i)
    (ν : Law F) (y : (i : I) → F → Y i) (p : D → F) : Prop where
  push : σ.Push ν p
  reads : ∀ i, Function.FactorsThrough (y i ∘ p) (z i)
  same : σ.totalCorrelation z ≤ ν.totalCorrelation y
  private_info : ∀ i, σ.given (z i) p = σ.given (z i) (y i ∘ p)

namespace PrivateExtension
variable (h : PrivateExtension σ z ν y p)
include h

theorem total : σ.totalCorrelation z = ν.totalCorrelation y :=
  h.same.antisymm (totalCorrelation_le h.push h.reads)

/-- The conditional entropy of every old signal is exactly preserved. -/
theorem signal {S : Type} (s : F → S) (i : I) :
    σ.given (s ∘ p) (z i) = ν.given s (y i) := by
  have a := σ.given_le (s ∘ p) (h.reads i)
  have b : σ.given (z i) p ≤ σ.given (z i) (fun w => ((s ∘ p) w,(y i ∘ p) w)) :=
    σ.given_le _ fun _ _ e => Prod.ext (congrArg s e) (congrArg (y i) e)
  have e := σ.given_chain_pair (s ∘ p) (z i) (y i ∘ p)
  have c : σ.given (s ∘ p) (fun w => (z i w,(y i ∘ p) w)) =
      σ.given (s ∘ p) (z i) := by
    apply σ.given_congr
    exact fun _ _ => ⟨fun t => congrArg Prod.fst t,fun t => Prod.ext t (h.reads i t)⟩
  rw [c] at e
  rw [h.private_info i] at b
  rw [← h.push.given]
  linarith only [a,b,e]

variable [DecidableEq I]

/-- Append the new local reports to the private slots. Every group
has exactly its old excess and every shared record is unchanged. -/
theorem code {W : Finset I → Type} {a : (B : Finset I) → F → W B}
    (dec : Decodes y a) (A : Finset I) :
    σ.score (addPrivate z (fun B => a B ∘ p)) A - σ.joint z A =
      ν.score a A - ν.joint y A := by
  have d := dec.pull p
  have cost (i : I) : σ.given (z i) (block (fun B => a B ∘ p) (cone {i})) =
      σ.given (z i) (y i ∘ p) := by
    refine le_antisymm (σ.given_le _ (d i)) ?_
    rw [← h.private_info]
    exact σ.given_le _ fun _ _ e => congrArg (block a (cone {i})) e
  have same : σ.totalCorrelation z ≤ σ.totalCorrelation (fun i => y i ∘ p) :=
    h.same.trans_eq (h.push.totalCorrelation y).symm
  rw [score_addPrivate,σ.joint_of_totalCorrelation h.reads same,h.push.score,h.push.joint]
  simp_rw [cost]
  ring

end PrivateExtension

/-- Given a local simulation of a table with the right joint law,
sample the remainder of the old experiment conditionally on the table.
Only this last draw is hidden from every reader. -/
theorem privateExtension_of_local {r : (i : I) → D → Y i}
    (read : ∀ i, Function.FactorsThrough (r i) (z i))
    (h : σ.SameLaw (readings r) ν (readings y))
    (le : σ.totalCorrelation z ≤ ν.totalCorrelation y) :
    ∃ (T : Type) (_ : Fintype T) (τ : Law T) (draw : D × T → F),
      PrivateExtension (σ.prod τ) (fun i => z i ∘ Prod.fst) ν y draw ∧
        ∀ a i, y i (draw a) = r i a.1 := by
  obtain ⟨T,_,τ,draw,q,e,f⟩ := h.independent_seed
  have base := σ.prod_fst τ
  have eq (i) : y i ∘ draw = r i ∘ Prod.fst := funext fun a => congrFun (e a) i
  have m : σ.totalCorrelation r = ν.totalCorrelation y := by
    rw [← base.totalCorrelation r,← q.totalCorrelation y]
    simp_rw [eq]
  refine ⟨T,inferInstance,τ,draw,⟨q,?_,(base.totalCorrelation z).trans_le le,?_⟩,
    fun a i => congrFun (e a) i⟩
  · intro i
    rw [eq]
    exact fun _ _ h => read i h
  intro i
  rw [eq,base.given,← σ.given_all_of_totalCorrelation read (le.trans_eq m.symm)]
  have a : Function.FactorsThrough (readings r ∘ Prod.fst) draw :=
    fun _ _ k => ((e _).symm.trans (congrArg (readings y) k)).trans (e _)
  refine le_antisymm (((σ.prod τ).given_le _ a).trans_eq (base.given (z i) (readings r))) ?_
  refine le_trans ?_ ((σ.prod τ).given_le _ f)
  change σ.given _ _ ≤ (σ.prod τ).given (z i ∘ Prod.fst)
    (fun w => ((readings r ∘ Prod.fst) w,w.2))
  rw [prod_given_tag]
  simp [← Finset.sum_mul,τ.p.sum_eq_one]

end Rati.Condensation.Law
