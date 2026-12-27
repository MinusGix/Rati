/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCollapse
import Rati.Condensation.ParityDialogueLaws

/-!
# Equality for every finite public transcript
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S : Type} [Fintype I] [Fintype J] {n : Noise}
  {x : Axis I} {y : Axis J} {s : I × J → S}

/-- One of the optimal first-mark and reply partitions, allowing
either report to supply the first mark. -/
def EitherOrder (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) :=
  ∃ q r, Wins n q r ∧ (Ordered x y s q r ∨ Ordered y x (s ∘ Prod.swap) q r)

theorem EitherOrder.two (h : EitherOrder n x y s) : Transcript 2 s := by
  obtain ⟨q,r,_,k|k⟩ := h
  · exact marked k
  exact (marked k).swap

private theorem reverse :
    tableCosts n y x (s ∘ Prod.swap) = ((tableCosts n x y s).2.1,
      (tableCosts n x y s).1,(tableCosts n x y s).2.2) := by
  have l := cost_flip n x y s
  have k := cost_flip n y x (s ∘ Prod.swap)
  change (tableCosts n y x (s ∘ Prod.swap)).2.1 = (tableCosts n x y s).1 at k
  simp only [tableCosts] at l k ⊢
  rw [← l,k,(Axis.swap n y x).H s,add_right_comm _ ((Axis.table n x y).given s Prod.snd)]

/-- Both singleton costs are tight regardless of which side started. -/
theorem EitherOrder.costs (h : EitherOrder n x y s) :
    ∃ t ≤ Dialogue.value n, tableCosts n x y s = (Dialogue.value n,Dialogue.value n,t) := by
  obtain ⟨q,r,w,k⟩ := h
  obtain ⟨a,b,c⟩ := Wins.iff.mp w
  obtain ⟨l,m⟩ := Dialogue.tight n a b ((phase n a b).mpr w)
  have e : Dialogue.prices n q r = (Dialogue.value n,Dialogue.value n,joint n.p q r) := by
    rw [Dialogue.prices,l,m]
  refine ⟨_,c.2.2,?_⟩
  rcases k with k|k
  · exact (k.costs n x y).trans e
  have z := (k.costs n y x).trans e
  rw [reverse,Prod.mk.injEq,Prod.mk.injEq] at z
  exact Prod.ext z.2.1 (Prod.ext z.1 z.2.2)

theorem EitherOrder.price (h : EitherOrder n x y s) :
    Axis.cost n x y s = Dialogue.value n := by
  obtain ⟨t,e,k⟩ := h.costs
  change maxExcess (tableCosts n x y s) = _
  rw [k]
  simp [maxExcess,e]

private theorem classify (h : Transcript.Reply s)
    (e : Axis.cost n x y s ≤ Dialogue.value n) :
    ∃ q r, Wins n q r ∧ Ordered x y s q r := by
  obtain ⟨A,B,_,_,f,g,k⟩ := h
  have a := maxExcess_le.mp (show maxExcess (tableCosts n x y s) ≤ Dialogue.value n from e)
  rw [tableCosts_congr n x y (t := talk f g) k] at a
  obtain ⟨q,i,r,j,m,u,v,l,w⟩ :=
    (exact_iff n x y f g (minimum_binding n)).mp a
  exact ⟨_,_,Wins.iff.mpr ⟨i,j,m⟩,u,v,l,fun a b => (k a b).trans (w a b)⟩

/-- Even with unlimited rounds and arbitrary message alphabets, all
optimal transcripts have exactly the same partitions as optimal
one-reply protocols on the original source. -/
theorem optimal_iff {d : ℕ} (h : Transcript d s) :
    Axis.cost n x y s = Dialogue.value n ↔ EitherOrder n x y s := by
  refine ⟨fun e => ?_,EitherOrder.price⟩
  have t : Transcript 2 s := by
    classical
    let f := Set.rangeFactorization s
    have k (a b) : f a = f b ↔ s a = s b := Subtype.ext_iff
    have l : Axis.cost n x y f ≤ Dialogue.value n :=
      (congrArg maxExcess (tableCosts_congr n x y k)).trans_le e.le
    exact (two_of_optimal (h.rename k) l).rename (fun a b => (k a b).symm)
  rcases Transcript.two.mp t with v|v
  · obtain ⟨q,r,a,k⟩ := classify v e.le
    exact ⟨_,_,a,.inl k⟩
  obtain ⟨q,r,a,k⟩ := classify v ((Axis.cost_swap n y x s).trans_le e.le)
  exact ⟨_,_,a,.inr k⟩

end Rati.Condensation.NoisyParity.Masks.Interactive
