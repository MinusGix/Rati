/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveBinary
import Rati.Condensation.ParityInteractiveOneLaws

/-!
# Direction and the exact unmasked conversation benchmark
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Set Priority Local Parallel TwoReader

variable {V : Type} [Fintype V] {n : Noise}
  {μ : Law Unit} {ν : Law V} {z : ℝ × ℝ × ℝ} {d : ℕ}

/-- If the unmasked reader speaks first, one reply has exactly
the budget region of a single message in either direction.
The first message either reveals the bit or says nothing. -/
theorem plain_first :
    (∃ w ∈ Dialogue.available n μ ν, w ≤ z) ↔
      ∃ w ∈ (protocol 1).available n μ ν, w ≤ z := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,push,dec,⟨A,B,_,_,f,g,k⟩,rfl⟩,l⟩
    have a := (Protocol.table_le push dec (s := Dialogue.talk f g) k).trans l
    rcases bit_or_silent μ f with bit|silent
    · refine ⟨_,OneWay.send_mark n ν (Weak.HasEvent.full μ),le_trans ?_ a⟩
      refine ⟨?_,?_,?_⟩
      · change side n.p 0 ≤ _
        rw [show side n.p 0 = 0 by simp [side]]
        exact Dialogue.first_nonneg _ _ _ _ _
      · change side n.p 1 ≤ _
        rw [Dialogue.second_cost,bit.price n _ _,side_one]
      change joint n.p 1 0 ≤ _
      rw [joint_one]
      exact Cells.joint_nonneg _ _ _ _
    have t : Transcript 1 (Dialogue.talk f g) := by
      refine .right (.stop (s := fun _ => ()) (fun _ _ => rfl))
        (fun _ => g (f (true,()))) (fun w v => ?_)
      simp only [Dialogue.talk,silent w.1 (true,()),silent v.1 (true,()),true_and,
        Prod.mk.injEq]
    exact ⟨_,(protocol 1).sent n μ ν _ ⟨_,_,t,fun _ _ => Iff.rfl⟩,a⟩
  rintro ⟨_,⟨E,i,ρ,p,Y,a,u,g,h,e⟩,b⟩
  exact ⟨_,Dialogue.separate ⟨E,i,ρ,p,Y,a,u,g,Public.single h le_rfl,e⟩,b⟩

theorem plain_separate :
    (∃ w ∈ Parallel.available n μ ν, w ≤ z) ↔
      ∃ w ∈ (protocol 1).available n μ ν, w ≤ z := by
  refine ⟨fun ⟨_,k,e⟩ => plain_first.mp ⟨_,Dialogue.separate k,e⟩,?_⟩
  rintro ⟨_,⟨E,i,ρ,p,Y,a,u,g,h,e⟩,b⟩
  exact ⟨_,⟨E,i,ρ,p,Y,a,u,g,Public.single h le_rfl,e⟩,b⟩

/-- Without either mask, one message suffices for any number
of turns and any three budgets. -/
theorem plain_region (n : Noise) (μ ν : Law Unit) (pos : 1 ≤ d) :
    (∃ w ∈ (protocol d).available n μ ν, w ≤ z) ↔
      ∃ w ∈ (protocol 1).available n μ ν, w ≤ z := by
  rcases pos.eq_or_lt with rfl|h
  · rfl
  exact (one_mask (by omega)).trans plain_first

/-- In particular the unmasked benchmark really is the same for
every positive number of messages, even with arbitrary extensions. -/
theorem plain_minimum (n : Noise) (μ ν : Law Unit) (pos : 1 ≤ d) :
    IsLeast (maxExcess '' (protocol d).available n μ ν) (Parallel.plain n) := by
  have u := Parallel.plain_minimum n μ ν
  have eq (w) := (plain_region (z := w) n μ ν pos).trans plain_separate.symm
  have lower (w) (k : w ∈ (protocol d).available n μ ν) : Parallel.plain n ≤ maxExcess w := by
    obtain ⟨_,a,b⟩ := (eq w).mp ⟨_,k,le_rfl⟩
    exact (u.2 ⟨_,a,rfl⟩).trans (maxExcess_mono b)
  refine ⟨?_,?_⟩
  · obtain ⟨z,k,e⟩ := u.1
    obtain ⟨w,h,l⟩ := (eq z).mpr ⟨_,k,le_rfl⟩
    exact ⟨w,h,((maxExcess_mono l).trans_eq e).antisymm (lower w h)⟩
  rintro _ ⟨w,h,rfl⟩
  exact lower w h

end Rati.Condensation.NoisyParity.Masks.Interactive
