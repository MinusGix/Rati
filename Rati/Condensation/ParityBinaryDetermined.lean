/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryTight
import Rati.Condensation.ParityBinaryLaw

/-!
# No hidden randomization at zero joint remainder
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

/-- A deterministic reading of the label on each report pair. -/
def Reads (T : Channel n I J S) (g : I × J → S) : Prop :=
  ∀ w, T.law w (g w) = 1

variable {g : I × J → S}

/-- Vanishing joint remainder forces even the conditional label laws to be
point masses. Silence need not be charged to the remainder. -/
theorem reads_of_room (h : T.room = 0) : ∃ g, T.Reads g := by
  classical
  suffices ∀ w, ∃ k, T.law w k = 1 from Classical.axiomOfChoice this
  intro w
  by_cases a : ∃ k, k ≠ T.z ∧ 0 < T.law w k
  · obtain ⟨k,ne,p⟩ := a
    refine ⟨k,((unit (T.law w) k).2).eq_or_lt.resolve_right fun b => ?_⟩
    have pos : 0 < negMulLog (T.law w k) := by
      rw [negMulLog]
      linarith only [mul_neg_of_pos_of_neg p (log_neg p b)]
    exact (mul_pos ((Axis.table n T.x T.y).pos w) pos).not_ge
      ((((T.uncertainty k w).trans (T.defect_le k w)).trans (T.one_reserve ne)).trans_eq h)
  push Not at a
  refine ⟨T.z,?_⟩
  have eq := (T.law w).sum_eq_one
  rw [Finset.sum_eq_single T.z (fun k _ ne =>
    (a k ne).antisymm ((T.law w).nonneg k)) (by simp)] at eq
  exact eq

namespace Reads

variable (r : T.Reads g)
include r

theorem flip : T.swap.Reads (g ∘ Prod.swap) := fun w => r w.swap

theorem absent {w : I × J} {k : S} (ne : g w ≠ k) : T.law w k = 0 := by
  have a := pair_le (T.law w) ne
  exact le_antisymm (by linarith only [a,r w]) ((T.law w).nonneg k)

theorem piece_pos (w : I × J) : 0 < T.piece (g w) w :=
  mul_pos ((Axis.table n T.x T.y).pos w) (zero_lt_one.trans_eq (r w).symm)

theorem record {E : Type} [Fintype E] {ρ : Law E} {proj : E → I × J} {s : E → S}
    (a : T.Represents ρ proj s) : s = g ∘ proj := by
  funext e
  change s e = g (proj e)
  by_contra ne
  have p := ρ.mass_pos (fun e => (s e,proj e)) e
  change 0 < ρ.mass _ (s e,proj e) at p
  rw [← a.atom,piece,r.absent (Ne.symm ne),mul_zero] at p
  exact lt_irrefl _ p

/-- A nonsilent class contains the rectangle spanned by any two of its cells. -/
theorem rectangle (h : T.room = 0) {u : I} {v : J} {k : S} (ne : k ≠ T.z)
    (a : g (i, v) = k) (b : g (u, j) = k) : g (u,v) = k := by
  have p := r.piece_pos (i,v)
  have q := r.piece_pos (u,j)
  rw [a] at p
  rw [b] at q
  obtain ⟨m,_,l⟩ := T.supported p.ne'
  have c := (T.supported q.ne').2.1
  have f : 0 < T.ref k (u,v) :=
    mul_pos (mul_pos (T.x.marginal.pos u) (T.y.marginal.pos v)) (div_pos (mul_pos c l) m)
  by_contra z
  have e := ((T.defect_le k (u,v)).trans (T.one_reserve ne)).trans_eq h
  simp only [defect,piece,r.absent z,mul_zero,sub_zero,zero_mul,add_zero] at e
  exact f.not_ge e

end Reads

namespace Tight

variable (t : T.Tight x i j)
include t

theorem flip : T.swap.Tight x j i :=
  ⟨t.right,t.left,by
    rw [T.kept_swap]
    exact funext fun w => congrFun t.support w.swap,
    T.swap_room.trans t.room,T.swap_joint.trans t.joint⟩

theorem silent (r : T.Reads g) (u : I) (v : J) :
    g (u,v) = T.z ↔ u ≠ i ∧ v ≠ j := by
  have b : g (u,v) = T.z ↔ T.d (u,v) = 0 := by
    constructor
    · intro a
      rw [d,← a,r _,sub_self]
    intro a
    by_contra ne
    simp [d,r.absent ne] at a
  rw [b,t.support]
  change T.tag u + T.swap.tag v - T.tag u * T.swap.tag v = 0 ↔ _
  by_cases l : u = i
  · rw [show T.tag u = 1 from ite_eq_left ((t.left.only u).mpr l)]
    simp [l]
  rw [show T.tag u = 0 from ite_eq_right (l ∘ (t.left.only u).mp)]
  by_cases k : v = j
  · rw [show T.swap.tag v = 1 from ite_eq_left ((t.right.only v).mpr k)]
    simp [k]
  rw [show T.swap.tag v = 0 from ite_eq_right (k ∘ (t.right.only v).mp)]
  simp [l,k]

theorem separate (r : T.Reads g) {u : I} {v : J} (a : u ≠ i) (b : v ≠ j) :
    g (i,v) ≠ g (u,j) := by
  intro e
  have l : g (u,j) ≠ T.z := fun c => ((t.silent r _ _).mp c).2 rfl
  exact l ((r.rectangle t.room l e rfl).symm.trans ((t.silent r u v).mpr ⟨a,b⟩))

end Tight

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
