/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOptimal
import Rati.Condensation.ParityInteractiveTwo

/-!
# Uniform separation from the agreement gate
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority TwoReader

variable (n : Noise) {d : ℕ} {z : ℝ × ℝ × ℝ}

theorem price_iff : price n d = optimum n ↔ 2 ≤ d ∧ star.p ≤ n.p :=
  ((bounded d).eq_iff n).trans (rounds_iff n d)

/-- Even an unbounded sequence of conversations cannot close the
gap at any fixed noise below the gate transition. -/
theorem value_iff : value n = optimum n ↔ star.p ≤ n.p := by
  rw [← six,price_iff,and_iff_right (by decide : 2 ≤ 6)]

/-- The stronger separation already holds for the relaxation in
which every label class is just required to be a rectangle. -/
theorem rectangles_iff : rectangles.value n = optimum n ↔ star.p ≤ n.p := by
  constructor
  · intro eq
    obtain ⟨U,V,_,_,μ,ν,s,_,_,k,e⟩ := rectangles.attained n
    obtain ⟨u⟩ := μ.nonempty
    obtain ⟨v⟩ := ν.nonempty
    rw [raw_worst,eq,optimum_eq_pinScore] at e
    rcases (TiesOnFour.shared_iff (tiesOnFour n) (law n μ ν).push_id).mp e with
      ⟨_,b,h⟩|⟨hi,_⟩
    · exact (gate_obstruction u v k b h).elim
    exact hi
  intro hi
  exact ((rectangle_bound n).trans_eq ((value_iff n).mpr hi)).antisymm
    (rectangles.unrestricted n)

theorem rectangle_strict :
    optimum n < rectangles.value n ↔ n.p < star.p := by
  rw [(rectangles.unrestricted n).lt_iff_ne,ne_comm,Ne,rectangles_iff,not_le]

theorem strict : optimum n < value n ↔ n.p < star.p := by
  have k : optimum n ≤ value n := unlimited.unrestricted n
  rw [k.lt_iff_ne,
    ne_comm,Ne,value_iff,not_le]

/-- Uniform in the two finite laws, their cardinalities, the number
of messages, the record alphabets, private records and extensions. -/
theorem uniform_gap :
    (∃ ε : ℝ, 0 < ε ∧ ∀ d z, z ∈ (protocol d).attainable n →
      optimum n + ε ≤ maxExcess z) ↔ n.p < star.p := by
  constructor
  · rintro ⟨ε,p,h⟩
    obtain ⟨z,k,e⟩ := (minimum n 6).1
    exact (strict n).mp ((lt_add_of_pos_right _ p).trans_le
      ((h 6 z k).trans_eq (e.trans (six n))))
  intro l
  refine ⟨value n - optimum n,sub_pos.mpr ((strict n).mpr l),fun d z h => ?_⟩
  rw [add_sub_cancel]
  exact lower n h

/-- At or above the gate switch the entire tail of the message
hierarchy collapses at a single reply. -/
theorem flat (hi : star.p ≤ n.p) (h : 2 ≤ d) :
    price n d = Dialogue.value n :=
  ((price_iff n).mpr ⟨h,hi⟩).trans
    (((price_iff n).mpr ⟨le_rfl,hi⟩).symm.trans (two n))

end Rati.Condensation.NoisyParity.Masks.Interactive
