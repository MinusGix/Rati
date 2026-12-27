/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalBudget
import Rati.Condensation.ParityInteractiveCopiesLosses

/-!
# Comparing a fixed plan with both choices of marked bit
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

/-- Conditional experiment on the hidden pair of bits. -/
def view (μ : Law Bool) (r : Bool) (a : Plan) := Dialogue.signal μ μ (Plan.say r a)

variable {μ : Law Bool} {r b o j : Bool} {m k : Mode} {q : ℝ} (e : μ.p r = q)
  (h : Small q)

theorem flags (h : Small q) (m : Mode) :
    agree q m ∈ Icc (0 : ℝ) q ∧ differ q m ∈ Icc (0 : ℝ) 1 := by
  have a := h.1.le
  have t := h.2.trans (by norm_num : (1 : ℝ)/4 ≤ 1)
  cases m <;> simp [agree,differ,a,t]

include h e

theorem order (a d : Plan) :
    (view μ r a).BlackwellDominates (view μ r d) ↔ Plan.dominates a d :=
  Plan.order_iff (e.trans_lt (h.2.trans_lt (by norm_num))) _ _

/-- Use the same opening and ask for a full answer on the hit
branch. This comparison is valid even where that reply is too
expensive to be among the optimizers. -/
theorem top (b o : Bool) (k : Mode) (a : k ≠ .full) :
    (view μ r (b,o,.bit)).BlackwellDominates (view μ r (b,o,k)) := by
  rw [order e h]
  simp [Plan.dominates,Mode.covers,a]

omit h in
theorem one_order (b o : Bool) (a : m ≠ .full) (l : k ≠ .full) :
    (view μ r (b,o,m)).deficiency (view μ r (b,o,k)) ≤ penalty q m k := by
  have t := penalty_eq (μ := μ) (i := (b,r)) a l
  rw [show μ.p (b,r).2 = q from e] at t
  cases o
  · exact t.le
  rw [← Channel.simulates_iff_deficiency]
  obtain ⟨G,p⟩ := Channel.simulates_iff_deficiency.mpr t.le
  refine ⟨G,fun i => ?_⟩
  change tvDist (Dialogue.signal μ μ (record (b,r) k ∘ Prod.swap) i)
    (G.comp (Dialogue.signal μ μ (record (b,r) m ∘ Prod.swap)) i) ≤ _
  rw [signal_swap,signal_swap]
  exact p i.swap

omit e in
theorem same_cost :
    penalty q .stop .both + penalty q .both .bit ≤ 5/8*q := by
  have a := h.1
  have b := h.2
  have p := tail_pos h
  have l : q ∈ Ioo (0 : ℝ) (1/2) := ⟨a,b.trans_lt (by norm_num)⟩
  rw [stop_both l,stopLoss]
  simp only [penalty,silencePair,silence,↓reduceIte,mul_zero,min_self,sub_zero,
    mul_one,Bool.true_eq_false]
  rw [max_eq_right (by positivity)]
  have c : (1-q)/(1-q+1) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [a])
  linarith only [mul_le_mul_of_nonneg_left c a.le,mul_le_mul_of_nonneg_left b a.le]

theorem same_mark (b o j : Bool) (m : Mode) (l : k ≠ .full) :
    (view μ r (b,o,m)).deficiency (view μ r (b,j,k)) ≤ 5/8*q := by
  have x : (view μ r (b,o,m)).BlackwellDominates (view μ r (b,o,.stop)) := by
    rw [order e h]
    simp [Plan.dominates,Mode.covers]
  have y : (view μ r (b,o,.both)).BlackwellDominates (view μ r (b,j,.both)) := by
    rw [order e h]
    simp [Plan.dominates,Mode.covers]
  refine (Channel.deficiency_mono x (top e h b j k l)).trans ?_
  refine (Channel.deficiency_triangle _ (view μ r (b,o,.both)) _).trans ?_
  refine LE.le.trans (add_le_add (one_order e b o (by decide) (by decide))
    ((Channel.deficiency_mono y (Channel.BlackwellDominates.refl _)).trans
      (one_order e b j (by decide) (by decide)))) (same_cost h)

theorem opposite (o j : Bool) (a : m ≠ .full) (l : k ≠ .full) (b : Bool) :
    (view μ r (!b,o,m)).deficiency (view μ r (b,j,k)) ≤ gap q (differ q k) := by
  have w := flags h k
  have v := allocated h w.2 w.1
  have s := v.simulates ⟨h.1.le,h.2.trans (by norm_num)⟩ μ (b := b) (o := j)
    e l rfl rfl (allocated_errors h w.2)
  have y : (Dialogue.signal μ μ (short r (b,j,k))).BlackwellDominates
      (view μ r (b,j,k)) := by
    by_cases z : k = .split
    · subst k
      have f : short r (b,j,.split) = short r (b,j,.bit) := by
        funext w
        simp [short,Plan.say,compress,record,talk,reply,probe]
        split <;> rfl
      rw [f]
      exact (expand μ r (b,j,.bit) (by simp)).trans (top e h b j _ (by decide))
    exact expand μ r (b,j,k) z
  exact (Channel.deficiency_mono (observes μ (!b) r a) y).trans
    (Channel.simulates_iff_deficiency.mp s)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
