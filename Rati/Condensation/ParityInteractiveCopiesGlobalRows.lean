/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalTables

/-!
# Transcript channels in four coordinates
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

variable {m : Mode} (μ : Law Bool) (b o r : Bool)

theorem flag_total (q : ℝ) (m : Mode) (y : Bool) :
    (if flag m y false then q else 0) + (if flag m y true then 1-q else 0) =
      if y then differ q m else agree q m := by
  cases m <;> cases y <;> simp [flag,differ,agree]

theorem rows (h : m ≠ .full) (x i : Quad) :
    Dialogue.signal μ μ (short r (b,o,m)) (state b o x) i =
      table (μ.p r) (agree (μ.p r) m) (differ (μ.p r) m) x i := by
  rw [four_faces μ _ _ r o]
  simp only [short_code b r o m h]
  have l := flag_total (μ.p r) m false
  have t := flag_total (μ.p r) m true
  simp only [Bool.false_eq_true,↓reduceIte] at l t
  obtain ⟨x,y⟩ := x
  obtain ⟨i,j⟩ := i
  cases x <;> cases y <;> cases i <;> cases j <;>
    simp only [code,table,four,← l,← t,Bool.not_false,Bool.not_true,Bool.true_and,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,true_and,false_and,
      Bool.true_eq_false,mul_ite,mul_one,mul_zero] <;>
    (try split_ifs) <;> first | ring1 | grind

/-- Every repeat-on-miss plan observes this event, independently
of the speaker order and of how it uses the first hit. -/
def neither (r b : Bool) (w : World Bool Bool) :=
  !(Binary.event (b,r) w.1 || Binary.event (b,r) w.2)

theorem observes {o : Bool} (h : m ≠ .full) :
    (Dialogue.signal μ μ (Plan.say r (b,o,m))).BlackwellDominates
    (Dialogue.signal μ μ (neither r b)) := by
  have e : ∀ (b o r : Bool) (m : Mode), m ≠ .full → ∀ w,
      neither r b w = decide (short r (b,o,m) w = (false,false)) := by decide +kernel
  refine (shorten μ r (b,o,m)).trans (signal_refine μ μ ?_)
  intro x y f
  rw [e b o r m h,e b o r m h,f]

def quiet (q : ℝ) := four 1 (1-q) (1-q) ((1-q)*(1-q))

theorem quiet_row (x : Quad) :
    Dialogue.signal μ μ (neither r (!b)) (state b o x) true = quiet (μ.p r) x := by
  have e : ∀ (b r o : Bool) (x u : Quad),
      neither r (!b) (privateWorld (state b o x) (state r o u)) =
      ((!x.1 || u.1) && (!x.2 || u.2)) := by decide +kernel
  rw [four_faces μ _ _ r o]
  simp only [e]
  obtain ⟨x,y⟩ := x
  cases x <;> cases y <;> simp [quiet,four] <;> ring

theorem complement : ∀ b o (x : Quad), state b o x = state (!b) o (!x.1,!x.2) := by decide

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
