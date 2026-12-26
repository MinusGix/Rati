/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalRecord
import Rati.Condensation.ParityLocalCut

/-!
# Separate local messages

A conditional entropy budget on either side controls a single message
on the other side. The alphabets can have any size.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

/-- Each component of the message is determined by its own report. -/
def send {I J A B : Type} (f : I → A) (g : J → B) (w : I × J) := (f w.1, g w.2)

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J)

/-- Cost to the other reader of receiving one local message. -/
def charge (f : I → A) := (Axis.table n x y).given (f ∘ Prod.fst) Prod.snd

theorem charge_nonneg (f : I → A) : 0 ≤ charge n x y f :=
  sub_nonneg.mpr ((Axis.table n x y).H_mono fun _ _ h => congrArg (@Prod.snd A J) h)

theorem charge_congr {f : I → A} {u : I → B} (same : ∀ i j, u i = u j ↔ f i = f j) :
    charge n x y u = charge n x y f := by
  unfold charge Law.given
  exact congrArg (· - _) (Law.H_congr _ (by simp [same]))

/-- Sending a proper refinement is strictly more expensive because
every pair of reports has positive probability. -/
theorem refinement {f : I → A} {u : I → B} (finer : Function.FactorsThrough u f) :
    charge n x y u ≤ charge n x y f ∧
      (charge n x y u = charge n x y f ↔ Function.FactorsThrough f u) := by
  let α := Axis.table n x y
  have h : Function.FactorsThrough (fun w : I × J => (u w.1,w.2)) (fun w => (f w.1,w.2)) :=
    fun _ _ eq => Prod.ext (finer (congrArg Prod.fst eq)) (congrArg (@Prod.snd A J) eq)
  refine ⟨sub_le_sub (α.H_mono h) le_rfl,?_⟩
  simp only [charge,Law.given,Function.comp_def,sub_left_inj]
  refine (α.H_eq_iff h).trans ⟨fun k i i' hi => ?_,
    fun k _ _ e => Prod.ext (k (congrArg Prod.fst e)) (congrArg (@Prod.snd B J) e)⟩
  obtain ⟨j,_⟩ := (y.marginal.mass_pos_iff y.bit true).mp (by rw [y.fair]; norm_num)
  exact congrArg Prod.fst (@k (i,j) (i',j) (Prod.ext hi rfl))

theorem charge_flag (u : I → Bool) :
    charge n x y u = single n.p (rate x u false) (rate x u true) := by
  rw [← Local.given_right n x y u (fun _ => false)]
  unfold charge Law.given
  exact congrArg (· - _) (Law.H_congr _ (by simp [flags,Local.reply]))

theorem given_right (f : I → A) (g : J → B) :
    (Axis.table n x y).given (send f g) Prod.snd = charge n x y f := by
  unfold charge Law.given
  apply congrArg (· - (Axis.table n x y).H Prod.snd)
  apply Law.H_congr
  intro w z
  simp only [send,Function.comp_apply,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,congrArg g h.2⟩,h.2⟩⟩

theorem given_left (f : I → A) (g : J → B) :
    (Axis.table n x y).given (send f g) Prod.fst = charge n y x g := by
  rw [← given_right n y x g f,← (Axis.swap n x y).given]
  unfold Law.given
  exact congrArg (· - (Axis.table n x y).H Prod.fst)
    (Law.H_congr _ (by simp [send,and_comm]))

/-- At the price of disclosing the bit, every local alphabet already
has a message of probability at least one half. -/
theorem popular {f : I → A} (h : charge n x y f ≤ binEntropy n.p) :
    ∃ z, 1/2 ≤ x.marginal.mass f z := by
  let α := Axis.table n x y
  have b := α.local_gain (s := f ∘ Prod.fst) (x := Prod.fst) Prod.snd
    (fun _ _ eq => congrArg f eq)
  have e : α.H (fun w => (w.1,w.2)) = α.H id := rfl
  rw [e,Cells.table_info n x y,(Axis.fst n x y).H] at b
  apply x.marginal.half_mass
  unfold charge at h
  linarith only [b,h]

end Rati.Condensation.NoisyParity.Masks.Parallel
