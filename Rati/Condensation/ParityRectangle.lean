/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEvent

/-!
# A large event is an entire agreeing rectangle

The sorted marginals retain the identities of the two leading reports.
At equality all four of their intersections attain the largest cell mass.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Converse
open Real

variable {E : Type} [Fintype E] {μ : Law E} {n : Noise} {P : E → Prop} {X Y : E → Report}

theorem Table.realizes (h : Table n μ X Y) (i j : Report) : ∃ e, X e = i ∧ Y e = j := by
  by_contra! no
  have zero : volume μ (fun e => X e = i ∧ Y e = j) = 0 :=
    Finset.sum_eq_zero fun e _ => ite_eq_right (fun he => no e he.1 he.2)
  rw [h.cell] at zero
  split at zero <;> linarith [n.pos, n.small]

namespace Rows

def leading (r : Rows μ P X) (e : E) := X e = r.order 0 ∨ X e = r.order 1

private theorem split_right (s : Rows μ P Y) (A : E → Prop) :
    volume μ (fun e => A e ∧ s.leading e) =
      volume μ (fun e => A e ∧ Y e = s.order 0) + volume μ (fun e => A e ∧ Y e = s.order 1) := by
  simp only [leading, and_or_left]
  apply volume_or
  exact fun _ h k => (by decide : (0 : Fin 4) ≠ 1) (s.order.injective (h.2.symm.trans k.2))

theorem leading_volume (r : Rows μ P X) :
    volume μ (fun e => P e ∧ r.leading e) = r.a + r.b := by
  rw [r.split_right, r.first, r.second]
  rfl

theorem overlap_le (r : Rows μ P X) (s : Rows μ P Y) (h : Table n μ X Y) (B : Bounds n) :
    r.a + s.a ≤ volume μ P + B.K := by
  rw [r.first, s.first]
  exact (overlap μ P (fun e => X e = r.order 0) (fun e => Y e = s.order 0)).trans
    (add_le_add le_rfl ((h.cap _ _).trans B.cap))

private theorem strip (s : Rows μ P Y) (h : Table n μ X Y) (i : Report) :
    volume μ (fun e => X e = i ∧ s.leading e) ≤ 1 - n.p := by
  rw [s.split_right]
  linarith only [h.cap i (s.order 0), h.cap i (s.order 1)]

private theorem rectangle (r : Rows μ P X) (s : Rows μ P Y) :
    volume μ (fun e => r.leading e ∧ s.leading e) =
      volume μ (fun e => X e = r.order 0 ∧ s.leading e) +
      volume μ (fun e => X e = r.order 1 ∧ s.leading e) := by
  simp only [leading, or_and_right]
  apply volume_or
  exact fun _ h k => (by decide : (0 : Fin 4) ≠ 1) (r.order.injective (h.1.symm.trans k.1))

theorem capacity (r : Rows μ P X) (s : Rows μ P Y) (h : Table n μ X Y) :
    Capacity n r.toSide s.toSide := by
  have total : s.a + s.b + s.tail = volume μ P := by unfold Side.tail; linarith [s.total]
  constructor
  · have le := overlap μ P (fun e => X e = r.order 0) s.leading
    rw [s.leading_volume, ← show r.a = volume μ (fun e => P e ∧ X e = r.order 0) from r.first] at le
    linarith only [le, total, s.strip h (r.order 0)]
  · have le := overlap μ P r.leading s.leading
    rw [r.leading_volume, s.leading_volume, r.rectangle] at le
    linarith only [le, total, s.strip h (r.order 0), s.strip h (r.order 1)]
  · intro full
    obtain ⟨e, he, he'⟩ := h.realizes (r.order 0) (s.order 3)
    have all : ∀ e, X e = r.order 0 → P e ∧ X e = r.order 0 := by
      refine volume_exact (μ := μ) (P := fun e => P e ∧ X e = r.order 0) (fun _ h => h.2) ?_
      rw [h.first.volume_eq, ← full]
      exact r.first.le
    rw [s.fourth]
    exact volume_pos μ (P := fun w => P w ∧ Y w = s.order 3) (e := e) ⟨(all e he).1, he'⟩

private theorem selected (r : Rows μ P X) (tight : Side.Saturated n r.toSide) :
    ∀ e, P e → r.leading e := by
  have all : ∀ e, P e → P e ∧ r.leading e := by
    refine volume_exact (μ := μ) (P := fun e => P e ∧ r.leading e) (fun _ h => h.1) ?_
    rw [r.leading_volume]
    linarith only [r.total, tight.third, tight.fourth]
  exact fun e he => (all e he).2

private theorem matching (h : Table n μ X Y) (i j : Report)
    (he : volume μ (fun e => X e = i ∧ Y e = j) = (1 - n.p) / 2) : bit i = bit j := by
  by_contra ne
  rw [h.cell, ite_eq_right ne] at he
  linarith [n.small]

private theorem two_reports :
    ∀ a b : Report, a ≠ b → bit a = bit b → ∀ x : Report, (x = a ∨ x = b) ↔ bit x = bit a := by
  decide

private theorem leading_iff (r : Rows μ P X) (h : bit (r.order 0) = bit (r.order 1)) (e : E) :
    r.leading e ↔ bit (X e) = bit (r.order 0) :=
  two_reports _ _ (r.order.injective.ne (by decide)) h (X e)

/-- Equality at the two sides determines the event even on split copies
of a base world. -/
theorem agreement (r : Rows μ P X) (s : Rows μ P Y) (h : Table n μ X Y)
    (hr : Side.Saturated n r.toSide) (hs : Side.Saturated n s.toSide) :
    ∃ b, ∀ e, P e ↔ bit (X e) = b ∧ bit (Y e) = b := by
  have sub (e : E) (he : P e) : r.leading e ∧ s.leading e :=
    ⟨r.selected hr e he, s.selected hs e he⟩
  have mass : volume μ P = 2 * (1 - n.p) := by
    linarith only [r.total, hr.first, hr.second, hr.third, hr.fourth]
  have rev : volume μ (fun e => r.leading e ∧ s.leading e) ≤ volume μ P := by
    rw [r.rectangle]
    linarith only [mass, s.strip h (r.order 0), s.strip h (r.order 1)]
  have sat := volume_mono μ sub
  rw [r.rectangle, s.split_right, s.split_right] at sat
  have a := h.cap (r.order 0) (s.order 0)
  have b := h.cap (r.order 0) (s.order 1)
  have c := h.cap (r.order 1) (s.order 0)
  have d := h.cap (r.order 1) (s.order 1)
  have eq := matching h (r.order 0) (s.order 0) (by linarith only [sat, mass, a, b, c, d])
  have eq' := matching h (r.order 0) (s.order 1) (by linarith only [sat, mass, a, b, c, d])
  have eq'' := matching h (r.order 1) (s.order 0) (by linarith only [sat, mass, a, b, c, d])
  refine ⟨bit (s.order 0), fun e => ?_⟩
  have iff : P e ↔ r.leading e ∧ s.leading e := ⟨sub e, volume_exact sub rev e⟩
  rwa [r.leading_iff (eq.trans eq''.symm), s.leading_iff (eq.symm.trans eq'), eq] at iff

end Rows
end Rati.Condensation.NoisyParity.Converse
