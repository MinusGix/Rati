/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueMajority
import Rati.Condensation.TwoReaderRectangle
import Rati.Condensation.ParityMarked

/-!
# Equality forces the transcript to retain just the two ordered tests
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local Parallel TwoReader

variable {I J S : Type} [Fintype I] [Fintype J] (n : Noise) (x : Axis I) (y : Axis J)
  {s : I × J → S} {u : I → Bool} {v : J → Bool} {q r : ℝ}

omit [Fintype I] [Fintype J] in
theorem rectangular (u : I → Bool) (v : J → Bool) : Rectangular (flags u v) := by
  intro w z e
  simp only [flags,Local.reply,Prod.mk.injEq] at e ⊢
  exact ⟨trivial,e.2.trans (by rw [e.1])⟩

omit [Fintype I] [Fintype J] in
theorem complement (u : I → Bool) (v : J → Bool) (w z : I × J) :
    flags u v w = flags u v z ↔ flags u (fun j => !v j) w = flags u (fun j => !v j) z := by
  cases a : u w.1 <;> cases b : u z.1 <;> simp [flags,Local.reply,a,b]

theorem aligned_costs
    (h : Aligned q r (rate x u false) (rate x u true) (rate y v false) (rate y v true)) :
    tableCosts n x y (flags u v) = prices n q r := by
  have a : single n.p q 0 = single n.p 0 q := by unfold Local.single; ring
  have b : follow n.p q 0 r 0 = follow n.p 0 q 0 r := by unfold follow; ring
  have c : messageH n.p q 0 r 0 = messageH n.p 0 q 0 r := by
    simp [messageH,mass,add_comm ((1-q) * mix n.p r 0)]
  have d := residual_pure n.p q r
  rw [residual_eq,single_pure,follow_pure] at d
  simp only [tableCosts,Local.given_left,Local.given_right,Local.H_eq,prices]
  rcases h with ⟨e,f,g,k⟩|⟨e,f,g,k⟩ <;>
    simp only [e,f,g,k,a,b,c,single_pure,follow_pure,d]

/-- If the dialogue retains at least the two ordered tests and the
singleton budgets have no slack, no further split is possible. -/
theorem rigid (l : width x u ≤ 1) (k : width y v ≤ 1)
    (split : Function.FactorsThrough (flags u v) s)
    (a : (tableCosts n x y s).1 ≤ Priority.left n.p (width x u) (width y v))
    (b : (tableCosts n x y s).2.1 ≤ side n.p (width x u)) :
    ∀ w z, s w = s z ↔ flags u v w = flags u v z := by
  have c := small_first n (rate_mem _ _ _).1 (rate_mem _ _ _).1 l
    (rate_mem _ _ _).1 (rate_mem _ _ _).1 k
  have i := c.1
  have j := c.2.1
  rw [← Local.given_left] at i
  rw [← Local.given_right n x y u v] at j
  have eq := (rectangular u v).rigid (Axis.table n x y) split (a.trans i) (b.trans j)
  exact fun _ _ => ⟨fun e => split e,fun e => eq e⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
