/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveAccount
import Rati.Condensation.ParityInteractiveTarget
import Rati.Condensation.TwoReaderTranscript

/-!
# A tight pair of public messages leaves no room for another distinction
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S B : Type} [Fintype I] [Fintype J] {n : Noise}
  {x : Axis I} {y : Axis J} {s : I × J → S} {u : I → Bool} {v : J → Bool}
  {q r : ℝ}

/-- A counterexample to the sharp lower bound or to its equality
case. At equality the partition must come from a public transcript
and fail to admit a two-message implementation. -/
structure Counterexample (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) : Prop where
  cheap : Axis.cost n x y s ≤ Dialogue.value n
  tie : Axis.cost n x y s = Dialogue.value n → Rectangular s ∧ ¬ Transcript 2 s

theorem Counterexample.strict (k : Axis.cost n x y s < Dialogue.value n) :
    Counterexample n x y s := ⟨k.le,fun h => False.elim (k.ne h)⟩

theorem Counterexample.swap (h : Counterexample n x y s) :
    Counterexample n y x (s ∘ Prod.swap) where
  cheap := (Axis.cost_swap _ _ _ _).trans_le h.cheap
  tie e := by
    obtain ⟨r,l⟩ := h.tie ((Axis.cost_swap _ _ _ _).symm.trans e)
    exact ⟨fun a b k => k.trans (r b.swap a.swap k.symm),fun f => l f.swap⟩

private theorem zero_width (h : width x u = 0) (i : I) : u i = false := by
  rw [width_eq] at h
  by_contra! m
  have e := x.marginal.mass_pos u i
  rw [Bool.eq_true_of_not_eq_false m] at e
  linarith only [e,h]

omit [Fintype I] in
/-- If the first speaker has reached the short target and the
other has not started, the final transcript must keep the first
mark and the entire next reply on a miss. -/
private theorem coarser {f : J → B} (z : B) (h : Rectangular s)
    (v0 : width y v = 0) (m : Reads (s ∘ Prod.swap) v u) (k : Reads s u f) :
    Function.FactorsThrough (talk u (fun a j => if a then z else f j)) s := by
  intro w t e
  have a := h w t e
  have b : u w.1 = u t.1 := m t.2 (zero_width v0 _) (a.symm.trans e)
  simp only [talk,Prod.mk.injEq]
  refine ⟨b,?_⟩
  rw [← b]
  cases l : u w.1
  · exact k w.1 l a
  rfl

variable [Finite S] [Finite B]

/-- The first mark alone exhausts one singleton budget. If the
reply exhausts the other, the rectangular exchange cannot admit
any further refinement at this price. -/
theorem Counterexample.exhausted (bad : Counterexample n x y s)
    (p : Target n q r) (u1 : width x u = q) (v0 : width y v = 0)
    (m : Reads (s ∘ Prod.swap) v u) {f : J → B} (k : Reads s u f)
    (reply : (∀ z, y.marginal.mass f z ≤ 1 / 2) ∨
      ∃ z, r ≤ width y (miss f z) ∧ width y (miss f z) ≤ 1) : False := by
  have hq : q ≤ 1 := by linarith only [p.ordered,p.small]
  have hu := u1.trans_le hq
  have a := layer_le n y x le_rfl le_rfl (show width y v ≤ 1 by rw [v0]; norm_num) hu m m
  simp only [v0,u1,layer,sub_self,zero_mul,min_eq_right p.pos.le,mul_zero,add_zero,
    left_zero,p.first] at a
  have e := (cost_fst n y x (s ∘ Prod.swap)).trans_eq (Axis.cost_swap n y x s)
  obtain ⟨rect,long⟩ := bad.tie (bad.cheap.antisymm (by linarith only [a,e]))
  obtain ⟨j⟩ := y.marginal.nonempty
  let g := fun (b : Bool) (i : J) => if b then f j else f i
  have d : g false = f := rfl
  have z : miss u false = u := by
    funext i
    cases h : u i <;> simp [miss,hit,h]
  have lo : width x (miss u false) ≤ 1 := by rwa [z]
  have left : Dialogue.value n ≤ (tableCosts n x y (talk u g)).1 := by
    rcases reply with h|⟨t,hi,h⟩
    · have c := full_after n x y u g false (by rwa [d])
      rw [z,u1] at c
      exact p.full.trans c
    have c := focus_cost n x y u g false t lo (by rwa [d])
    rw [d,z,u1] at c
    exact (p.late hi h).trans c
  have right := (miss_charge n x y u false lo).trans_eq (second_cost n x y u g).symm
  rw [z,u1,p.first] at right
  have pair : Transcript 2 (talk u g) := .exchange u g fun _ _ => Iff.rfl
  have keep : Function.FactorsThrough (talk u g) s := coarser (f j) rect v0 m k
  have back := pair.rectangular.rigid (Axis.table n x y) keep
    ((cost_fst n x y s).trans (bad.cheap.trans left))
    ((cost_snd n x y s).trans (bad.cheap.trans right))
  exact long (pair.rename fun _ _ => ⟨fun e => keep e,fun e => back e⟩)

end Rati.Condensation.NoisyParity.Masks.Interactive
