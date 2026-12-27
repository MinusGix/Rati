/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveBranch
import Rati.Condensation.TwoReaderTranscript

/-!
# A converse for an arbitrary number of retained messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S T U A : Type} [Fintype I] [Fintype J] {n : Noise} {q r : ℝ}
  {x : Axis I} {y : Axis J} {s : I × J → S} {t : I × J → T} {w : I × J → U}

/-- A prefix t has a surviving label with a history readable from
the complete transcript s. The excluded widths meet all three bounds. -/
def Survives (x : Axis I) (y : Axis J) (s : I × J → S) (t : I × J → T) (q r : ℝ) : Prop :=
  ∃ (u : I → Bool) (v : J → Bool) (z : T), Silent t u v z ∧ Path x y s u v ∧
    Narrow q r (width x u) (width y v)

theorem Survives.swap (h : Survives x y s t q r) :
    Survives y x (s ∘ Prod.swap) (t ∘ Prod.swap) q r := by
  obtain ⟨u,v,z,c,m,b⟩ := h
  exact ⟨v,u,z,c.swap,m.swap,b.swap⟩

private theorem group_size (u : I → Bool) (f : I → A) :
    2*x.marginal.mass (group u f) none = width x u := by
  rw [width_eq,Law.mass,Law.mass]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases g : u i <;> simp [group,g]

variable [Finite S]

theorem Survives.step (h : Survives x y s t q r)
    (p : Target n q r) (cheap : Axis.cost n x y s < Dialogue.value n)
    (f : T → I → A) (append : ∀ i j, w i = w j ↔ t i = t j ∧ f (t i) i.1 = f (t j) j.1)
    (d : Function.FactorsThrough w s) : Survives x y s w q r := by
  obtain ⟨u,v,z,c,m,b⟩ := h
  have a := b.fst.le.trans p.small
  have k := b.snd.le.trans p.small
  have eq := group_size (x := x) u (f z)
  obtain ⟨l,g⟩ := majority p cheap a k m.fst _ none eq (c.group_read f append d)
  cases l with
  | none => linarith only [a,eq,g]
  | some l =>
    let u' := miss (group u (f z)) (some l)
    have e : width x u' ≤ 1 := by
      rw [miss_mass]
      linarith only [g]
    obtain ⟨i,i'⟩ := free x u' (by linarith only [e])
    obtain ⟨j,j'⟩ := free y v (by linarith only [k])
    have c' := c.advance f append l i' j'
    exact ⟨u',v,w (i,j),c',m.advance p cheap b (extends_group u (f z) l) e
      (c'.read d) (c'.swap.read fun _ _ h => d h)⟩

/-- The assumption of a strict price improvement forces a path of
majority labels through every prefix. A step written by the other
sender uses exactly the same argument with the axes swapped. -/
theorem survives {d : ℕ} (p : Target n q r)
    (cheap : Axis.cost n x y s < Dialogue.value n)
    (h : Transcript d t) (k : Function.FactorsThrough t s) :
    Survives x y s t q r := by
  induction h with
  | @stop _ T t h =>
    obtain ⟨i⟩ := x.marginal.nonempty
    obtain ⟨j⟩ := y.marginal.nonempty
    refine ⟨fun _ => false,fun _ => false,t (i,j),fun w =>
      iff_of_true (h w _) ⟨rfl,rfl⟩,Path.start _ _ _,?_⟩
    simp only [width_eq,Law.mass,Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,mul_zero]
    exact ⟨p.pos.trans p.ordered,p.pos.trans p.ordered,add_le_add p.pos.le
      (p.pos.trans p.ordered).le⟩
  | left _ f e ih =>
    have a := ih fun _ _ u => ((e _ _).mp (k u)).1
    exact a.step p cheap f e k
  | right _ g e ih =>
    have a := ih fun _ _ u => ((e _ _).mp (k u)).1
    exact (a.swap.step p (flipped cheap) g (w := _ ∘ Prod.swap)
      (fun i j => e i.swap j.swap) (fun _ _ h => k h)).swap

/-- One reply is a lower bound on every finite public conversation,
on arbitrary finite axes with any number of public labels. -/
theorem converse {d : ℕ} (h : Transcript d s) :
    Dialogue.value n ≤ Axis.cost n x y s := by
  by_contra! cheap
  obtain ⟨u,v,z,c,_,b⟩ := survives (target n) cheap h fun _ _ e => e
  have p := target n
  have a := p.silent b.fst.le b.snd.le b.sum
  exact cheap.not_ge (a.trans (final_bound x y n
    (b.fst.le.trans (p.small.trans (by norm_num)))
    (b.snd.le.trans (p.small.trans (by norm_num))) c))

end Rati.Condensation.NoisyParity.Masks.Interactive
