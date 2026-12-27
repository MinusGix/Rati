/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveBranch
import Rati.Condensation.TwoReaderTranscript

/-!
# Tracking an invariant through a complete transcript
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S T U A : Type} [Fintype I] [Fintype J] {R : ℝ → ℝ → Prop}
  {x : Axis I} {y : Axis J} {s : I × J → S} {t : I × J → T} {w : I × J → U}

/-- To follow a transcript it suffices to keep a predicate on the
two excluded widths. The majority and extension arguments can use
different entropy estimates for different sources. -/
structure Keeps (x : Axis I) (y : Axis J) (s : I × J → S) (R : ℝ → ℝ → Prop) : Prop where
  small : ∀ {a b}, R a b → a ≤ 1 ∧ b ≤ 1
  popular : ∀ {u v}, Path x y s u v → R (width x u) (width y v) →
    ∀ {B : Type} [Finite B] (f : I → B) (z : B),
    2*x.marginal.mass f z = width x u → Reads (s ∘ Prod.swap) v f →
      ∃ l, 1 / 2 < x.marginal.mass f l
  extend : ∀ {u v a}, Path x y s u v → R (width x u) (width y v) →
    u ≤ a → width x a ≤ 1 → Reads s a v → Reads (s ∘ Prod.swap) v a →
      R (width x a) (width y v)

def Reaches (x : Axis I) (y : Axis J) (s : I × J → S) (t : I × J → T) (R : ℝ → ℝ → Prop) :=
  ∃ (u : I → Bool) (v : J → Bool) (z : T), Silent t u v z ∧ Path x y s u v ∧
    R (width x u) (width y v)

theorem Reaches.swap (h : Reaches x y s t R) :
    Reaches y x (s ∘ Prod.swap) (t ∘ Prod.swap) (flip R) := by
  obtain ⟨u,v,z,c,m,b⟩ := h
  exact ⟨v,u,z,c.swap,m.swap,b⟩

private theorem group_size (u : I → Bool) (f : I → A) :
    2*x.marginal.mass (group u f) none = width x u := by
  rw [width_eq,Law.mass,Law.mass]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases g : u i <;> simp [group,g]

theorem Reaches.step (h : Reaches x y s t R) (p : Keeps x y s R)
    (f : T → I → A) (append : ∀ i j, w i = w j ↔ t i = t j ∧ f (t i) i.1 = f (t j) j.1)
    (d : Function.FactorsThrough w s) : Reaches x y s w R := by
  obtain ⟨u,v,z,c,m,b⟩ := h
  obtain ⟨a,k⟩ := p.small b
  have eq := group_size (x := x) u (f z)
  obtain ⟨l,g⟩ := p.popular m b _ none eq (c.group_read f append d)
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
    exact ⟨u',v,w (i,j),c',m.next (extends_group u (f z) l) (c'.read d)
      (c'.swap.read fun _ _ h => d h),p.extend m b (extends_group u (f z) l) e (c'.read d)
      (c'.swap.read fun _ _ h => d h)⟩

/-- Follow majority labels inductively, swapping the roles of the
two reports whenever the sender changes. -/
theorem reaches {d : ℕ} (zero : R 0 0) (p : Keeps x y s R)
    (p' : Keeps y x (s ∘ Prod.swap) (flip R))
    (h : Transcript d t) (k : Function.FactorsThrough t s) :
    Reaches x y s t R := by
  induction h with
  | @stop _ T t h =>
    obtain ⟨i⟩ := x.marginal.nonempty
    obtain ⟨j⟩ := y.marginal.nonempty
    refine ⟨fun _ => false,fun _ => false,t (i,j),fun w =>
      iff_of_true (h w _) ⟨rfl,rfl⟩,Path.start _ _ _,?_⟩
    simp only [width_eq,Law.mass,Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,mul_zero]
    exact zero
  | left _ f e ih =>
    have a := ih fun _ _ u => ((e _ _).mp (k u)).1
    exact a.step p f e k
  | right _ g e ih =>
    have a := ih fun _ _ u => ((e _ _).mp (k u)).1
    exact (a.swap.step p' g (w := _ ∘ Prod.swap)
      (fun i j => e i.swap j.swap) (fun _ _ h => k h)).swap

end Rati.Condensation.NoisyParity.Masks.Interactive
