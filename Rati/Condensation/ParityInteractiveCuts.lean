/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveMajority

/-!
# First crossings along a branch of the transcript
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S : Type} [Fintype I] [Fintype J] {n : Noise}
  {x : Axis I} {y : Axis J} {s : I × J → S} {u a : I → Bool} {v : J → Bool} {q r : ℝ}

/-- Two consecutive cuts on a branch. The first side crosses α
while the second side has not yet reached β. The final transcript
can still read both the earlier and the later mark where needed. -/
def Crosses (x : Axis I) (y : Axis J) (s : I × J → S)
    (u : I → Bool) (v : J → Bool) (α β : ℝ) : Prop :=
  ∃ a c b, a ≤ c ∧ c ≤ u ∧ b ≤ v ∧ width x a ≤ α ∧ α ≤ width x c ∧ width y b ≤ β ∧
    Reads s a b ∧ Reads (s ∘ Prod.swap) b c

/-- Information retained along a single history. Every pair of
positive thresholds reached so far has a first crossing. -/
structure Path (x : Axis I) (y : Axis J) (s : I × J → S)
    (u : I → Bool) (v : J → Bool) : Prop where
  fst : Reads s u v
  snd : Reads (s ∘ Prod.swap) v u
  cuts : ∀ α β, 0 < α → 0 < β → (α ≤ width x u ∨ β ≤ width y v) →
    Crosses x y s u v α β ∨ Crosses y x (s ∘ Prod.swap) v u β α

theorem Path.swap (h : Path x y s u v) : Path y x (s ∘ Prod.swap) v u :=
  ⟨h.snd,h.fst,fun α β i j k => (h.cuts β α j i k.symm).symm⟩

theorem Path.start (x : Axis I) (y : Axis J) (s : I × J → S) :
    Path x y s (fun _ => false) (fun _ => false) := by
  refine ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,?_⟩
  intro α β i j k
  simp [width_eq,Law.mass,i.not_ge,j.not_ge] at k

theorem Path.next (h : Path x y s u v) (m : u ≤ a)
    (l : Reads s a v) (k : Reads (s ∘ Prod.swap) v a) : Path x y s a v := by
  refine ⟨l,k,?_⟩
  intro α β i j t
  by_cases old : α ≤ width x u ∨ β ≤ width y v
  · rcases h.cuts α β i j old with ⟨b,c,d,e,f,g,r⟩|⟨b,c,d,e,f,g,r⟩
    · exact .inl ⟨b,c,d,e,f.trans m,g,r⟩
    exact .inr ⟨b,c,d,e,f,g.trans m,r⟩
  push Not at old
  exact .inl ⟨u,a,v,m,le_rfl,le_rfl,old.1.le,t.resolve_right old.2.not_ge,old.2.le,h.fst,k⟩

variable [Finite S]

theorem Crosses.bound (k : Crosses x y s u v (width x u / 2) (width y v / 2))
    (p : Target n q r) (cheap : Counterexample n x y s)
    (h : Path x y s u v) (a : q < width x u) (b : q < width y v)
    (i : width x u ≤ 1 / 3) (j : width y v ≤ 1 / 3) : width x u + width y v < q + r := by
  obtain ⟨l,c,d,e,f,g,a',c',d',l₁,l₂⟩ := k
  have m : width x u ≤ 1 := by linarith only [i]
  have w : width y v ≤ 1 := by linarith only [j]
  exact p.pivot a b.le i j a' c' (width_le x f) (width_nonneg y d) d'
    (first_cheap cheap m w h.fst) (layers_cheap cheap (e.trans f) g m w l₁ h.fst)
    (layers_cheap cheap.swap g f w m l₂ h.snd)

/-- Neither side can approach the short reply rate from above.
The two widths also satisfy a stronger joint budget. -/
structure Narrow (q r a b : ℝ) : Prop where
  fst : a < r
  snd : b < r
  sum : a + b < q + r

theorem Narrow.swap {a b : ℝ} (k : Narrow q r a b) : Narrow q r b a :=
  ⟨k.snd,k.fst,by rw [add_comm]; exact k.sum⟩

theorem Path.bound (h : Path x y s u v) (p : Target n q r)
    (cheap : Counterexample n x y s)
    (i : width x u < r) (j : width y v < r) : Narrow q r (width x u) (width y v) := by
  refine ⟨i,j,?_⟩
  rcases le_or_gt (width x u) q with l|a
  · exact add_lt_add_of_le_of_lt l j
  rcases le_or_gt (width y v) q with l|b
  · linarith only [i,l]
  rcases h.cuts (width x u / 2) (width y v / 2) (by linarith only [p.pos,a])
    (by linarith only [p.pos,b]) (.inl (by linarith only [p.pos,a])) with k|k
  · exact k.bound p cheap h a b (i.le.trans p.small) (j.le.trans p.small)
  rw [add_comm]
  exact k.bound p cheap.swap h.swap b a (j.le.trans p.small) (i.le.trans p.small)

theorem Path.advance (h : Path x y s u v) (p : Target n q r)
    (cheap : Counterexample n x y s)
    (small : Narrow q r (width x u) (width y v)) (m : u ≤ a)
    (k : width x a ≤ 1) (l : Reads s a v) (j : Reads (s ∘ Prod.swap) v a) :
    Path x y s a v ∧ Narrow q r (width x a) (width y v) := by
  have i := small.fst.le.trans p.small
  have b := small.snd.le.trans p.small
  have z : width y v ≤ 1 := by linarith only [b]
  have old := first_cheap cheap (by linarith only [i]) z h.fst
  have step := layers_cheap cheap.swap le_rfl m z k h.snd j
  have w : width x a < r := by
    by_contra! l
    obtain ⟨u0,t⟩ := p.jump_only (width_nonneg x u) small.fst k b small.sum.le old step l
    have e : miss a false = a := by
      funext j
      cases e : a j <;> simp [miss,hit,e]
    exact cheap.swap.exhausted p t u0 h.fst j (.inr ⟨false,by rwa [e],by rwa [e]⟩)
  have next := h.next m l j
  exact ⟨next,next.bound p cheap w small.snd⟩

end Rati.Condensation.NoisyParity.Masks.Interactive
