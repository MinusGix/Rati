/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractivePathRules

/-!
# A converse for an arbitrary number of retained messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S T U A : Type} [Fintype I] [Fintype J] {n : Noise} {q r : ℝ}
  {x : Axis I} {y : Axis J} {s : I × J → S} {t : I × J → T} {w : I × J → U}

/-- A prefix has a surviving label whose history can be read from
the final transcript. The excluded widths meet all three bounds. -/
abbrev Survives (x : Axis I) (y : Axis J) (s : I × J → S) (t : I × J → T) (q r : ℝ) :=
  Reaches x y s t (Narrow q r)

private theorem symmetric : flip (Narrow q r) = Narrow q r := by
  funext a b
  exact propext ⟨Narrow.swap,Narrow.swap⟩

theorem Survives.swap (h : Survives x y s t q r) :
    Survives y x (s ∘ Prod.swap) (t ∘ Prod.swap) q r :=
  by simpa only [Survives,symmetric] using Reaches.swap h

variable [Finite S]

theorem retains (p : Target n q r) (cheap : Axis.cost n x y s < Dialogue.value n) :
    Keeps x y s (Narrow q r) where
  small b := ⟨b.fst.le.trans (p.small.trans (by norm_num)),
    b.snd.le.trans (p.small.trans (by norm_num))⟩
  popular m b := majority p cheap (b.fst.le.trans p.small) (b.snd.le.trans p.small) m.fst
  extend m b i j k l := (m.advance p cheap b i j k l).2

theorem Survives.step (h : Survives x y s t q r)
    (p : Target n q r) (cheap : Axis.cost n x y s < Dialogue.value n)
    (f : T → I → A) (append : ∀ i j, w i = w j ↔ t i = t j ∧ f (t i) i.1 = f (t j) j.1)
    (d : Function.FactorsThrough w s) : Survives x y s w q r :=
  Reaches.step h (retains p cheap) f append d

/-- The assumption of a strict price improvement forces a path of
majority labels through every prefix. A step written by the other
sender uses exactly the same argument with the axes swapped. -/
theorem survives {d : ℕ} (p : Target n q r)
    (cheap : Axis.cost n x y s < Dialogue.value n)
    (h : Transcript d t) (k : Function.FactorsThrough t s) :
    Survives x y s t q r := by
  have e := p.pos.trans p.ordered
  exact reaches (R := Narrow q r) ⟨e,e,add_le_add p.pos.le e.le⟩ (retains p cheap)
    (by rw [symmetric]; exact retains p (flipped cheap)) h k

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
