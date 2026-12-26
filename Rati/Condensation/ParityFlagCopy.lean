/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagReply
import Rati.Condensation.ParityFlagTables

/-!
# Equality when the column reader is unchanged

The gain in predicting a column flag is bounded by the cost of the
message. If this holds with equality on a smaller table and its joint
law with the column is preserved, it also holds on the original table.
Equality allows a label to be moved between rows on its entire support.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {I J K S : Type} [Fintype I] [Fintype J] [Fintype K]
    {x : Axis I} {y : Axis J} {z : Axis K} {s : I × J → S} {t : K × J → S}

/-- Two tables have the same joint distribution of message and column. -/
def ColumnLaw (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S)
    (z : Axis K) (t : K × J → S) :=
  (Axis.table n x y).SameLaw (fun w => (s w,w.2)) (Axis.table n z y) (fun w => (t w,w.2))

namespace ColumnLaw

theorem match_label (h : ColumnLaw n x y s z t) (i : I) (j : J) :
    ∃ k, s (i,j) = t (k,j) := by
  obtain ⟨⟨k,l⟩,eq⟩ := Law.SameLaw.realize h (i,j)
  obtain ⟨a,b⟩ : t (k,l) = s (i,j) ∧ l = j := Prod.mk.inj eq
  subst l
  exact ⟨k,a.symm⟩

theorem match_back (h : ColumnLaw n x y s z t) (k : K) (j : J) :
    ∃ i, t (k,j) = s (i,j) :=
  match_label (Law.SameLaw.symm h) k j

theorem labels (h : ColumnLaw n x y s z t) :
    (Axis.table n x y).SameLaw s (Axis.table n z y) t := Law.SameLaw.map h Prod.fst

theorem conditional (h : ColumnLaw n x y s z t) (v : J → Bool) :
    (Axis.table n x y).given (v ∘ Prod.snd) s = (Axis.table n z y).given (v ∘ Prod.snd) t :=
  congrArg₂ (· - ·) (Law.SameLaw.map h (fun w => (v w.2,w.1))).entropy h.labels.entropy

/-- The inequality becomes an identity, and the flag and the row can be
spliced freely over the label. -/
private theorem equality {E X V : Type} [Fintype E] (μ : Law E) (f : E → S) (u : E → X)
    (v : E → V) (le : μ.given f u + μ.given v f ≤ μ.given v u) :
    Function.FactorsThrough f (fun w => (v w,u w)) ∧
      μ.Independent (fun w => (v w,f w)) (fun w => (f w,u w)) f := by
  have ref := μ.given_refinement v (f := f) (g := fun w => (f w,u w))
    (fun _ _ eq => congrArg Prod.fst eq)
  have nn : 0 ≤ μ.given f (fun w => (v w,u w)) :=
    sub_nonneg.mpr (μ.H_mono (fun _ _ eq => congrArg Prod.snd eq))
  have rule : μ.given f u + μ.given v (fun w => (f w,u w)) =
      μ.given v u + μ.given f (fun w => (v w,u w)) := by
    have eq : μ.H (fun w => (v w,f w,u w)) = μ.H (fun w => (f w,v w,u w)) :=
      μ.H_congr (by simp [and_left_comm])
    unfold Law.given
    rw [eq]
    ring
  exact ⟨(μ.given_zero_iff _ _).mp (by linarith only [le,nn,ref.1,rule]),
    ref.2.mp (by linarith only [le,nn,ref.1,rule])⟩

theorem copy (h : ColumnLaw n x y s z t) (v : J → Bool)
    (le : (Axis.table n x y).given s Prod.fst ≤ (Axis.table n z y).given t Prod.fst)
    (tight : (Axis.table n z y).given (v ∘ Prod.snd) Prod.fst =
      (Axis.table n z y).given t Prod.fst + (Axis.table n z y).given (v ∘ Prod.snd) t) :
    (∀ i j l, v j = v l → s (i,j) = s (i,l)) ∧
    (∀ i k j l, s (i,j) = s (k,l) → s (i,j) = s (k,j)) := by
  have bound : (Axis.table n x y).given s Prod.fst + (Axis.table n x y).given (v ∘ Prod.snd) s ≤
      (Axis.table n x y).given (v ∘ Prod.snd) Prod.fst := by
    rw [h.conditional,Local.flag_given,← Local.flag_given n z y v,tight]
    exact add_le_add_left le _
  obtain ⟨read,ind⟩ := equality _ _ _ _ bound
  refine ⟨fun i j l eq => read (Prod.ext eq rfl),?_⟩
  intro i k j l eq
  obtain ⟨⟨a,b⟩,p,q⟩ := ind.splice (x := (i,j)) (y := (k,l)) eq
  have row : a = k := congrArg Prod.snd q
  have val : v j = v b := congrArg Prod.fst p
  subst a
  exact (congrArg Prod.snd p).trans (read (Prod.ext val.symm rfl))

end ColumnLaw

end Rati.Condensation.NoisyParity.Masks.Weak
