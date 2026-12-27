/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCuts

/-!
# Tracking a class of a public transcript
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S T U A : Type} {s : I × J → S} {t : I × J → T} {w : I × J → U}
  {u : I → Bool} {v : J → Bool} {z : T}

/-- A label class of a prefix of the transcript, given by the two
sets of reports that have not yet left this branch. -/
def Silent (t : I × J → T) (u : I → Bool) (v : J → Bool) (z : T) :=
  ∀ i, t i = z ↔ u i.1 = false ∧ v i.2 = false

theorem Silent.swap (h : Silent t u v z) : Silent (t ∘ Prod.swap) v u z :=
  fun i => (h i.swap).trans and_comm

theorem Silent.read (h : Silent t u v z) (d : Function.FactorsThrough t s) : Reads s u v := by
  intro i e j k r
  have a : v j = false ↔ v k = false := by
    have x := d (show s (i,j) = s (i,k) from r)
    have b := h (i,j)
    have c := h (i,k)
    rw [x] at b
    simpa only [e,true_and] using b.symm.trans c
  cases p : v j <;> cases l : v k <;> simp_all only [Bool.true_eq_false,
    not_true_eq_false,iff_false,iff_true]

/-- Label all previous exits together. The remaining labels specify
the current message restricted to the surviving rows. -/
def group (u : I → Bool) (f : I → A) (i : I) :=
  if u i then none else some (Set.rangeFactorization f i)

theorem group_eq {f : I → A} {a : Set.range f} {i : I} :
    group u f i = some a ↔ u i = false ∧ f i = a.val := by
  cases e : u i <;> simp [group,e,Subtype.ext_iff,Set.rangeFactorization]

variable (f : T → I → A)
  (step : ∀ i j, w i = w j ↔ t i = t j ∧ f (t i) i.1 = f (t j) j.1)

include step in
theorem Silent.group_read (h : Silent t u v z) (d : Function.FactorsThrough w s) :
    Reads (s ∘ Prod.swap) v (group u (f z)) := by
  intro j e i k r
  obtain ⟨a,b⟩ := (step (i,j) (k,j)).mp (d r)
  by_cases p : t (i,j) = z
  · have l := ((h (i,j)).mp p).1
    have m := ((h (k,j)).mp (a.symm.trans p)).1
    rw [p,a.symm,p] at b
    simpa [group,l,m,Set.rangeFactorization] using b
  have l : u i = true := by
    cases g : u i
    · exact (p ((h (i,j)).mpr ⟨g,e⟩)).elim
    rfl
  have m : u k = true := by
    cases g : u k
    · exact (p (a.trans ((h (k,j)).mpr ⟨g,e⟩))).elim
    rfl
  simp [group,l,m]

theorem extends_group (u : I → Bool) (f : I → A) (a : Set.range f) :
    u ≤ miss (group u f) (some a) := by
  intro i
  cases e : u i
  · exact Bool.false_le _
  simp [miss,hit,group,e]

theorem group_miss (u : I → Bool) (f : I → A) (a : Set.range f) (i : I) :
    miss (group u f) (some a) i = false ↔ u i = false ∧ f i = a.val := by
  rw [← group_eq]
  by_cases e : group u f i = some a <;> simp [miss,hit,e]

include step in
theorem Silent.advance (h : Silent t u v z) (a : Set.range (f z))
    {i : I} {j : J} (l : miss (group u (f z)) (some a) i = false) (r : v j = false) :
    Silent w (miss (group u (f z)) (some a)) v (w (i,j)) := by
  obtain ⟨b,k⟩ := (group_miss _ _ _ _).mp l
  have e := (h (i,j)).mpr ⟨b,r⟩
  intro m
  rw [step,e,group_miss]
  constructor
  · rintro ⟨g,c⟩
    rw [g] at c
    exact ⟨⟨((h m).mp g).1,c.trans k⟩,((h m).mp g).2⟩
  rintro ⟨⟨p,q⟩,t⟩
  have g := (h m).mpr ⟨p,t⟩
  exact ⟨g,by rw [g]; exact q.trans k.symm⟩

end Rati.Condensation.NoisyParity.Masks.Interactive
