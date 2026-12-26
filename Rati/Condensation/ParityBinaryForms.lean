/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryArms
import Rati.Condensation.ParityBinaryAttainment

/-!
# Necessity of the three common binary messages

The marked row and column cannot have the same label off their
intersection. Put first the row whose opposite column is constant
away from that cell. Its remaining test has just three choices.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Priority.Diagonal TwoReader

section
variable {n : Noise} {μ : Law Bool} {S : Type} [Fintype S] {i j : Report}
    {T : Channel n Report Report S} {g : World Bool Bool → S}

namespace Channel.Tight

variable (t : T.Tight (bias n / 2) i i) (high : crossing.p ≤ n.p)
    (l : T.x = Axis.ofMask μ) (r : T.y = Axis.ofMask μ)
    (d : T.Reads g) (x : T.cost ≤ value n) (y : T.swap.cost ≤ value n)
include t high l r d x y

private theorem ordered {a : Report} (ha : a.2 ≠ i.2) (ne : g (i, i) ≠ g (a, i)) :
    ∃ m : Mode, ∀ w z, g w = g z ↔ announce i m w = announce i m z := by
  have u : a ≠ i := fun e => ha (congrArg Prod.snd e)
  have off {v : Report} (h : v ≠ i) : g (v, i) = g (a, i) :=
    t.flip.uncut high l d.flip y ha ne h
  have apart (v : Report) : g (i, v) ≠ g (a, i) := by
    by_cases e : v = i
    · rwa [e]
    exact t.separate d u e
  have live (v : Report) : g (i, v) ≠ T.z := fun h => ((t.silent d _ _).mp h).1 rfl
  have col : g (a, i) ≠ T.z := fun h => ((t.silent d _ _).mp h).2 rfl
  obtain ⟨m,eq⟩ := t.row high r d x
  refine ⟨m,?_⟩
  rintro ⟨p,q⟩ ⟨v,w⟩
  have rest {k : Report} (e : k ≠ i) (b : Report) :
      g (k, b) = if b = i then g (a,i) else T.z := by
    split
    · subst b
      exact off e
    exact (t.silent d _ _).mpr ⟨e,by assumption⟩
  by_cases hp : p = i <;> by_cases hv : v = i
  · simp [hp,hv,announce,eq]
  · rw [rest hv]
    by_cases hw : w = i <;> simp [announce,hp,hv,hw,apart,live]
  · rw [rest hp]
    by_cases hq : q = i <;> simp [announce,hp,hv,hq,Ne.symm (apart w),Ne.symm (live w)]
  rw [rest hp,rest hv]
  by_cases hq : q = i <;> by_cases hw : w = i <;> simp [announce,hp,hv,hq,hw,col,Ne.symm col]

theorem messages :
    ∃ (m : Mode) (b : Bool), ∀ w z, g w = g z ↔
      announce i m (turn b w) = announce i m (turn b z) := by
  let a : Report := (i.1,!i.2)
  have h : a.2 ≠ i.2 := by simp [a]
  by_cases e : g (i, i) = g (a, i)
  · have u : a ≠ i := fun eq => h (congrArg Prod.snd eq)
    have k : g (i, i) ≠ g (i, a) := fun eq => t.separate d u u (eq.symm.trans e)
    obtain ⟨m,same⟩ := t.flip.ordered high r l d.flip y x h k
    exact ⟨m,true,fun w z => same w.swap z.swap⟩
  obtain ⟨m,same⟩ := t.ordered high l r d x y h e
  exact ⟨m,false,same⟩

end Channel.Tight
end

variable {n : Noise} {μ : Law Bool} {E S : Type} [Fintype E]
    {ρ : Law E} {proj : E → World Bool Bool} {s : E → S}

theorem form_of_heavy (high : crossing.p ≤ n.p) (push : ρ.Push (law n μ μ) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ value n) (heavy : Rise.Heavy n ρ s) :
    Form n μ proj s := by
  let := Fintype.ofFinite (Set.range s)
  rw [objective_range ρ _ s] at cheap
  obtain ⟨T,h⟩ := attainment high push cheap heavy.range
  obtain ⟨i,j,t⟩ := h.tight
  obtain rfl := t.coincident high h.left h.right
  obtain ⟨g,d⟩ := Channel.reads_of_room t.room
  have costs := h.costs.trans_le cheap
  rw [max_le_iff,max_le_iff] at costs
  obtain ⟨m,b,k⟩ := t.messages high h.left h.right d costs.1.1 costs.1.2
  refine ⟨i,t.face h.left,m,b,fun w z => ?_⟩
  rw [← k]
  have eq := d.record h.law
  change _ ↔ (g ∘ proj) w = (g ∘ proj) z
  rw [← eq]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

end Rati.Condensation.NoisyParity.Masks.Binary
