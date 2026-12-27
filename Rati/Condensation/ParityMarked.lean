/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalRule

/-!
# Ordered tests of the same bit and the number of realized labels
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Local
open Real Set Priority

variable {I J S T : Type} [Fintype I] [Fintype J]
  {x : Axis I} {y : Axis J} {s : I × J → S} {t : I × J → T} {q r : ℝ}

/-- A partition, up to arbitrary relabeling. The first test wins
whenever both tests fire. -/
def Marked (x : Axis I) (y : Axis J) (s : I × J → S) (q r : ℝ) : Prop :=
  ∃ (u : I → Bool) (v : J → Bool),
    Aligned q r (rate x u false) (rate x u true) (rate y v false) (rate y v true) ∧
    ∀ w z, s w = s z ↔ flags u v w = flags u v z

theorem tableCosts_congr (n : Noise) (x : Axis I) (y : Axis J) (h : ∀ w z, s w = s z ↔ t w = t z) :
    tableCosts n x y s = tableCosts n x y t := by
  have g {A : Type} (f : I × J → A) :
      (Axis.table n x y).given s f = (Axis.table n x y).given t f :=
    congrArg (· - (Axis.table n x y).H f) ((Axis.table n x y).H_congr (by simp [h]))
  simp only [tableCosts,g,(Axis.table n x y).H_congr h]

private theorem both_values (x : Axis I) (u : I → Bool)
    (small : 0 < Local.rate x u false + Local.rate x u true ∧
      Local.rate x u false + Local.rate x u true < 2) :
    (∃ i, u i = false) ∧ (∃ i, u i = true) := by
  have hit (v : I → Bool) (pos : 0 < Local.rate x v false + Local.rate x v true) :
      ∃ i, v i = true := by
    by_contra! none
    have zero (b : Bool) : Local.rate x v b = 0 := by
      unfold Local.rate Law.mass
      simp [none]
    simp [zero] at pos
  have q := hit (fun i => !u i) (by
    rw [Local.rate_compl,Local.rate_compl]
    linarith only [small.2])
  exact ⟨by simpa using q,hit u small.1⟩

theorem Marked.labels (h : Marked x y s q r)
    (l : q ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) 1) : (range s).ncard = 3 := by
  obtain ⟨u,v,aligned,same⟩ := h
  obtain ⟨⟨i,off⟩,⟨k,on⟩⟩ := both_values x u (by
    rcases aligned with ⟨a,b,_,_⟩|⟨b,a,_,_⟩ <;> constructor <;> linarith only [a,b,l.1,l.2])
  obtain ⟨⟨j,no⟩,⟨l,yes⟩⟩ := both_values y v (by
    rcases aligned with ⟨_,_,a,b⟩|⟨_,_,b,a⟩ <;> constructor <;> linarith only [a,b,hr.1,hr.2])
  have e : range s = {s (i, j),s (i, l),s (k, j)} := by
    ext z
    simp only [mem_range,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨⟨a,b⟩,rfl⟩
      cases f : u a <;> cases g : v b <;>
        simp [same,Local.flags,Local.reply,off,on,no,yes,f,g]
    · rintro (rfl|rfl|rfl) <;> exact ⟨_,rfl⟩
  rw [e,ncard_insert_of_notMem (by simp [same,Local.flags,Local.reply,off,on,no,yes]),
    ncard_pair (by simp [same,Local.flags,off,on])]

theorem Marked.labelsOn {E : Type} {f : E → I × J} {u : E → T}
    (h : Marked x y s q r) (l : q ∈ Ioc (0 : ℝ) 1) (k : r ∈ Ioc (0 : ℝ) 1)
    (onto : Function.Surjective f) (same : ∀ a b, u a = u b ↔ s (f a) = s (f b)) :
    (range u).ncard = 3 := by
  choose g hg using onto
  have e : range u = range (u ∘ g) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f i,(same _ _).mpr (by rw [hg])⟩
    rintro ⟨i,rfl⟩
    exact ⟨g i,rfl⟩
  rw [e]
  obtain ⟨a,b,w,m⟩ := h
  exact Marked.labels (s := u ∘ g) ⟨a,b,w,by simp [same,hg,m]⟩ l k

end Rati.Condensation.NoisyParity.Masks.Local
