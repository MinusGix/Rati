/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCommonMask

/-!
# Three shared labels are necessary

Each flag can fire or miss, and the table has full support. Hence all
three outcomes of the priority rule are realized at every optimum.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

open Priority TwoReader

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J]
    {x : Axis I} {y : Axis J} {s : I × J → S}

private theorem both_values (x : Axis I) (u : I → Bool)
    (small : 0 < Local.rate x u false + Local.rate x u true ∧
      Local.rate x u false + Local.rate x u true < 1) :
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

theorem InOrder.labels_of_pin (ord : InOrder n x y s) (root : Pinned n (pinScore n)) :
    (range s).ncard = 3 := by
  obtain ⟨u,v,aligned,same⟩ := ord
  obtain ⟨p,q,r⟩ := root.biases
  obtain ⟨⟨i,off⟩,⟨k,on⟩⟩ := both_values x u (by
    rcases aligned with ⟨a,b,_,_⟩|⟨b,a,_,_⟩ <;> constructor <;> linarith only [a,b,p,q,r])
  obtain ⟨⟨j,no⟩,⟨l,yes⟩⟩ := both_values y v (by
    rcases aligned with ⟨_,_,a,b⟩|⟨_,_,b,a⟩ <;> constructor <;> linarith only [a,b,p,q,r])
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

theorem InOrder.labels (ord : InOrder n x y s) (h : High n) : (range s).ncard = 3 :=
  ord.labels_of_pin h.pin

variable {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}

private theorem onto_range {A B : Type} (f : B → S) {e : A → B} (onto : Function.Surjective e) :
    range (f ∘ e) = range f := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := onto j
    exact ⟨i,rfl⟩

theorem PinnedShared.labels {t : E → S} (form : PinnedShared n μ ν proj t)
    (push : ρ.Push (law n μ ν) proj) (root : Pinned n (pinScore n)) :
    (range t).ncard = 3 := by
  obtain ⟨f,e,eq⟩ := form
  rw [eq,onto_range f push.surjective]
  rcases e with l|r
  · exact l.labels_of_pin root
  · rw [← onto_range f (e := Prod.swap) (fun w => ⟨w.swap,rfl⟩)]
    exact r.labels_of_pin root

/-- Exactly three realized labels, even if the shared alphabet is
infinite and arbitrary finite extensions are allowed. -/
theorem High.three_labels (h : High n) {Y : Finset Bool → Type}
    {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (opt : worst ρ (fun i => obs i ∘ proj) a = optimum n) :
    (range (a Finset.univ)).ncard = 3 := by
  rw [h.exact] at opt
  exact (((h.optimal_iff push dec).mp opt).1).labels push h.pin

end Rati.Condensation.NoisyParity.Masks.Weak
