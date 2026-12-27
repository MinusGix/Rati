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

theorem InOrder.labels_of_pin (ord : InOrder n x y s) (root : Pinned n (pinScore n)) :
    (range s).ncard = 3 := by
  obtain ⟨p,q,r⟩ := root.biases
  exact Local.Marked.labels ord ⟨p,(q.trans r).le⟩ ⟨p.trans q,r.le⟩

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
