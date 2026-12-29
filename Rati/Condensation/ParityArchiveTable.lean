/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityArchiveAllowance
import Rati.Condensation.LayerCover
import Rati.Condensation.ParityDecoderBound
import Rati.Learning.CountShift

/-!
# A deterministic list of candidates at every input word

Start with the left word. Change half the disagreements and the
same number of agreements, capped at half the agreements. Round
each number down. Both distances are at most the original distance.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Universal
open Real TwoReader Masks Rati.Learning Law
open Finset CountSimulation

abbrev Input (n : ℕ) := Fin n → Bool × Bool

variable {n : ℕ} (w : Input n)

def pattern (w : Input n) : Word n := fun i => xor (w i).1 (w i).2

def different := univ.filter (fun i => pattern w i = true)

def changes (i : Bool) (s : Word n) :=
  univ.filter (fun j => read i (w j) ≠ s j)

def options :=
  let k := (different w).card
  powersetCard (k/2) (different w) ×ˢ
    powersetCard (min k (n-k)/2) (different w)ᶜ

def write (a : Finset (Fin n) × Finset (Fin n)) : Word n :=
  fun j => if j ∈ a.1 ∪ a.2 then !(w j).1 else (w j).1

def candidates := (options w).image (write w)

theorem count_le : (different w).card ≤ n := by
  simpa [different] using (Finset.card_filter_le univ fun i => pattern w i = true)

theorem complement_size : (different w)ᶜ.card = n - (different w).card := by
  rw [Finset.card_compl,Fintype.card_fin]

theorem left_changes (a : Finset (Fin n) × Finset (Fin n)) :
    changes w false (write w a) = a.1 ∪ a.2 := by
  ext j
  simp only [changes,Finset.mem_filter,Finset.mem_univ,true_and]
  simp [read,write]
  grind

theorem right_changes {a : Finset (Fin n) × Finset (Fin n)} (h : a ∈ options w) :
    changes w true (write w a) = (different w \ a.1) ∪ a.2 := by
  obtain ⟨hu,hv⟩ := mem_product.mp h
  have hl := (mem_powersetCard.mp hu).1
  have hr := (mem_powersetCard.mp hv).1
  ext i
  have h₁ : i ∈ a.1 → i ∈ different w := fun hi => hl hi
  have h₂ : i ∈ a.2 → i ∉ different w := fun hi => mem_compl.mp (hr hi)
  simp only [changes,Finset.mem_filter,Finset.mem_univ,true_and,read,write,Finset.mem_union,
    Finset.mem_sdiff,different,pattern] at h₁ h₂ ⊢
  clear hl hr hu hv h
  cases hx : (w i).1 <;> cases hy : (w i).2 <;> simp [hx,hy] at h₁ h₂ ⊢ <;> grind

theorem write_inj : Set.InjOn (write w) (options w : Set _) := by
  rintro ⟨u,v⟩ ha ⟨u',v'⟩ hb e
  have h := (left_changes w (u,v)).symm.trans
    ((congrArg (changes w false) e).trans (left_changes w (u',v')))
  simp only [SetLike.mem_coe,options,mem_product,mem_powersetCard] at ha hb
  change u ∪ v = u' ∪ v' at h
  have he (i) := (Finset.ext_iff.mp h i)
  have a (i) (hi : i ∈ u) : i ∈ different w := ha.1.1 hi
  have b (i) (hi : i ∈ v) : i ∉ different w := mem_compl.mp (ha.2.1 hi)
  have c (i) (hi : i ∈ u') : i ∈ different w := hb.1.1 hi
  have d (i) (hi : i ∈ v') : i ∉ different w := mem_compl.mp (hb.2.1 hi)
  simp only [mem_union] at he
  apply Prod.ext <;> ext i <;> simp only <;> grind

theorem number :
    let k := (different w).card
    (candidates w).card = k.choose (k/2) * (n-k).choose (min k (n-k)/2) := by
  rw [candidates,card_image_of_injOn (write_inj w)]
  simp only [options,card_product,card_powersetCard,complement_size]

theorem distance {s : Word n} (h : s ∈ candidates w) (i : Bool) :
    (changes w i s).card ≤ (different w).card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp ha
  obtain ⟨hl,he⟩ := mem_powersetCard.mp hu
  obtain ⟨_,hg⟩ := mem_powersetCard.mp hv
  cases i
  · rw [left_changes]
    refine (card_union_le _ _).trans ?_
    rw [he,hg]
    omega
  rw [right_changes w ha]
  refine (card_union_le _ _).trans ?_
  rw [card_sdiff_of_subset hl,he,hg]
  omega

end Rati.Condensation.NoisyParity.Words.Universal
