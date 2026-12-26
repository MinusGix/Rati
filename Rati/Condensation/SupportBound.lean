/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCharge
import Rati.Condensation.Coupling
import Rati.Condensation.Sparsify

/-!
# A support bound for arbitrary conditioned scores

Hold the base law fixed. Upper-bound each nonempty slot's charge by
its conditional surprise under the original model. All but one of
these linear estimates may be held fixed while decreasing the last.
Only two extra worlds are needed for two readers.
-/

noncomputable section
namespace Rati.Condensation
open Rati.Learning

namespace Law
variable {E D K : Type} [Fintype E] [Fintype D] [Fintype K]
  {μ : Law E} {ν : Law D} {π : D → E}

theorem nonempty (μ : Law E) : Nonempty E := by
  by_contra! h
  simpa using μ.p.sum_eq_one

/-- Preserve the base law and a list of moments, while decreasing one
more linear cost. The total mass replaces one redundant base probability. -/
theorem Push.thin (push : ν.Push μ π) (keep : K → D → ℝ) (cost : D → ℝ) :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (e : F → D),
      Fintype.card F ≤ Fintype.card E + Fintype.card K ∧ ρ.Push μ (π ∘ e) ∧
      (∀ k, ρ.p.expect (keep k ∘ e) = ν.p.expect (keep k)) ∧
      ρ.p.expect (cost ∘ e) ≤ ν.p.expect cost := by
  classical
  obtain ⟨a⟩ := μ.nonempty
  let f := fun w (k : E ⊕ K) =>
    k.elim (fun i => if i = a ∨ π w = i then (1 : ℝ) else 0) (fun j => keep j w)
  obtain ⟨F,inst,e,u,card,pos,h,le⟩ :=
    sparsify f cost (.inl a) (fun _ => by simp [f]) ν.p ν.pos
  let ρ : Law F := {
    p := {
      prob := u
      nonneg := fun j => (pos j).le
      sum_eq_one := by simpa [f,ν.p.sum_eq_one] using h (.inl a) }
    pos := pos }
  refine ⟨F,inst,ρ,e,by simpa using card,?_,fun k => h (.inr k),le⟩
  have other (i : E) (hi : i ≠ a) : ρ.mass (π ∘ e) i = μ.p i := by
    rw [← push i]
    simpa [Law.mass,ρ,f,hi,mul_ite] using h (.inl i)
  have total : ∑ i, (ρ.mass (π ∘ e) i - μ.p i) = 0 := by
    have s := ρ.group_on (π ∘ e) Finset.univ (fun _ => Finset.mem_univ _) (fun _ => 1)
    simpa [Finset.sum_sub_distrib,μ.p.sum_eq_one,ρ.p.sum_eq_one,sub_eq_zero] using s
  rw [Finset.sum_eq_single a (fun i _ hi => sub_eq_zero.mpr (other i hi))
    (by simp)] at total
  intro i
  rcases eq_or_ne i a with rfl|ne
  · exact sub_eq_zero.mp total
  exact other _ ne

end Law

variable {I E D F : Type} [Fintype I] [DecidableEq I]
  {X : I → Type} {Y : Finset I → Type}

theorem Decodes.pull {obs : (i : I) → E → X i} {a : (B : Finset I) → E → Y B}
    (d : Decodes obs a) (e : F → E) :
    Decodes (fun i => obs i ∘ e) (fun B => a B ∘ e) :=
  fun i _ _ h => d i h

/-- One world per base atom, and one extra for each nonempty slot
except the full slot. Natural subtraction also covers zero readers. -/
def supportBound (E I : Type) [Fintype E] [Fintype I] :=
  Fintype.card E + (2 ^ Fintype.card I - 2)

variable [Fintype E] [Fintype D] {μ : Law E} {ν : Law D} {π : D → E}

/-- A slot charge is itself a conditional entropy. -/
theorem Law.slot_given (ν : Law D) (a : (B : Finset I) → D → Y B) (B : Finset I) :
    (ν.profile a).charge B =
      ν.given (block a (cone B)) (block a ((cone B).erase B)) := by
  rw [given]
  apply congrArg (· - ν.joint a ((cone B).erase B))
  exact ν.H_congr fun x y =>
    ⟨fun h => Prod.ext h (block_mono a (Finset.erase_subset _ _) h),congrArg Prod.fst⟩

private theorem slots_card :
    ((Finset.univ : Family I).erase ∅ |>.erase Finset.univ).card = 2 ^ Fintype.card I - 2 := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    rw [show (Finset.univ : Finset I) = ∅ from Finset.univ_eq_empty,Finset.erase_idem,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  | inr h =>
    have p : (Finset.univ : Finset I) ∈ (Finset.univ : Family I).erase ∅ := by
      exact Finset.mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty,Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem p,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_finset,Nat.sub_sub]

/-- One reweighting simultaneously decreases all nonempty conditional
slot charges. Neither the alphabets nor the maps on retained worlds
need to be changed. -/
theorem Law.Push.reduce_charges (push : ν.Push μ π) (a : (B : Finset I) → D → Y B) :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (e : F → D),
      Fintype.card F ≤ supportBound E I ∧ ρ.Push μ (π ∘ e) ∧
      ∀ B : Finset I, B.Nonempty →
        (ρ.profile (fun C => a C ∘ e)).charge B ≤ (ν.profile a).charge B := by
  let K := ((Finset.univ : Family I).erase ∅).erase Finset.univ
  let c := fun B => ν.charge (block a (cone B)) (block a ((cone B).erase B))
  obtain ⟨F,inst,ρ,e,card,law,h,le⟩ := push.thin (fun k : K => c k) (c Finset.univ)
  rw [Fintype.card_coe,show K.card = _ from slots_card (I := I)] at card
  refine ⟨F,inst,ρ,e,card,law,fun B hb => ?_⟩
  rw [slot_given,slot_given,← ν.expect_charge]
  apply (ν.given_le_charge ρ e (block a (cone B)) (block a ((cone B).erase B))).trans
  rcases eq_or_ne B Finset.univ with rfl|ne
  · exact le
  exact (h ⟨B,by simp [K,ne,hb.ne_empty]⟩).le

/-- Every finite extension has a replacement of bounded size,
decoding the same observations with no higher score on any block. -/
theorem Decodes.compress {obs : (i : I) → E → X i} {a : (B : Finset I) → D → Y B}
    (d : Decodes (fun i => obs i ∘ π) a) (push : ν.Push μ π) :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (e : F → D),
      Fintype.card F ≤ supportBound E I ∧ ρ.Push μ (π ∘ e) ∧
      Decodes (fun i => obs i ∘ (π ∘ e)) (fun B => a B ∘ e) ∧
      ∀ A, ρ.score (fun B => a B ∘ e) A ≤ ν.score a A := by
  obtain ⟨F,inst,ρ,e,card,law,h⟩ := push.reduce_charges a
  exact ⟨F,inst,ρ,e,card,law,d.pull e,
    fun A => Finset.sum_le_sum fun B hb => h B (upper_touch A B hb).1⟩

end Rati.Condensation
