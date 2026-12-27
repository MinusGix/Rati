/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesCosts

/-!
# All optimal conversations with copies of the same binary law
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel

variable {S T : Type} {n : Noise} {μ : Law Bool} {i : Binary.Report}
  {s : World Bool Bool → S} {t : World Bool Bool → T} {d : ℕ}

/-- One of the allowed modes, up to arbitrary relabeling. -/
def Starts (n : Noise) (μ : Law Bool) (s : World Bool Bool → S) :=
  ∃ i : Binary.Report, μ.p i.2 = rate n ∧ ∃ m, Allowed n m ∧
    ∀ w z, s w = s z ↔ record i m w = record i m z

def Form (n : Noise) (μ : Law Bool) (s : World Bool Bool → S) :=
  Starts n μ s ∨ Starts n μ (s ∘ Prod.swap)

theorem Starts.rename (h : Starts n μ s) (e : ∀ w z, t w = t z ↔ s w = s z) :
    Starts n μ t := by
  obtain ⟨i,a,m,k,r⟩ := h
  exact ⟨i,a,m,k,fun w z => (e w z).trans (r w z)⟩

theorem Starts.two (h : Starts n μ s) : Transcript 2 s := by
  obtain ⟨i,_,m,_,r⟩ := h
  exact (record_talk i m).rename r

theorem Form.two (h : Form n μ s) : Transcript 2 s :=
  h.elim Starts.two fun k => k.two.swap

theorem Starts.price (h : Starts n μ s) : maxExcess (raw n μ s) = value n := by
  obtain ⟨i,a,m,k,r⟩ := h
  exact (congrArg maxExcess (Local.tableCosts_congr n _ _ r)).trans ((price_iff a).mpr k)

theorem Form.price (h : Form n μ s) : maxExcess (raw n μ s) = value n :=
  h.elim Starts.price fun k =>
    (Axis.cost_swap n (Axis.ofMask μ) (Axis.ofMask μ) s).symm.trans k.price

theorem miss_singleton {f : Binary.Report → S} {z : S} (h : miss f z = Binary.event i) :
    ∀ w y, f w = f y ↔ Binary.event i w = Binary.event i y := by
  have k (w) : f w = z ↔ w ≠ i := by
    simpa [miss,hit,Binary.event] using
      (show miss f z w = false ↔ Binary.event i w = false by rw [h])
  intro w y
  by_cases l : w = i <;> by_cases r : y = i
  · rw [l,r]
    simp
  · rw [(k _).mpr r]
    simp [Binary.event,l,r,k]
  · rw [(k _).mpr l,eq_comm]
    simp [Binary.event,l,r,k]
  rw [(k _).mpr l,(k _).mpr r]
  simp [Binary.event,l,r]

private theorem recover [Finite S] {g : Bool → Binary.Report → S}
    (a : μ.p i.2 = rate n) (b : switchNoise.p ≤ n.p)
    (cheap : maxExcess (raw n μ (Dialogue.talk (Binary.event i) g)) ≤ value n)
    (h : ∀ w z, g false w = g false z ↔ Binary.event i w = Binary.event i z) :
    Starts n μ (Dialogue.talk (Binary.event i) g) := by
  rw [repeat_costs a h] at cheap
  have k := budget.mp (maxExcess_le.mp cheap).1
  obtain ⟨m,l,t⟩ := six a k
  have p := (row n μ i).H_congr t
  rw [probe_entropy a] at p
  refine ⟨i,a,m,.inr ⟨l,b,p.symm.trans_le k⟩,fun w z => ?_⟩
  rw [record,branches h,branches (on_miss i l)]
  simp only [reply,↓reduceIte,t]

theorem classify [Finite S] (e : Weak.HasEvent μ (rate n))
    (first : Transcript.Opens s) (cheap : maxExcess (raw n μ s) ≤ value n) : Starts n μ s := by
  obtain ⟨i,a,g,r⟩ := start e first cheap
  have k : maxExcess (raw n μ (Dialogue.talk (Binary.event i) g)) ≤ value n :=
    (congrArg maxExcess (Local.tableCosts_congr n _ _ r)).symm.trans_le cheap
  obtain ⟨z,⟨p,l⟩|⟨p,j,b,l⟩⟩ := replies a k
  · exact ⟨i,a,.full,.inl ⟨rfl,p⟩,fun w y =>
      (r w y).trans ((full_reply a k l w y).trans (record_full i w y).symm)⟩
  obtain rfl := aligned_reply a b k l
  exact (recover a p k (miss_singleton l)).rename r

/-- All optimizers on the original reports, allowing any number
of public messages and arbitrary output alphabets. -/
theorem of_cheap (h : Transcript d s) (cheap : maxExcess (raw n μ s) ≤ value n) :
    Form n μ s := by
  classical
  let f := Set.rangeFactorization s
  have r (w z) : f w = f z ↔ s w = s z := Subtype.ext_iff
  have k : maxExcess (raw n μ f) ≤ value n :=
    (congrArg maxExcess (Local.tableCosts_congr n _ _ r)).trans_le cheap
  have t := h.rename r
  have a := events_same.mp (converse (binary μ) t k le_rfl).2
  rcases t.opening with c|l|b
  · have z := (protocol 1).sent n μ μ f ⟨_,_,Transcript.stop c,fun _ _ => Iff.rfl⟩
    have two := depth z k
    omega
  · exact .inl ((classify a l k).rename fun w z => (r w z).symm)
  exact .inr ((classify a b ((Axis.cost_swap _ _ _ f).trans_le k)).rename
    fun w z => (r w.swap z.swap).symm)

theorem optimal_iff (h : Transcript d s) :
    maxExcess (raw n μ s) = value n ↔ Form n μ s :=
  ⟨fun e => of_cheap h e.le,Form.price⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
