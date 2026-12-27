/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderRectangle

/-!
# Complete public transcripts of two readers
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Function

variable {I J S T : Type} {s : I × J → S} {t : I × J → T} {d k : ℕ}

/-- The partition of a complete public transcript of at most d
messages. Each sender can inspect the entire previous transcript
and its own report. Labels may be renamed, with all distinctions
in the transcript retained. Finite reports imply finite ranges. -/
inductive Transcript : ℕ → {S : Type} → (I × J → S) → Prop where
  | stop {d : ℕ} {S : Type} {s : I × J → S} (h : ∀ w z, s w = s z) : Transcript d s
  | left {d : ℕ} {S T A : Type} {s : I × J → S} {t : I × J → T} (h : Transcript d s)
      (f : S → I → A) (same : ∀ w z, t w = t z ↔
        s w = s z ∧ f (s w) w.1 = f (s z) z.1) : Transcript (d+1) t
  | right {d : ℕ} {S T A : Type} {s : I × J → S} {t : I × J → T} (h : Transcript d s)
      (g : S → J → A) (same : ∀ w z, t w = t z ↔
        s w = s z ∧ g (s w) w.2 = g (s z) z.2) : Transcript (d+1) t

namespace Transcript

theorem constant (h : Transcript 0 s) (w z) : s w = s z := by
  cases h with
  | stop c => exact c w z

theorem mono (h : Transcript d s) (le : d ≤ k) : Transcript k s := by
  induction le with
  | refl => exact h
  | step _ ih => exact .left ih (fun _ _ => ()) (by simp)

theorem rename (h : Transcript d s) (e : ∀ w z, t w = t z ↔ s w = s z) : Transcript d t := by
  cases h with
  | stop c => exact .stop fun w z => (e w z).mpr (c w z)
  | left h f m => exact .left h f fun w z => (e w z).trans (m w z)
  | right h g m => exact .right h g fun w z => (e w z).trans (m w z)

/-- Run the original protocol after each sender applies a local map. -/
theorem localize {K L : Type} (h : Transcript d s) (u : K → I) (v : L → J) :
    Transcript d (s ∘ Prod.map u v) := by
  induction h with
  | stop e => exact .stop fun w z => e _ _
  | left _ f e ih => exact .left ih (fun a i => f a (u i)) fun w z => e _ _
  | right _ g e ih => exact .right ih (fun a j => g a (v j)) fun w z => e _ _

theorem rectangular (h : Transcript d s) : Rectangular s := by
  induction h with
  | stop e => exact fun w z _ => e _ _
  | left _ f same ih =>
    intro w z e
    have a := ih w z ((same w z).mp e).1
    exact (same w _).mpr ⟨a,by rw [← a]⟩
  | right _ g same ih =>
    intro w z e
    obtain ⟨u,v⟩ := (same w z).mp e
    have a := ih w z u
    exact (same w _).mpr ⟨a,by rw [a.symm.trans u]; exact v⟩

theorem one (h : Transcript 1 s) : FactorsThrough s Prod.fst ∨ FactorsThrough s Prod.snd := by
  cases h with
  | stop c => exact .inl fun _ _ _ => c _ _
  | left h f same =>
    left
    intro w z e
    exact (same _ _).mpr ⟨h.constant _ _,by rw [h.constant w z,e]⟩
  | right h g same =>
    right
    intro w z e
    exact (same _ _).mpr ⟨h.constant _ _,by rw [h.constant w z,e]⟩

theorem exchange {A B : Type} (f : I → A) (g : A → J → B)
    (e : ∀ w z, s w = s z ↔ (f w.1, g (f w.1) w.2) = (f z.1, g (f z.1) z.2)) :
    Transcript 2 s := by
  have a : Transcript 1 (fun w : I × J => f w.1) :=
    .left (.stop (s := fun _ => ()) (fun _ _ => rfl)) (fun _ => f) (by simp)
  exact .right a g (by simpa only [Prod.mk.injEq] using e)

theorem swap (h : Transcript d s) : Transcript d (s ∘ Prod.swap) := by
  induction h with
  | stop e => exact .stop fun w z => e _ _
  | left _ f e ih => exact .right ih f fun w z => e _ _
  | right _ g e ih => exact .left ih g fun w z => e _ _

end Transcript

end Rati.Condensation.TwoReader
