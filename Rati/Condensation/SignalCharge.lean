/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignalCover

/-!
# A calibrated cover pays for the private words

The new weights preserve the histogram. Thus each additive
charge has exactly its reference expectation.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F E Q D I X B S : Type} [Fintype F] [Fintype E] [Fintype I]
    [Fintype X] [Fintype B] {n : ℕ} {ν : Law F} {μ : Law E}
    {z : F → E} {q : F → Q} {t : F → D} {x : I → (Fin n → E) → X}
    {ε : ℝ} {σ : Law B} {y : B → Fin n → F} {s : B → S}
    (c : ν.SignalCover z q t x ε σ y s)

include c in
theorem SignalCover.push (a : ν.Push μ z) : σ.Push (μ.iid n) (word n z ∘ y) :=
  fun i => (c.base i).trans (a.iid n i)

include c in
theorem SignalCover.symmetric_mean (f : (Fin n → F) → ℝ)
    (h : ∀ u v, counts n u = counts n v → f u = f v) :
    σ.p.expect (f ∘ y) = (ν.iid n).p.expect f := by
  obtain ⟨d,r⟩ := (Function.factorsThrough_iff f).mp (show Function.FactorsThrough f (counts n)
    from h)
  rw [r]
  exact c.type.expect d

include c in
theorem SignalCover.additive (f : F → ℝ) :
    σ.p.expect (fun a => ∑ i, f (y a i)) = n * ν.p.expect f := by
  refine Eq.trans ?_ (ν.iid_expect_sum n f)
  refine c.symmetric_mean (fun w => ∑ i, f (w i)) ?_
  intro u v h
  obtain ⟨d,rfl⟩ := perm_of_counts h
  exact Equiv.sum_comp d (f ∘ v)

theorem given_via_pair {A V T : Type} (σ : Law B) (f : B → A) (u : B → V) (s : B → T) :
    σ.given f s ≤ σ.given f u + σ.given u s := by
  have a := σ.given_le f (f := u) (g := fun b => (u b,s b)) (fun _ _ h => (Prod.mk.inj h).1)
  have b : σ.H (fun w => (f w,s w)) ≤ σ.H (fun w => (f w,u w,s w)) :=
    σ.H_mono fun _ _ h => congrArg (fun i => (i.1,i.2.2)) h
  unfold given at *
  linarith only [a,b]

include c in
theorem SignalCover.private_word {A : Type} (f : F → A) :
    σ.given (word n f ∘ y) s ≤ n * ν.given f q + privateCost I X := by
  refine (σ.given_via_pair _ (word n q ∘ y) _).trans (add_le_add ?_ c.hidden)
  have cost := (ν.iid n).given_le_charge σ y (word n f) (word n q)
  refine cost.trans_eq ?_
  rw [c.symmetric_mean _ (fun _ _ h => ν.counts_charge n f q h),expect_charge,iid_given]

end Rati.Condensation.Law
