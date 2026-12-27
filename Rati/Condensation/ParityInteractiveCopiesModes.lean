/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesOpening
import Rati.Condensation.ParityInteractiveCopiesMessages
import Rati.Condensation.ParityInteractiveExtra

/-!
# The seven possible public replies
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {S : Type} {f : Binary.Report → S} {i : Binary.Report}

private theorem four {T : Type} {g : Binary.Report → T}
    (a : f i = f (other i)) (b : g i = g (other i))
    (r : f i = f (Binary.mate i) ↔ g i = g (Binary.mate i))
    (k : f i = f (far i) ↔ g i = g (far i))
    (l : f (Binary.mate i) = f (far i) ↔ g (Binary.mate i) = g (far i)) (w z) :
    f w = f z ↔ g w = g z := by
  have rev {x y} (h : f x = f y ↔ g x = g y) : f y = f x ↔ g y = g x :=
    eq_comm.trans (h.trans eq_comm)
  rcases reports i w with t|t|t|t <;>
    rcases reports i z with u|u|u|u <;> rw [t,u] <;>
    (try simp only [← a,← b,eq_self]) <;>
      first | assumption | exact rev r | exact rev k | exact rev l

/-- Once the two agreeing reports are identified, there are just
three labels to partition, giving five possibilities. -/
theorem pooled (h : f i = f (other i)) :
    ∃ m : Mode, m ≠ .full ∧ ∀ w z, f w = f z ↔ probe i m w = probe i m z := by
  by_cases r : f i = f (Binary.mate i)
  · by_cases k : f i = f (far i)
    · exact ⟨.stop,by decide,four h rfl (by simp [probe,r]) (by simp [probe,k])
        (by simp [probe,← k,← r])⟩
    refine ⟨.heavy,by decide,four h ?_ ?_ ?_ ?_⟩ <;>
      simp [probe,Binary.event,far,Binary.mate,other,Prod.ext_iff] at r k ⊢ <;> grind
  by_cases k : f i = f (far i)
  · refine ⟨.rare,by decide,four h ?_ ?_ ?_ ?_⟩ <;>
      simp [probe,Binary.event,far,Binary.mate,other,Prod.ext_iff] at r k ⊢ <;> grind
  by_cases l : f (Binary.mate i) = f (far i)
  · refine ⟨.bit,by decide,four h ?_ ?_ ?_ ?_⟩ <;>
      simp [probe,differs,far,Binary.mate,other] at r k l ⊢ <;> grind
  refine ⟨.split,by decide,four h ?_ ?_ ?_ ?_⟩ <;>
    simp [probe,differs,Binary.event,far,Binary.mate,other,Prod.ext_iff] at r k l ⊢ <;> grind

/-- Law of the second report on a first hit. -/
def row (n : Noise) (μ : Law Bool) (i : Binary.Report) := conditional n (Axis.ofMask μ) i.1

theorem row_prob (n : Noise) (μ : Law Bool) (i j : Binary.Report) :
    (row n μ i).p j = (if i.1 = j.1 then 1 - n.p else n.p) * μ.p j.2 := by
  change (Axis.ofMask μ).marginal.p j * (4 * cell n i.1 j.1) = _
  rw [weight,cell]
  ring

def allowance (n : Noise) := binEntropy ((1-n.p) * rate n)

variable {n : Noise} {μ : Law Bool}

/-- Six possible reply partitions under the hit entropy budget.
If the two agreeing reports get distinct labels, the rare one
already costs the entire allowance. -/
theorem six (a : μ.p i.2 = rate n) (k : (row n μ i).H f ≤ allowance n) :
    ∃ m : Mode, m ≠ .full ∧ ∀ w z, f w = f z ↔ probe i m w = probe i m z := by
  by_cases e : f i = f (other i)
  · exact pooled e
  have h : (row n μ i).p i < (row n μ i).p (other i) := by
    simp only [row_prob,other,ite_true,other_prob,a]
    exact mul_lt_mul_of_pos_left (by linarith only [(rate_mem n).2]) (by linarith only [n.small])
  have t := (row n μ i).distinguish f i h e (by simpa [row_prob,a,allowance] using k)
  refine ⟨.both,by decide,fun w z => (t w z).trans ?_⟩
  simp [probe,Binary.event]

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
