/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SharedPart

/-!
# Equality under refinement of a rectangular partition
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Function

variable {I J S T : Type} {s : I × J → S} {t : I × J → T}

/-- A label class containing opposite corners also contains the
other corners. Equivalently, every class is a Cartesian product. -/
def Rectangular (s : I × J → S) : Prop :=
  ∀ w z, s w = s z → s w = s (w.1,z.2)

/-- No proper refinement of a rectangular transcript is free to both
readers. The intermediate point stays inside the same rectangle. -/
theorem Rectangular.rigid [Fintype I] [Fintype J] (r : Rectangular s)
    (μ : Law (I × J)) (h : Function.FactorsThrough s t)
    (l : μ.given t Prod.fst ≤ μ.given s Prod.fst)
    (k : μ.given t Prod.snd ≤ μ.given s Prod.snd) : Function.FactorsThrough t s := by
  obtain ⟨u,a⟩ := μ.given_refine Prod.fst h
  obtain ⟨v,b⟩ := μ.given_refine Prod.snd h
  intro w z e
  have mid := r w z e
  exact (a.mp (u.antisymm l) (Prod.ext mid rfl)).trans
    (b.mp (v.antisymm k) (Prod.ext (mid.symm.trans e) rfl))

end Rati.Condensation.TwoReader
