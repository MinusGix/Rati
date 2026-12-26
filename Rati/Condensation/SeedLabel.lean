/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ContinuousMinimum

/-!
# A closed condition for a shared label

The input weights may vary or vanish. On the common compact set of
codes and seeds, both a label mass and the error are continuous.
-/

noncomputable section
namespace Rati.Condensation
open Set

namespace Seed

/-- Project a closed condition through a fixed compact set of choices. -/
theorem closed_exists {P K : Type} [TopologicalSpace P] [TopologicalSpace K]
    {s : Set K} {r : P → K → Prop}
    (hs : IsCompact s) (h : IsClosed {z : P × K | r z.1 z.2}) :
    IsClosed {p | ∃ k ∈ s, r p k} := by
  let := isCompact_iff_compactSpace.mp hs
  have t : IsClosed {z : P × s | r z.1 z.2} :=
    h.preimage (show Continuous (fun z : P × s => (z.1,z.2.val)) by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ t using 1
  ext
  simp

variable {I E F X : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype F]

/-- Choose a decodable code and a seed. Demand an error budget and
a specified minimum probability for some shared record value. -/
def heavy (obs : (i : I) → E → X) (w : E → ℝ) (b t : ℝ) :=
  ∃ z ∈ choices obs, loss obs w z ≤ b ∧
    ∃ l, t ≤ Weighted.mass (fun x => w x.1 * z.1 x.2) (z.2 Finset.univ) l

omit [Fintype E] in
private theorem closed_choices [Finite E] {P : Type} [TopologicalSpace P]
    (obs : (i : I) → E → X) (r : P → (Key I → ℝ) × Code I E → Prop)
    (h : ∀ c, IsClosed {z : P × (Key I → ℝ) | r z.1 (z.2,c)}) :
    IsClosed {p | ∃ z ∈ choices obs, r p z} := by
  classical
  let S := {c : Code I E | Decodes (fun i => obs i ∘ Prod.fst) c}
  have eq : {p | ∃ z ∈ choices obs, r p z} =
      ⋃ c : S, {p | ∃ w ∈ weights (Key I), r p (w,c.val)} := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨⟨w,c⟩,⟨hw,d⟩,m⟩
      exact ⟨⟨c,d⟩,w,hw,m⟩
    rintro ⟨c,w,hw,m⟩
    exact ⟨(w,c),⟨hw,c.property⟩,m⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun c =>
    closed_exists (r := fun p w => r p (w,c.val)) (weights_compact _) (h c.val)

/-- The shared label, code and seed may vary. Closedness survives
their elimination because the codes and label alphabet are finite
and zero seed probabilities are allowed. -/
theorem closed_heavy {P : Type} [TopologicalSpace P] (obs : (i : I) → E → X)
    {w : P → E → ℝ} {b t : P → ℝ} (hw : Continuous w) (hb : Continuous b) (ht : Continuous t) :
    IsClosed {p | heavy obs (w p) (b p) (t p)} := by
  apply closed_choices obs (fun p z => loss obs (w p) z ≤ b p ∧
    ∃ l, t p ≤ Weighted.mass (fun x => w p x.1 * z.1 x.2) (z.2 Finset.univ) l)
  intro c
  have pw : Continuous (fun (z : P × (Key I → ℝ)) (x : E × Key I) =>
      w z.1 x.1 * z.2 x.2) := continuous_pi fun x =>
    ((continuous_apply x.1).comp (hw.comp continuous_fst)).mul
      ((continuous_apply x.2).comp continuous_snd)
  have lo := (continuous_loss obs c).comp
    (show Continuous (fun z : P × (Key I → ℝ) => (w z.1,z.2)) by fun_prop)
  rw [ofPred_and,ofPred_exists]
  exact (isClosed_le lo (hb.comp continuous_fst)).inter
    (isClosed_iUnion_of_finite fun l => isClosed_le (ht.comp continuous_fst)
      ((Weighted.continuous_mass (c Finset.univ) l).comp pw))

end Seed

end Rati.Condensation
