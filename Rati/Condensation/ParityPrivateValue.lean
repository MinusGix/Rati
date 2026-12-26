/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskRate
import Rati.Condensation.ParityRefinedSplit

/-!
# The pin, two-pair improvement and limit for the private minimum
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority Filter Topology
variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool}

/-- The scalar pin computes the general private minimum on the bit pair. -/
theorem square_value (n : Noise) : Private.value (square n) Words.read = optimum n := by
  apply le_antisymm
  · obtain ⟨α,β,s,d,h⟩ := optimum_binary n
    refine (Private.lower (x := Words.read) (y := Masks.obs) (Words.bits_push n α β)
      (fun i => Masks.reads i) ?_ d).trans_eq h
    rw [Masks.info_eq,square_info]
  obtain ⟨_,_,_,ν,p,y,_,a,_,push,reads,same,dec,c,_⟩ :=
    Private.attained (square n) Words.read
  have e : Experiment n ν y p := ⟨push,reads,same.trans_eq (square_info n)⟩
  exact (e.lower dec).trans c

/-- Even starting on an already refined experiment, allowing *more*
private detail gives exactly the same one-pair value. -/
theorem Experiment.value (e : Experiment n μ x b) : Private.value μ x = pinScore n :=
  (Private.value_refinement e.push e.reads (e.same.trans_eq (square_info n).symm)).trans
    ((square_value n).trans (optimum_eq_pinScore n))

/-- The comparison optimizes over all refinements on both sides.
The two-pair minimum is attained and lies strictly below twice the pin. -/
theorem two_value (n : Noise) :
    Private.value ((square n).iid 2) (words 2 Words.read) <
      2 * Private.value (square n) Words.read := by
  obtain ⟨w,_,_,s,_,_,cost,_⟩ := Double.improves n
  rw [square_value]
  have a := Private.le_masked ((square n).iid 2) (words 2 Words.read) w w
  have b := best_le (x := Double.view) (Double.experiment n w).push_id
    (raw_decodes Double.view s)
  simp only [Function.comp_id,raw_worst] at b
  exact a.trans_lt (b.trans_lt cost)

theorem private_limit (n : Noise) :
    Tendsto (fun k : ℕ => Private.value ((square n).iid k) (words k Words.read) / k)
      atTop (𝓝 (binaryRate n.p)) := by
  rw [← rate_eq]
  exact Private.limit _ _

end Rati.Condensation.NoisyParity.Refined
