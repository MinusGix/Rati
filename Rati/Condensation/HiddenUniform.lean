/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HiddenState
import Rati.Learning.QaryFano

/-!
# Publishing a uniform symbol hidden from both reports

The cost of approaching a symmetric channel on a separate
uniform coordinate is explicit at every error tolerance.
This example also covers completely unrelated reader reports
and alphabet sizes that are not powers of two.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X A : Type} [Fintype E] [Fintype A] [DecidableEq A] [Nonempty A]
    {p a : ℝ} (μ : Law E) (x : Bool → E → X) (ρ : Law A)
    (u : ρ.p = ProbDist.uniform) (m : 2 ≤ Fintype.card A)

include u in
theorem hidden_symmetric (hp : p ∈ Icc (0 : ℝ) 1) (b : 0 ≤ a) :
    minimumPrice (μ.prod ρ) (fun i => x i ∘ Prod.fst) (hidden E (Qary.symmetric m hp)) a =
      singleRate μ x + (log (Fintype.card A) -
        qaryEntropy (Fintype.card A) (Qary.adjust (Fintype.card A) p a)) := by
  have h := hidden_tolerance μ ρ x (Qary.symmetric m hp) b
  have l := Qary.least_information m hp b
  obtain ⟨K,k,c⟩ := h.1
  obtain ⟨L,j,e⟩ := l.1
  apply le_antisymm
  · exact h.2 ⟨L,j,by rw [u,e]⟩
  rw [c,u]
  exact add_le_add le_rfl (l.2 ⟨K,k,rfl⟩)

include m u in
theorem hidden_uniform (b : 0 ≤ a) :
    minimumPrice (μ.prod ρ) (fun i => x i ∘ Prod.fst) (Channel.ofDet Prod.snd) a =
      singleRate μ x + (log (Fintype.card A) - qaryEntropy (Fintype.card A)
        (min a (Qary.chance (Fintype.card A)))) := by
  have c : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have y : hidden E (Qary.symmetric m c) = Channel.ofDet Prod.snd := by
    ext z w
    change Qary.symmetric m c z.2 w = _
    simp [Qary.entry]
  rw [← y,hidden_symmetric μ x ρ u m c b,Qary.adjust,zero_add,max_eq_right]
  exact (sub_nonpos.mpr b).trans (le_min b (Qary.chance_mem m).1)

theorem hidden_coin (ρ : Law Bool) (u : ρ.p = ProbDist.uniform) (b : 0 ≤ a) :
    minimumPrice (μ.prod ρ) (fun i => x i ∘ Prod.fst) (Channel.ofDet Prod.snd) a =
      singleRate μ x + (log 2 - binEntropy (min a (1/2))) := by
  rw [hidden_uniform μ x ρ u (by decide) b]
  norm_num [Qary.chance]

end Rati.Condensation.TwoReader.Experiment
