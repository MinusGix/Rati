/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelSelect
import Rati.Condensation.ParityParallelReduction
import Rati.Condensation.ParityEventLaws
import Rati.Condensation.ReferenceEntropy

/-!
# The two conditional rows of a local message
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {I J A B U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  (n : Noise) (x : Axis I) (y : Axis J) (μ : Law U) (ν : Law V)
  (f : I → A) (g : J → B)

/-- The local experiment as two rows indexed by the value of the bit. -/
def output (b : Bool) (z : A) := rate x (hit f z) b

theorem output_mem (b : Bool) (z : A) : output x f b z ∈ Icc (0 : ℝ) 1 :=
  rate_mem _ _ _

theorem output_mask (f : Bool × U → A) (b : Bool) (z : A) :
    output (Axis.ofMask μ) f b z = μ.mass (fun i => f (b,i)) z := by
  rw [output,rate_ofMask,onBit,Law.mass,Law.mass]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f (b,i) = z <;> simp [hit,h]

theorem output_total (z : A) :
    output x f false z + output x f true z = 2 * x.marginal.mass f z := by
  rw [output,output,← width,width_eq]
  congr 1
  rw [Law.mass,Law.mass]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = z <;> simp [hit,h]

theorem message_row (z : A) (j : J) :
    (Axis.table n y x).mass (fun w => (f w.2,w.1)) (z,j) =
      y.marginal.p j * Local.chance n x (hit f z) (y.bit j) := by
  rw [← Local.row,Law.mass,Fintype.sum_prod_type,Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : f i = z <;> simp [hit,h]
  · intro k _ ne
    simp [ne]
  simp

variable [Fintype A]

theorem output_sum (b : Bool) : ∑ z, output x f b z = 1 := by
  rw [← show 2*x.marginal.mass x.bit b = 1 by rw [x.fair]; norm_num]
  simp only [output,rate,← Finset.mul_sum]
  congr 1
  unfold Law.mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (f j)]
  · simp [hit]
  · exact fun z _ ne => by simp [hit,Ne.symm ne]
  simp

theorem charge_sum :
    charge n x y f = ∑ z, entry n.p (output x f false z) (output x f true z) := by
  have m (j : J) := Axis.fst n y x j
  have pos (j : J) : 0 < (Axis.table n y x).mass Prod.fst j := (m j).symm ▸ y.marginal.pos j
  rw [charge,← (Axis.swap n y x).given]
  change (Axis.table n y x).given (fun w => f w.2) Prod.fst = _
  rw [Cells.conditional _ _ _ pos]
  simp only [m,message_row,mul_div_cancel_left₀ _ (y.marginal.pos _).ne',Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← y.marginal.group_on y.bit Finset.univ (fun _ => Finset.mem_univ _)
    (fun b => negMulLog (Local.chance n x (hit f z) b)),Fintype.sum_bool,y.fair,y.fair]
  simp only [Local.chance,entry,output,Bool.not_true,Bool.not_false]
  ring

omit [Fintype A] in
theorem portion_event (f : Bool × U → A) (b : Bool) {s : Finset A} {q : ℝ}
    (h : Portion s (output (Axis.ofMask μ) f b) q) : Weak.HasEvent μ q := by
  classical
  obtain ⟨t,_,rfl⟩ := h
  simp_rw [output_mask]
  refine ⟨fun i => decide (f (b,i) ∈ t),?_⟩
  simp only [Law.mass]
  rw [Finset.sum_comm (s := t)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : f (b,i) ∈ t
  · rw [Finset.sum_eq_single_of_mem _ e]
    · simp [e]
    intro j _ ne
    simp [Ne.symm ne]
  trans 0
  · simp [e]
  symm
  apply Finset.sum_eq_zero
  intro j hj
  have ne : f (b,i) ≠ j := fun eq => e (eq.symm ▸ hj)
  simp [ne]

end Rati.Condensation.NoisyParity.Masks.Parallel
