/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMaskTable
import Rati.Condensation.SeedLabel

/-!
# A closed necessary condition for beating the gate

Any strict saving gives a bounded code with one shared label of
probability at least exp(-h(p)). Limits of such codes at the crossing
can only be priority flags.
-/

noncomputable section
namespace Rati.Condensation
open Set Real TwoReader

namespace NoisyParity.Masks.Table
open Priority

variable {U V P Q : Type} [Fintype U] [Fintype V] [Fintype P] [Fintype Q]

/-- A record at the gate budget or better with a label frequent
enough to permit a strict improvement. Both inequalities are closed. -/
def contender (p : ℝ) (a : P → ℝ) (b : Q → ℝ) :=
  Seed.heavy obs (entries p a b) (binEntropy p / 2) (exp (-binEntropy p))

theorem closed_contender :
    IsClosed {z : ℝ × (P → ℝ) × (Q → ℝ) | contender z.1 z.2.1 z.2.2} := by
  have h : Continuous (fun z : ℝ × (P → ℝ) × (Q → ℝ) => binEntropy z.1) :=
    binEntropy_continuous.comp continuous_fst
  exact Seed.closed_heavy obs continuous_entries (h.div_const 2) (continuous_exp.comp h.neg)

omit [Fintype U] [Fintype V] [Fintype P] [Fintype Q] in
theorem rename_injective (f : U ↪ P) (g : V ↪ Q) : Function.Injective (rename f g) := by
  intro x y eq
  simpa [rename,Prod.ext_iff] using eq

variable {n : Noise} {μ : Law U} {ν : Law V}

/-- A strict improvement must have a popular label. Apply the square
bound after minimizing on the common finite space of codes and seeds. -/
theorem contender_of_lt (f : U ↪ P) (g : V ↪ Q)
    (lt : fixedValue n μ ν < binEntropy n.p / 2) :
    contender n.p (μ.mass f) (ν.mass g) := by
  let e := rename f g
  let ρ := law n μ ν
  have k := Seed.least obs ρ e (rename_injective f g)
  have lt' : ρ.bestExcess (fun i => obs i ∘ e) < binEntropy n.p / 2 :=
    (ρ.bestExcess_congr (same f g)).trans_lt lt
  obtain ⟨z,hz,eq⟩ := k.1
  have low := eq.trans_lt lt'
  obtain ⟨_,_,τ,proj,a,push,d,score,mass⟩ :=
    Seed.readout obs ρ e hz obs (same f g)
  rw [overrun_eq push d] at score
  have cheap := (TwoReader.lower τ d).trans_lt (score.trans_lt low)
  rw [objective,max_lt_iff,max_lt_iff] at cheap
  obtain ⟨j,h⟩ := common_label push (a Finset.univ)
    (by linarith only [cheap.1.1,cheap.1.2])
  rw [contender,← rename_mass]
  refine ⟨z,hz,low.le,a Finset.univ j,?_⟩
  rw [← mass]
  exact (le_log_iff_exp_le (τ.mass_pos _ _)).mp (by linarith only [h])

/-- At the crossing a popular label rules out the agreement gate.
The only remaining minimizers use the two pinned mask events. -/
theorem fits_of_contender (f : U ↪ P) (g : V ↪ Q)
    (h : contender star.p (μ.mass f) (ν.mass g)) :
    Weak.Fits crossingNoise μ ν := by
  change contender crossingNoise.p (μ.mass f) (ν.mass g) at h
  rw [contender,← rename_mass] at h
  obtain ⟨z,hz,loss,l,heavy⟩ := h
  obtain ⟨_,_,ρ,proj,a,push,d,score,mass⟩ :=
    Seed.readout obs (law crossingNoise μ ν) (rename f g) hz obs (same f g)
  rw [overrun_eq push d] at score
  have le := (TwoReader.lower ρ d).trans (score.trans_le loss)
  have frequent : Frequent crossingNoise ρ (a Finset.univ) := by
    rw [← mass] at heavy
    have pos := (exp_pos _).trans_le heavy
    have bound := (le_log_iff_exp_le pos).mpr heavy
    refine ⟨l,pos,?_⟩
    rw [crossing_score]
    change -binEntropy star.p ≤ _ at bound
    linarith only [bound]
  have cheap := TiesOnFour.shared_of_le (tiesOnFour crossingNoise) push
    (le.trans_eq crossing_score.symm)
  rcases cheap with ⟨low,gate⟩|⟨_,pin⟩
  · exact (gate.infrequent push low frequent).elim
  exact pin.fits

end NoisyParity.Masks.Table

end Rati.Condensation
