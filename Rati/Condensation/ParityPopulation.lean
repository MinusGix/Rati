/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityScore
import Rati.Condensation.ParityVary
import Rati.Learning.ContinuousStatistic

/-!
# Learning from report pairs with unknown hidden bit maps

A parameter is an entire noisy parity population. The only
observation is the pair of reports. The world set, law, report
maps and hidden bits may all vary across populations.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

/-- The latent world set and both bit maps are part of the
unknown parameter. -/
structure Population (X : Type) where
  E : Type
  [finite : Fintype E]
  n : Noise
  μ : Law E
  x : Bool → E → X
  b : E → Bool × Bool
  valid : Experiment n μ x b

attribute [instance] Population.finite

variable {X : Type}

def Population.noise (P : Population X) := P.n.p

def Population.change (P : Population X) (m : Noise) : Population X where
  E := P.E
  n := m
  μ := P.valid.vary m
  x := P.x
  b := P.b
  valid := P.valid.varying m

theorem Population.noise_range (P : Population X) :
    range (Population.noise (X := X)) = Ioo (0 : ℝ) (1/2) := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u.n.pos,u.n.small⟩
  exact fun h => ⟨P.change ⟨z,h.1,h.2⟩,rfl⟩

variable [Fintype X]

/-- One draw reveals only the two report names. -/
def reportChannel (X : Type) [Fintype X] : Channel (Population X) (X × X) ℝ :=
  ⟨fun P => observed P.μ P.x⟩

private def rawScore (a : Rule X) (v : X × X → ℝ) :=
  let f := fun z : X × X => NoisyParity.sign (a false z.1)
  let g := fun z : X × X => NoisyParity.sign (a true z.2)
  (∑ z, v z * (f z * g z)) - (∑ z, v z * f z) * (∑ z, v z * g z)

open Classical in
private def rawPeak : (X × X → ℝ) → ℝ := Finset.univ.sup' Finset.univ_nonempty rawScore

private theorem peak_continuous : Continuous (rawPeak (X := X)) := by
  classical
  refine Continuous.finset_sup' _ fun a _ => ?_
  unfold rawScore
  fun_prop

private theorem peak_eq (P : Population X) :
    rawPeak (reportChannel X P).prob = 1 - 2 * P.n.p := by
  classical
  unfold rawPeak
  rw [Finset.sup'_apply]
  exact le_antisymm (Finset.sup'_le _ _ (fun a _ => upper P.valid a))
    ((hit P.valid).symm.trans_le (Finset.le_sup' _ (Finset.mem_univ _)))

open Classical in
private def rawFamily (P : Population X) (z : ℝ) (a : X × X) :=
  ∑ w, if reports P.x w = a then P.μ.p w *
    ((if Experiment.flip (P.b w) then z else 1 - z) /
      (Experiment.flips P.n).p (Experiment.flip (P.b w))) else 0

omit [Fintype X] in
private theorem family_continuous (P : Population X) : Continuous (rawFamily P) := by
  classical
  apply continuous_pi
  intro a
  unfold rawFamily
  refine continuous_finsetSum _ fun w _ => ?_
  by_cases he : reports P.x w = a <;> by_cases hz : Experiment.flip (P.b w) = true <;>
    simp only [he,hz,ite_true,ite_false,Bool.false_eq_true] <;> fun_prop

private theorem family_eq (P : Population X) (m : Noise) :
    (reportChannel X (P.change m)).prob = rawFamily P m.p := by
  classical
  funext a
  change (observed (P.valid.vary m) P.x) a = _
  simp only [observed,ProbDist.map_apply,Experiment.vary,Push.replace_apply,rawFamily,
    Function.comp_apply]
  apply Finset.sum_congr rfl
  intro w _
  cases Experiment.flip (P.b w) <;> rfl

private theorem report_support (P : Population X) (m : Noise) :
    Classification.SameSupport (reportChannel X P) (reportChannel X (P.change m)) := by
  intro a
  have support (ν : Law P.E) : observed ν P.x a = 0 ↔ ¬∃ w, reports P.x w = a := by
    classical
    have eq : observed ν P.x a = ν.mass (reports P.x) a := by
      simp only [observed,ProbDist.map_apply,mass]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : reports P.x w = a <;> simp [h]
    rw [eq,← ν.mass_pos_iff,not_lt]
    exact ⟨le_of_eq,fun h => le_antisymm h (ν.mass_nonneg _ _)⟩
  exact (support P.μ).trans (support (P.valid.vary m)).symm

/-- Maximized covariance recovers the noise continuously, while
varying the disagreement rate gives a continuous family back. -/
def noiseStatistic (X : Type) [Fintype X] :
    Classification.Statistic (reportChannel X) Population.noise where
  read v := (1 - rawPeak v) / 2
  continuous_read := (continuous_const.sub peak_continuous).div_const _
  recover P := by rw [peak_eq,Population.noise]; ring
  family := rawFamily
  continuous_family := family_continuous
  through P := by
    classical
    rw [Population.noise,← family_eq P P.n]
    have he : (P.valid.vary P.n).p = P.μ.p := by
      ext w
      rw [Experiment.vary,Push.replace_apply,div_self ((Experiment.flips P.n).pos _).ne',mul_one]
    change ((P.valid.vary P.n).p.map (reports P.x)).prob = _
    rw [he]
    rfl
  realize P _ hz := by
    obtain ⟨u,rfl⟩ := hz
    exact ⟨P.change u.n,rfl,family_eq P u.n,report_support P u.n⟩

end Rati.Condensation.NoisyParity.Refined.Fit
