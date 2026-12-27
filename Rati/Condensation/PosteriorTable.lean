/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExperimentRegion
import Rati.Condensation.DensityBound

/-!
# Compact tables for averages of posterior statistics

Store the conditional columns alongside the joint law. The defining
constraints use multiplication, so an unused column can be kept
without requiring a continuous choice of its posterior.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment.PosteriorTable
open Real Set Rati.Learning Law

variable {E L F : Type} [Fintype E] [Fintype L] [Fintype F] {μ : Law E}
    {ν : Law F} {e : F → E × L}

abbrev Table (E L : Type) := (E × L → ℝ) × (L → E → ℝ)

def allowed (μ : Law E) (L : Type) [Fintype L] : Set (Table E L) :=
  (Weighted.allowed μ Prod.fst ×ˢ Icc 0 1) ∩
    ⋂ i, {a | Weighted.mass a.1 Prod.snd i.2 * a.2 i.2 i.1 = a.1 i}

theorem compact (μ : Law E) (L : Type) [Fintype L] : IsCompact (allowed μ L) := by
  refine ((Weighted.compact μ (Prod.fst : E × L → E)).prod isCompact_Icc).inter_right
    (isClosed_iInter fun i => ?_)
  exact isClosed_eq (((Weighted.continuous_mass Prod.snd i.2).comp continuous_fst).mul
    (by fun_prop)) (by fun_prop)

def value (f : (E → ℝ) → ℝ) (a : Table E L) := ∑ i, a.1 i * f (a.2 i.2)

theorem continuous_value {f : (E → ℝ) → ℝ} (c : Continuous f) :
    Continuous (value (L := L) f) := by
  unfold value
  fun_prop

theorem pad (h : ν.Push μ (Prod.fst ∘ e)) :
    (ν.mass e,ν.posterior (Prod.fst ∘ e) (Prod.snd ∘ e)) ∈ allowed μ L := by
  let p := Prod.fst ∘ e
  let q := Prod.snd ∘ e
  refine ⟨⟨Weighted.pad h,⟨fun l z => ν.posterior_nonneg _ z _ l,
    fun l z => ν.posterior_le_one _ z _ l⟩⟩,mem_iInter.mpr fun i => ?_⟩
  have a : Weighted.mass (ν.mass e) Prod.snd i.2 = ν.mass q i.2 :=
    Weighted.mass_eq (ρ := ν) (e := e) (fun _ => rfl) Prod.snd _
  exact (congrArg (· * ν.posterior p q i.2 i.1) a).trans (ν.posterior_weight p i.1 q i.2)

theorem average {a : Table E L} (b : a ∈ allowed μ L) (m : ∀ i, ν.mass e i = a.1 i)
    (f : (E → ℝ) → ℝ) :
    value f a = ν.p.expect (fun w =>
      f (ν.posterior (Prod.fst ∘ e) (Prod.snd ∘ e) (e w).2)) := by
  let q := Prod.snd ∘ e
  have p (w) : a.2 (e w).2 = ν.posterior (Prod.fst ∘ e) q (e w).2 := by
    funext z
    have l : ν.mass q (e w).2 * a.2 (e w).2 z = ν.mass e (z,(e w).2) := by
      rw [show ν.mass q (e w).2 = Weighted.mass a.1 Prod.snd (e w).2 from
        (Weighted.mass_eq m Prod.snd _).symm,m]
      exact mem_iInter.mp b.2 (z,(e w).2)
    exact mul_left_cancel₀ (ν.mass_pos q w).ne' (l.trans
      (ν.posterior_weight (Prod.fst ∘ e) z q (e w).2).symm)
  have k := ν.group_on e Finset.univ (fun _ => Finset.mem_univ _) (fun i => f (a.2 i.2))
  simp_rw [m,p] at k
  exact k

end Rati.Condensation.TwoReader.Experiment.PosteriorTable
