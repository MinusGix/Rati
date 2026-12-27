/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneRegion

/-!
# Prescribed prices for a single message in either direction
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable {U V : Type} [Fintype U] [Fintype V]
  {μ : Law U} {ν : Law V} {n : Noise} {q r : ℝ}

/-- Separate messages with a trivial mask at the other end.
This also gives the exact one-sender price. -/
def solo (n : Noise) (μ : Law U) :=
  sInf (maxExcess '' Parallel.available n μ (uniform Unit))

theorem solo_min (n : Noise) (μ : Law U) :
    IsLeast (maxExcess '' Parallel.available n μ (uniform Unit)) (solo n μ) := by
  obtain ⟨c,k⟩ := Parallel.fixed_min n μ (uniform Unit)
  rwa [solo,k.csInf_eq]

theorem solo_le (n : Noise) (a : CanReveal μ q r) :
    solo n μ ≤ maxExcess (charges n q r) := by
  have z := Weak.HasEvent.empty (uniform Unit)
  exact (solo_min n μ).2 ⟨_,reveals n a ⟨z,z,by norm_num⟩,rfl⟩

private theorem unit_event (h : Weak.HasEvent (uniform Unit) q) : q = 0 ∨ q = 1 := by
  obtain ⟨f,rfl⟩ := h
  cases e : f () <;> simp [Law.mass,e,uniform]

theorem bit_price (n : Noise) : maxExcess (charges n 1 0) = binEntropy n.p := by
  have z : revealPrice n.p 0 0 = 0 := by
    simp [revealPrice,entry,mix]
  simp only [maxExcess,charges,revealCosts,z,reveal_bit,sub_self,sub_zero,
    (rect_pure _ _ _ _).2,max_eq_right (entropy_pos n).le,max_eq_left (entropy_pos n).le]

theorem solo_bit (n : Noise) (μ : Law U) : solo n μ ≤ binEntropy n.p :=
  (solo_le n ⟨Weak.HasEvent.full μ,Weak.HasEvent.empty μ,by norm_num⟩).trans_eq (bit_price n)

/-- An optimizer for separate messages with a trivial second law
can be chosen to use only the first sender. -/
theorem solo_events (n : Noise) (μ : Law U) :
    ∃ q r, CanReveal μ q r ∧ maxExcess (charges n q r) = solo n μ := by
  obtain ⟨q,r,s,t,a,b,k⟩ := reveal_minimum n μ (uniform Unit)
  have c := k.unique (solo_min n μ)
  by_cases h : s = 0 ∧ t = 0
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨q,r,a,c⟩
  have w : binEntropy n.p ≤ revealPrice n.p s t := by
    obtain ⟨l,r⟩ := side_le_reveal n b
    rcases unit_event b.1 with e|e
    · have t1 := (unit_event b.2.1).resolve_left (fun z => h ⟨e,z⟩)
      exact ((congrArg (side n.p) t1).trans (side_one _)).symm.trans_le r
    exact ((congrArg (side n.p) e).trans (side_one _)).symm.trans_le l
  refine ⟨1,0,⟨Weak.HasEvent.full μ,Weak.HasEvent.empty μ,by norm_num⟩,?_⟩
  rw [bit_price]
  exact (w.trans (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans_eq c).antisymm
    (solo_bit n μ)

/-- Choosing the sender amounts to taking the smaller of two
separate-message minima with one trivial mask. -/
def fixed (n : Noise) (μ : Law U) (ν : Law V) := min (solo n μ) (solo n ν)

theorem fixed_min (n : Noise) (μ : Law U) (ν : Law V) :
    IsLeast (maxExcess '' (Interactive.protocol 1).available n μ ν) (fixed n μ ν) := by
  constructor
  · rcases le_total (solo n μ) (solo n ν) with l|l
    · obtain ⟨q,r,a,b⟩ := solo_events n μ
      obtain ⟨f,_,k,e⟩ := realize n ν a
      exact ⟨_,(Interactive.protocol 1).sent n μ ν f ⟨_,_,k,fun _ _ => Iff.rfl⟩,
        (congrArg maxExcess e).trans (b.trans (min_eq_left l).symm)⟩
    obtain ⟨q,r,a,b⟩ := solo_events n ν
    obtain ⟨f,_,k,e⟩ := realize n μ a
    exact ⟨_,(Interactive.protocol 1).sent n μ ν (f ∘ Prod.swap)
      ⟨_,_,k.swap,fun _ _ => Iff.rfl⟩,(Axis.cost_swap n _ _ f).trans
        ((congrArg maxExcess e).trans (b.trans (min_eq_right l).symm))⟩
  rintro _ ⟨z,h,rfl⟩
  rcases feasible_iff.mp ⟨z,h,le_rfl⟩ with ⟨q,r,a,b⟩|⟨q,r,a,b⟩
  · exact (min_le_left _ _).trans ((solo_le n a).trans (maxExcess_mono b))
  refine (min_le_right _ _).trans (((solo_le n a).trans (maxExcess_mono b)).trans_eq ?_)
  simp [maxExcess,max_comm]

theorem solo_lt {t : ℝ} : solo n μ < t ↔ Beats n μ (uniform Unit) t := by
  obtain ⟨z,h,e⟩ := (solo_min n μ).1
  exact ⟨fun l => ⟨z,h,e.trans_lt l⟩,
    fun ⟨_,k,l⟩ => ((solo_min n μ).2 ⟨_,k,rfl⟩).trans_lt l⟩

theorem fixed_lt {t : ℝ} :
    fixed n μ ν < t ↔ Beats n μ (uniform Unit) t ∨ Beats n ν (uniform Unit) t := by
  rw [fixed,min_lt_iff,solo_lt,solo_lt]

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
