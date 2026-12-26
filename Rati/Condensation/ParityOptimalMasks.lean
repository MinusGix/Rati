/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAllTies
import Rati.Condensation.ParityFlagCount

/-!
# The exact resources for noisy parity

Below and at the crossing any pair of masks suffices. Above it only
two subset probabilities matter. The alternatives can also be told
apart by counting the realized shared labels.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Weak
variable {n : Noise} {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}

namespace TiesOnFour
variable (h : TiesOnFour n)
include h

/-- Every usable pair admits a deterministic realization on its
original space, with raw private records. -/
theorem realize (usable : n.p ≤ star.p ∨ Fits n μ ν) :
    ∃ s : World U V → Bool × Bool, worst (law n μ ν) obs (raw obs s) = optimum n := by
  rcases le_or_gt n.p star.p with lo|hi
  · let s := fun w : World U V => (gate true (bits w),false)
    have gate : GateShared id s := ⟨true,by simp [s]⟩
    refine ⟨s,?_⟩
    rw [raw_worst,h.value,pinScore_before n lo]
    exact gate.cost (law n μ ν).push_id
  obtain ⟨s,form⟩ := (usable.resolve_left hi.not_ge).table
  refine ⟨s,?_⟩
  rw [raw_worst,h.value]
  exact (h.shared_iff (law n μ ν).push_id).mpr (Or.inr ⟨hi.le,s,form,rfl⟩)

/-- Below and at the crossing the AND gate works for all mask laws.
Above it the two required event probabilities are necessary, even
with arbitrary hidden randomness and arbitrary private slots. -/
theorem mask_iff : Attains n μ ν ↔ n.p ≤ star.p ∨ Fits n μ ν := by
  constructor
  · rintro ⟨_,_,_,_,_,_,push,dec,opt⟩
    rcases ((h.optimal_iff push dec).mp opt).1 with ⟨lo,_⟩|⟨_,form⟩
    · exact Or.inl lo
    exact Or.inr form.fits
  intro usable
  obtain ⟨s,cost⟩ := h.realize usable
  exact ⟨_,_,law n μ ν,id,_,raw obs s,(law n μ ν).push_id,raw_decodes obs s,cost⟩

theorem identical_lower (hi : star.p < n.p) (e : Attains n μ μ) : 3 ≤ Fintype.card U :=
  ((h.mask_iff.mp e).resolve_left hi.not_ge).identical_lower (pinScore_pinned n hi.le)

theorem identical_ternary : ∃ μ : Law (Option Bool), Attains n μ μ := by
  rcases le_total n.p star.p with lo|hi
  · exact ⟨uniform _,h.mask_iff.mpr (Or.inl lo)⟩
  obtain ⟨μ,fit⟩ := fits_ternary (pinScore_pinned n hi)
  exact ⟨μ,h.mask_iff.mpr (Or.inr fit)⟩

theorem identical_strict (hi : star.p < n.p) (small : Fintype.card U ≤ 2)
    {proj : E → World U U} (push : ρ.Push (law n μ μ) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) :
    optimum n < worst ρ (fun i => obs i ∘ proj) a := by
  refine lt_of_le_of_ne (optimum_le push dec) fun eq => ?_
  have e : Attains n μ μ := ⟨_,inferInstance,ρ,proj,_,a,push,dec,eq.symm⟩
  exact (by decide : ¬ 3 ≤ 2) ((h.identical_lower hi e).trans small)

theorem labels (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (opt : worst ρ (fun i => obs i ∘ proj) a = optimum n) :
    (n.p ≤ star.p ∧ (range (a Finset.univ)).ncard = 2) ∨
    (star.p ≤ n.p ∧ (range (a Finset.univ)).ncard = 3) := by
  rcases ((h.optimal_iff push dec).mp opt).1 with ⟨lo,gate⟩|⟨hi,pin⟩
  · exact Or.inl ⟨lo,gate.labels push⟩
  exact Or.inr ⟨hi,pin.labels push (pinScore_pinned n hi)⟩

end TiesOnFour

/-- At the crossing one can tell the two kinds of solution apart
by their information. A gate always gives each reader strictly more
information about the message than about the other report. -/
theorem GateShared.info_gt {S : Type} {s : E → S}
    (form : GateShared proj s) (push : ρ.Push (law n μ ν) proj) (i : Bool) :
    info ρ (fun j => obs j ∘ proj) < ρ.H s - ρ.given s (obs i ∘ proj) := by
  have c := strictConcave_binEntropy.2
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (by norm_num) (show 0 < 1 - 2 * n.p by linarith [n.small])
    (show 0 < 2 * n.p by linarith [n.pos]) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,binEntropy_zero,binEntropy_two_inv] at c
  rw [show 2 * n.p * (2:ℝ)⁻¹ = n.p by ring] at c
  have d := binary_chord (p := (1 - n.p) / 2) (by linarith [n.small]) (by linarith [n.pos])
  rw [info_reports push,(form.budgets push).1,(form.budgets push).2]
  linarith only [c,d]

/-- For an optimal shared record the pairwise-information identity
holds exactly in the three-label case. -/
theorem OptimalShared.balanced_iff_three {S : Type} {s : E → S}
    (form : OptimalShared n μ ν proj s) (push : ρ.Push (law n μ ν) proj) (i : Bool) :
    ρ.H s - ρ.given s (obs i ∘ proj) = info ρ (fun j => obs j ∘ proj) ↔ (range s).ncard = 3 := by
  rcases form with ⟨_,g⟩|⟨hi,p⟩
  · rw [g.labels push]
    exact iff_of_false (g.info_gt push i).ne' (by decide)
  have root := pinScore_pinned n hi
  obtain ⟨e,b⟩ := p.budgets push root
  rw [p.labels push root,info_reports push,e,b,add_sub_cancel_right]
  exact iff_of_true rfl rfl

/-- Which counts are possible at the optimum for two given mask laws?
Allow all extensions and shared alphabets. By the raw-slot theorem
a shared record with this cost can always be completed to a solution. -/
theorem TiesOnFour.count_iff (h : TiesOnFour n) (k : ℕ) :
    (∃ (E S : Type) (_ : Fintype E) (ρ : Law E) (proj : E → World U V) (s : E → S),
      ρ.Push (law n μ ν) proj ∧ objective ρ (fun i => obs i ∘ proj) s = optimum n ∧
      (range s).ncard = k) ↔
    (n.p ≤ star.p ∧ k = 2) ∨ (star.p ≤ n.p ∧ Fits n μ ν ∧ k = 3) := by
  rw [h.value]
  constructor
  · rintro ⟨_,_,_,_,_,_,push,eq,rfl⟩
    rcases (h.shared_iff push).mp eq with ⟨lo,g⟩|⟨hi,p⟩
    · exact Or.inl ⟨lo,g.labels push⟩
    exact Or.inr ⟨hi,p.fits,p.labels push (pinScore_pinned n hi)⟩
  rintro (⟨lo,rfl⟩|⟨hi,fit,rfl⟩)
  · let s : World U V → Bool := gate true ∘ bits
    have g : GateShared id s := ⟨true,fun _ _ => Iff.rfl⟩
    refine ⟨_,_,_,law n μ ν,id,s,(law n μ ν).push_id,?_,g.labels (law n μ ν).push_id⟩
    exact (h.shared_iff (law n μ ν).push_id).mpr (Or.inl ⟨lo,g⟩)
  obtain ⟨s,p⟩ := fit.table
  have form : PinnedShared n μ ν id s := ⟨s,p,rfl⟩
  exact ⟨_,_,_,law n μ ν,id,s,(law n μ ν).push_id,
    (h.shared_iff (law n μ ν).push_id).mpr (Or.inr ⟨hi,form⟩),
    form.labels (law n μ ν).push_id (pinScore_pinned n hi)⟩

end Rati.Condensation.NoisyParity.Masks
