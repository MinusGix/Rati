/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPlateau

/-!
# Precisely which fixed mask laws can help immediately?

The two event probabilities at the crossing give a necessary and
sufficient test. A pair passing the test can keep using those events
all the way to noise 0.17.
-/

noncomputable section
namespace Rati.Condensation
open Set TwoReader

namespace NoisyParity.Masks
open Priority

variable {U V : Type} [Fintype U] [Fintype V]
  {μ : Law U} {ν : Law V} {n : Noise}

theorem swap_push (n : Noise) (μ : Law U) (ν : Law V) :
    (law n μ ν).Push (law n ν μ) Prod.swap := by
  intro w
  have h := Axis.swap n (Axis.ofMask μ) (Axis.ofMask ν)
  exact ((Axis.ofMask_push n μ ν).mass Prod.swap w).symm.trans
    ((h.comp (Axis.ofMask_push n ν μ)) w)

private theorem fixed_swap_le (n : Noise) (μ : Law U) (ν : Law V) :
    fixedValue n ν μ ≤ fixedValue n μ ν := by
  obtain ⟨F,inst,ρ,p,_,s,_,push,_,eq⟩ := fixed_minimum n μ ν
  have h := push.comp (swap_push n μ ν)
  have flip (i : Bool) :
      ρ.given s (obs i ∘ (Prod.swap ∘ p)) = ρ.given s (obs (!i) ∘ p) := by
    rw [Law.given,Law.given]
    apply congrArg₂ (· - ·) <;> apply ρ.H_congr <;> cases i <;> simp [obs]
  refine (fixed_le h (raw_decodes (fun i => obs i ∘ (Prod.swap ∘ p)) s)).trans_eq ?_
  rw [← eq,raw_worst,raw_worst,objective,objective,info_reports push,info_reports h,
    flip,flip,Bool.not_true,Bool.not_false,max_comm (ρ.given s (obs true ∘ p)),
    add_right_comm _ (ρ.given s (obs true ∘ p))]

theorem fixed_swap (n : Noise) (μ : Law U) (ν : Law V) :
    fixedValue n μ ν = fixedValue n ν μ :=
  le_antisymm (fixed_swap_le n ν μ) (fixed_swap_le n μ ν)

private theorem saves_in_order (a : Weak.HasEvent μ star.q) (b : Weak.HasEvent ν star.r)
    (high : star.p < n.p) (cap : n.p ≤ 0.17) : fixedValue n μ ν < n.target := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine (fixed_le (law n μ ν).push_id (raw_decodes obs (priority u v))).trans_lt ?_
  change worst (law n μ ν) obs (raw obs (priority u v)) < n.target
  rw [worst_eq,hu,hv,target_eq n cap]
  exact star.improves high cap

/-- A fixed pair that supplies the crossing rates wins throughout the
first interval, without retuning either event. -/
theorem Weak.Fits.saves (fit : Weak.Fits crossingNoise μ ν)
    (high : star.p < n.p) (cap : n.p ≤ 0.17) : Weak.CanSave n μ ν := by
  rw [Weak.Fits,crossing_marks.1,crossing_marks.2] at fit
  rw [← fixed_lt_iff]
  rcases fit with ⟨a,b⟩|⟨a,b⟩
  · exact saves_in_order a b high cap
  rw [fixed_swap]
  exact saves_in_order a b high cap

/-- The exact criterion for a *fixed* pair of mask laws to start
helping arbitrarily close to the unrestricted crossing. -/
theorem onset_iff :
    (∀ ε : ℝ, 0 < ε → ∃ n : Noise, n.p ∈ Ioo star.p (star.p + ε) ∧ Weak.CanSave n μ ν) ↔
      Weak.Fits crossingNoise μ ν := by
  constructor
  · intro h
    by_contra miss
    obtain ⟨ε,pos,no⟩ := fixed_plateau miss
    obtain ⟨n,hp,yes⟩ := h ε pos
    exact (fixed_lt_iff.mpr yes).ne (no n hp.2)
  intro fit ε pos
  obtain ⟨p,lo,u⟩ := exists_between (lt_min (lt_add_of_pos_right star.p pos)
    (show star.p < 0.17 from star.noise.2.trans (by norm_num [pHi])))
  obtain ⟨a,b⟩ := lt_min_iff.mp u
  let n : Noise := ⟨p, crossingNoise.pos.trans lo, by linarith⟩
  exact ⟨n,⟨lo,a⟩,fit.saves lo b.le⟩

/-- Immediately above the unrestricted threshold the answer for
specified laws is constant. The size of this interval may depend
on the laws. -/
theorem fixed_onset (μ : Law U) (ν : Law V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : Noise, n.p ∈ Ioo star.p (star.p + ε) →
      (Weak.CanSave n μ ν ↔ Weak.Fits crossingNoise μ ν) := by
  by_cases fit : Weak.Fits crossingNoise μ ν
  · have h : star.p < 0.17 :=
      star.noise.2.trans (by norm_num [pHi])
    refine ⟨_,sub_pos.mpr h,fun n hn => ⟨fun _ => fit,fun _ => fit.saves hn.1 ?_⟩⟩
    linarith only [hn.2]
  obtain ⟨ε,pos,no⟩ := fixed_plateau fit
  exact ⟨ε,pos,fun n hn => iff_of_false (fun yes => (fixed_lt_iff.mpr yes).ne (no n hn.2)) fit⟩

end NoisyParity.Masks

end Rati.Condensation
