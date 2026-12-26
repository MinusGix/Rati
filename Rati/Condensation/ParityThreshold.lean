/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityImprovement
import Rati.Condensation.ParityMaskBound
import Rati.Condensation.ParityReduction

/-!
# When do independent masks help?

Lean proves the strict upper side, the reduction to four reports per
reader and the equivalence below. The remaining small-table bound
is an explicit hypothesis. See docs/PARITY_THRESHOLD.md for the
separate computer-assisted proof.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real TwoReader Priority

/-- Some choice of independent private masks permits a strict improvement
over the unrestricted fair binary minimum. -/
def Helps (n : Noise) : Prop :=
  ∃ (U V E : Type) (_ : Fintype U) (_ : Fintype V) (_ : Fintype E)
    (μ : Law U) (ν : Law V) (ρ : Law E) (proj : E → World U V)
    (Y : Finset Bool → Type) (a : (B : Finset Bool) → E → Y B),
    ρ.Push (law n μ ν) proj ∧ Decodes (fun i => obs i ∘ proj) a ∧
    worst ρ (fun i => obs i ∘ proj) a < n.target

theorem helps_of_above (n : Noise) (above : star.p < n.p) : Helps n := by
  obtain ⟨μ,ν,v,dec,lt⟩ := Priority.binary n above
  exact ⟨Bool,Bool,World Bool Bool,inferInstance,inferInstance,inferInstance,μ,ν,
    law n μ ν,id,_,raw obs (priority id v),(law n μ ν).push_id,dec,lt⟩

theorem helps_iff_small (n : Noise) :
    Helps n ↔ ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : Axis I) (y : Axis J)
      (s : I × J → Fin 16), Fintype.card I ≤ 4 ∧ Fintype.card J ≤ 4 ∧
      Axis.cost n x y s < n.target := by
  constructor
  · rintro ⟨U,V,E,_,_,_,μ,ν,ρ,proj,Y,a,push,dec,lt⟩
    obtain ⟨I,J,_,_,x,y,s,hi,hj,le⟩ := Axis.reduce_model push dec
    exact ⟨I,J,inferInstance,inferInstance,x,y,s,hi,hj,le.trans_lt lt⟩
  · rintro ⟨I,J,_,_,x,y,s,_,_,lt⟩
    obtain ⟨U,V,_,_,μ,ν,t,le,_⟩ := Axis.to_masks n x y s
    refine ⟨U,V,World U V,inferInstance,inferInstance,inferInstance,μ,ν,law n μ ν,id,_,
      raw obs t,(law n μ ν).push_id,raw_decodes _ _,?_⟩
    exact (raw_worst (law n μ ν) obs t).trans_lt (le.trans_lt lt)

theorem Axis.rare {I J S : Type} [Fintype I] [Fintype J]
    {n : Noise} {x : Axis I} {y : Axis J} {s : I × J → S}
    (hi : n.p ≤ star.p) (cheap : Axis.cost n x y s < n.target) :
    ∃ z, 1 - (Axis.table n x y).mass s z < 0.356 := by
  obtain ⟨U,V,_,_,μ,ν,t,le,mass,_⟩ := Axis.to_masks n x y s
  have lt := le.trans_lt cheap
  rw [objective, Noise.target, max_lt_iff, max_lt_iff, lt_min_iff] at lt
  have small : (law n μ ν).given t (obs false ∘ id) + (law n μ ν).given t (obs true ∘ id) <
      binEntropy n.p := by
    simp only [Function.comp_id]
    linarith only [lt.1.1.1, (lt_min_iff.mp lt.1.2).1]
  obtain ⟨e,h⟩ := common_label (law n μ ν).push_id t small
  have inc := binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le, by linarith [n.small]⟩
    (by norm_num [pHi]) (hi.trans star.noise.2.le)
  have lower := (log_lt_log_iff (by norm_num : (0 : ℝ) < 1-0.356)
    ((law n μ ν).mass_pos t e)).mp (by linarith only [h, inc, surprise])
  exact ⟨t e, by rw [← mass]; linarith⟩

/-- The remaining assertion checked outside Lean. Only the displayed interval,
small tables and common labels have to be considered. -/
def FourReportBound : Prop :=
  ∀ (n : Noise), 0.11 ≤ n.p → n.p ≤ star.p →
    ∀ {I J : Type} [Fintype I] [Fintype J] (x : Axis I) (y : Axis J) (s : I × J → Fin 16),
      Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
      (∃ z, 1 - (Axis.table n x y).mass s z < 0.356) →
      binEntropy n.p / 2 ≤ Axis.cost n x y s

theorem sharp_iff :
    FourReportBound ↔ ∀ n : Noise, Helps n ↔ star.p < n.p := by
  constructor
  · intro bound n
    refine ⟨?_, helps_of_above n⟩
    intro h
    by_contra! hi
    rcases le_total n.p 0.11 with low | lo
    · obtain ⟨U,V,E,_,_,_,μ,ν,ρ,proj,Y,a,push,dec,lt⟩ := h
      exact lt.not_ge ((min_le_left _ _).trans (low_noise_lower push dec (low_of_le low)))
    obtain ⟨I,J,_,_,x,y,s,hi',hj,lt⟩ := (helps_iff_small n).mp h
    exact lt.not_ge ((min_le_left _ _).trans (bound n lo hi x y s hi' hj (Axis.rare hi lt)))
  · intro sharp n _ hi I J _ _ x y s a b _
    by_contra! cheap
    rw [← target_eq n (hi.trans star.hp.2)] at cheap
    exact hi.not_gt ((sharp n).mp ((helps_iff_small n).mpr
      ⟨I,J,inferInstance,inferInstance,x,y,s,a,b,cheap⟩))

/-- Below and at the threshold, AND is optimal for each *fixed* pair of masks,
conditional only on the small-table bound. -/
theorem minimum_of_four (bound : FourReportBound) (n : Noise) (hi : n.p ≤ star.p)
    {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    IsLeast {r : ℝ | ∃ (E : Type) (_ : Fintype E) (ρ : Law E) (proj : E → World U V)
        (Y : Finset Bool → Type) (a : (B : Finset Bool) → E → Y B),
      ρ.Push (law n μ ν) proj ∧ Decodes (fun i => obs i ∘ proj) a ∧
        worst ρ (fun i => obs i ∘ proj) a = r} (binEntropy n.p / 2) := by
  rw [← target_eq n (hi.trans star.hp.2)]
  constructor
  · obtain ⟨s,_,dec,eq⟩ := attainable n μ ν
    exact ⟨World U V,inferInstance,law n μ ν,id,_,raw obs s,(law n μ ν).push_id,dec,eq⟩
  · rintro _ ⟨E,_,ρ,proj,Y,a,push,dec,rfl⟩
    by_contra! cheap
    exact hi.not_gt (((sharp_iff.mp bound) n).mp
      ⟨U,V,E,inferInstance,inferInstance,inferInstance,μ,ν,ρ,proj,Y,a,push,dec,cheap⟩)

end Rati.Condensation.NoisyParity.Masks
