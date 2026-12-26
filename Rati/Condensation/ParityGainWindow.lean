/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityGainRate
import Rati.Condensation.ParityPeak
import Rati.Condensation.ParityCorrelation
import Rati.Condensation.ParityFrequentTie

/-!
# A narrower window for a frequent label

Compare entropy of the exceptional event to the sharp square rate.
Two chords of binary entropy give a common price over the entire
intermediate range. Every decimal bound here is checked in Lean.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set

open Priority Weak Rati.Condensation.Bracket

namespace GainWindow
variable {n : Noise} {p m : ℝ}

private theorem chord {a b r s : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (x : p ∈ Icc a b)
    (l : r + s * a < binEntropy a) (u : r + s * b < binEntropy b) :
    r + s * p < binEntropy p := by
  rw [← segment_eq_Icc (x.1.trans x.2)] at x
  obtain ⟨c,d,hc,hd,e,rfl⟩ := x
  have h := strictConcave_binEntropy.concaveOn.2 ha hb hc hd e
  simp only [smul_eq_mul] at h ⊢
  apply lt_of_lt_of_le _ h
  have eq := congrArg (fun t => t * r) e
  rcases hc.eq_or_lt with same|lt
  · subst c
    have : d = 1 := by linarith
    simpa [this]
  linarith only [mul_lt_mul_of_pos_left l lt,mul_le_mul_of_nonneg_left u.le hd,eq]

private theorem line (a b r s : ℚ) (ha : a ∈ Ioo (0 : ℚ) 1) (hb : b ∈ Ioo (0 : ℚ) 1)
    (l : r + s * a < (binary a).lo) (u : r + s * b < (binary b).lo) :
    ∀ p ∈ Icc (a : ℝ) b, (r : ℝ) + (s : ℝ) * p < binEntropy p := by
  have h := (Rat.cast_lt (K := ℝ)).mpr l |>.trans_le (binary_spec ha).1
  have g := (Rat.cast_lt (K := ℝ)).mpr u |>.trans_le (binary_spec hb).1
  push_cast at h g
  intro p hp
  exact chord (Ioo_subset_Icc_self (by simp only [mem_Ioo] at ha ⊢; exact_mod_cast ha))
    (Ioo_subset_Icc_self (by simp only [mem_Ioo] at hb ⊢; exact_mod_cast hb)) hp h g

private theorem budget (hp : p ∈ Icc (0.11 : ℝ) 0.30) :
    log 2 ≤ 0.73 * (1 - p) + p * binEntropy p + p ^ 2 / 2 := by
  have pos : 0 < p := by linarith [hp.1]
  rcases le_total p 0.14 with l|u
  · have h := line 0.11 0.14 0.13 1.96 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) p (by norm_num at hp l ⊢; exact ⟨hp.1,l⟩)
    norm_num at h
    linarith only [ln_two.2,mul_lt_mul_of_pos_left h pos,sq_nonneg (4.92 * p - 0.60)]
  have h := line 0.14 0.30 0.224 1.28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p (by norm_num at hp u ⊢; exact ⟨u,hp.2⟩)
  norm_num at h
  linarith only [ln_two.2,mul_lt_mul_of_pos_left h pos,sq_nonneg (3.56 * p - 0.506)]

theorem price (hn : n.p ∈ Icc (0.11 : ℝ) 0.30) :
    binEntropy ((1 - n.p) / 2) - binEntropy n.p ≤
      (1.46 - 2 * binEntropy n.p) * ((1 - n.p) / 2) := by
  let u : Noise := ⟨(1 - n.p) / 2,by linarith [n.small],by linarith [n.pos]⟩
  have k : corr u = n.p := by unfold corr u; dsimp; ring
  have h := info_lower u
  rw [k] at h
  change n.p ^ 2 / 2 ≤ log 2 - binEntropy ((1 - n.p) / 2) at h
  linarith only [h,budget hn]

theorem peak (n : Noise) : 2 * pinScore n ≤ 0.438 := by
  have low := binEntropy_strictMonoOn.monotoneOn
    ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ (by norm_num [pHi]) star.noise.2.le
  have hi : Holds ⟨0.438,0.438⟩ ((0.438 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have h := (binary_spec (show pHi ∈ Ioo (0 : ℚ) 1 by decide +kernel)).lt hi
    (by decide +kernel)
  norm_num at h
  linarith only [(pinScore_peak n).1,low,h]

/-- Cheap singletons bound entropy of the binary event that the
shared label differs from its most common value. -/
theorem mass_cost {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
    {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) (s : E → S) (z : S)
    (hn : n.p ∈ Icc (0.11 : ℝ) 0.30) :
    max (binEntropy (1 - ρ.mass s z) - (ρ.given s (obs false ∘ proj) +
      ρ.given s (obs true ∘ proj))) (gain ρ s (obs false ∘ proj) (obs true ∘ proj)) ≤
      (1.46 - 2 * binEntropy n.p) * (1 - ρ.mass s z) := by
  classical
  have h : binEntropy (1 - ρ.mass s z) ≤ ρ.H s := by
    let c := fun w => decide (s w = z)
    have prob : ρ.mass c true = ρ.mass s z := by simp [Law.mass,c]
    have read : Function.FactorsThrough c s := by intro u v eq; simp [c,eq]
    simpa [Law.H_binary,prob,binEntropy_one_sub] using ρ.H_mono read
  exact (max_le (sub_le_sub h le_rfl) le_rfl).trans
    (gain_rate push s z (by linarith only [ln_two.2]) (price hn))

theorem upper (hm : m ≤ 0.356) (cap : 2 * pinScore n ≤ binEntropy n.p)
    (cost : binEntropy m ≤ 2 * pinScore n + (1.46 - 2 * binEntropy n.p) * m) :
    m < 0.31 := by
  by_contra! lo
  have h := line 0.31 0.356 0.438 0.584 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) m (by norm_num at lo hm ⊢; exact ⟨lo,hm⟩)
  norm_num at h
  linarith only [cost,h,mul_le_mul_of_nonneg_right cap (show 0 ≤ m by linarith),
    mul_le_mul_of_nonneg_right (peak n) (show 0 ≤ 1 - 2 * m by linarith)]

theorem exclude (hm : m ≤ 0.356) (cap : 2 * pinScore n ≤ binEntropy n.p)
    (cost : binEntropy m ≤ 2 * pinScore n + (1.46 - 2 * binEntropy n.p) * m)
    (save : log 2 - binEntropy n.p - pinScore n ≤ (1.46 - 2 * binEntropy n.p) * m)
    (low : binEntropy n.p ≤ 0.357) : False := by
  have lo : 0.211 ≤ m := by
    by_contra! lt
    linarith only [mul_lt_mul_of_pos_left lt (show 0 < 1.46 - 2 * binEntropy n.p by linarith),
      ln_two.1,save,cap,low]
  have h := line 0.211 0.356 0.357 0.746 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) m (by norm_num at lo hm ⊢; exact ⟨lo,hm⟩)
  norm_num at h
  linarith only [cost,h,cap,mul_le_mul_of_nonneg_right low
    (show 0 ≤ 1 - 2 * m by linarith)]

theorem low (hn : n.p ≤ 0.115) : binEntropy n.p ≤ 0.357 := by
  have hi : Holds ⟨0.357,0.357⟩ ((0.357 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have h := (binary_spec (show (0.115 : ℚ) ∈ Ioo 0 1 by decide +kernel)).lt hi
    (by decide +kernel)
  norm_num at h
  exact (binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le,by linarith [n.small]⟩
    (by norm_num) hn).trans (by norm_num; exact h.le)

open TwoReader

theorem frequent {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
    {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) {s : E → S} {z : S}
    (hn : n.p ∈ Icc (0.11 : ℝ) 0.30)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ pinScore n)
    (pos : 0 < ρ.mass s z) (freq : -log (ρ.mass s z) ≤ 2 * pinScore n) :
    1 - ρ.mass s z < 0.31 ∧ 0.115 < n.p := by
  have lower := (log_le_log_iff (by norm_num : (0 : ℝ) < 1 - 0.356) pos).mp
    (by linarith only [pinScore_cap n,freq])
  have hm : 1 - ρ.mass s z ≤ 0.356 := by linarith only [lower]
  have c : 2 * pinScore n ≤ binEntropy n.p := by linarith only [(pinScore_budget n).2]
  rw [objective,info_reports push,max_le_iff,max_le_iff] at cheap
  obtain ⟨a,b⟩ := max_le_iff.mp (mass_cost push s z hn)
  have cost : binEntropy (1 - ρ.mass s z) ≤ 2 * pinScore n +
      (1.46 - 2 * binEntropy n.p) * (1 - ρ.mass s z) := by
    linarith only [cheap.1.1,cheap.1.2,a]
  refine ⟨upper hm c cost,?_⟩
  by_contra! small
  unfold gain at b
  exact exclude hm c cost (by linarith only [cheap.2,b]) (low small)

theorem table {I J S : Type} [Fintype I] [Fintype J]
    {x : Axis I} {y : Axis J} {s : I × J → S} {z : S} (hn : n.p ≤ 0.30)
    (cheap : Axis.cost n x y s ≤ pinScore n) (pos : 0 < (Axis.table n x y).mass s z)
    (freq : -log ((Axis.table n x y).mass s z) ≤ 2 * pinScore n) :
    1 - (Axis.table n x y).mass s z < 0.31 ∧ 0.115 < n.p := by
  obtain ⟨U,V,_,_,μ,ν,t,le,mass,_⟩ := Axis.to_masks n x y s
  rw [← mass] at pos freq ⊢
  rcases le_total n.p 0.11 with lo|hi
  · exact (no_frequent_low (law n μ ν).push_id (low_of_le lo) (le.trans cheap) ⟨z,pos,freq⟩).elim
  exact frequent (law n μ ν).push_id ⟨hi,hn⟩ (le.trans cheap) pos freq

end GainWindow

end Rati.Condensation.NoisyParity.Masks
