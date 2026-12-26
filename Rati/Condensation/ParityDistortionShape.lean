/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortion

/-!
# Curvature and inversion of the prediction frontier
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

variable {t u a v : ℝ} {n : Noise}

theorem Supports.compare (s : Supports n t a) (hu : u ∈ Icc 0 n.p) :
    cost n.p t + a * (binEntropy t - binEntropy u) ≤ cost n.p u := by
  obtain ⟨F,B,_,_,μ,z,q,d,_,_,p,c,h,_⟩ := witness n hu
  have b := (s p q).trans ((meanHelp_le _ _ _).trans_eq c)
  rwa [privateTotal,h,h,add_self_div_two] at b

variable (n)

/-- The entropy drop gives a global one-sided modulus of continuity. -/
theorem drop_bounds (ht : t ∈ Icc 0 n.p) (hu : u ∈ Icc 0 n.p) (lt : t < u) :
    0 < cost n.p t - cost n.p u ∧
      cost n.p t - cost n.p u ≤ binEntropy u - binEntropy t := by
  have m (x : ℝ) (hx : x ∈ Icc 0 n.p) : x ∈ Icc (0 : ℝ) (2⁻¹) :=
    ⟨hx.1,by linarith only [hx.2,n.small]⟩
  have gap := sub_pos.mpr (binEntropy_strictMonoOn (m t ht) (m u hu) lt)
  obtain ⟨a,ha,s⟩ := support_at n hu
  obtain ⟨b,hb,r⟩ := support_at n ht
  exact ⟨by linarith only [s.compare ht,mul_pos ha.1 gap],
    by linarith only [r.compare hu,mul_nonneg (sub_nonneg.mpr hb.2) gap.le]⟩

theorem falls : StrictAntiOn (cost n.p) (Icc 0 n.p) :=
  fun _ ht _ hu lt => sub_pos.mp (drop_bounds n ht hu lt).1

theorem modulus (ht : t ∈ Icc 0 n.p) (hu : u ∈ Icc 0 n.p) :
    |cost n.p t - cost n.p u| ≤ |binEntropy t - binEntropy u| := by
  have asc {x y : ℝ} (hx : x ∈ Icc 0 n.p) (hy : y ∈ Icc 0 n.p) (h : x < y) :
      |cost n.p x - cost n.p y| ≤ |binEntropy x - binEntropy y| := by
    obtain ⟨l,r⟩ := drop_bounds n hx hy h
    rw [abs_of_pos l,abs_sub_comm (binEntropy x)]
    exact r.trans (le_abs_self _)
  rcases lt_trichotomy t u with lt|rfl|gt
  · exact asc ht hu lt
  · simp
  rw [abs_sub_comm,abs_sub_comm (binEntropy t)]
  exact asc hu ht gt

theorem continuous_cost : ContinuousOn (cost n.p) (Icc 0 n.p) := by
  apply Metric.continuousOn_iff.mpr
  intro t ht ε pos
  obtain ⟨δ,hδ,k⟩ := Metric.continuous_iff.mp
    (show Continuous binEntropy by fun_prop) t ε pos
  refine ⟨δ,hδ,fun u hu h => ?_⟩
  rw [Real.dist_eq]
  exact (modulus n hu ht).trans_lt (by rw [← Real.dist_eq]; exact k u h)

/-- Strict curvature holds across the change of posterior formula. -/
theorem strictly_convex : StrictConvexOn ℝ (Icc 0 n.p) (cost n.p) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy ne b c hb hc bc
  have mem (w : ℝ) (hw : w ∈ Icc 0 n.p) : w ∈ Icc (0 : ℝ) 1 :=
    ⟨hw.1,by linarith only [hw.2,n.small]⟩
  have gap := strictConcave_binEntropy.2 (mem x hx) (mem y hy) ne hb hc bc
  let z := b • x + c • y
  have hz : z ∈ Icc 0 n.p := convex_Icc _ _ hx hy hb.le hc.le bc
  obtain ⟨a,ha,s⟩ := support_at n hz
  have eq (w : ℝ) : b*w + c*w = w := by rw [← add_mul,bc,one_mul]
  change b * binEntropy x + c * binEntropy y < binEntropy z at gap
  change cost n.p z < b * cost n.p x + c * cost n.p y
  linarith only [mul_le_mul_of_nonneg_left (s.compare hx) hb.le,
    mul_le_mul_of_nonneg_left (s.compare hy) hc.le,eq (cost n.p z),eq (a*binEntropy z),
    mul_lt_mul_of_pos_left gap ha.1]

theorem cost_zero : cost n.p 0 = binEntropy n.p := by
  rw [cost_product n n.pos.le (by linarith only [n.pos]),binEntropy_zero,sub_zero]

theorem cost_free : cost n.p n.p = binaryRate n.p := ite_eq_left le_rfl

/-- For every cost between full disclosure and the unconstrained
optimum there is exactly one best prediction target. -/
theorem inverse (h : v ∈ Icc (binaryRate n.p) (binEntropy n.p)) :
    ∃! t, t ∈ Icc 0 n.p ∧ cost n.p t = v := by
  rw [← cost_zero n,← cost_free n] at h
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc' n.pos.le (continuous_cost n) h
  exact ⟨t,⟨ht,e⟩,fun _ w => (falls n).injOn w.1 ht (w.2.trans e.symm)⟩

theorem improve_target (ht : 0 < t) (h : cost n.p t < v) :
    ∃ u ∈ Icc 0 n.p, u < t ∧ cost n.p u < v := by
  rcases lt_or_ge n.p t with hi|lo
  · rw [cost,ite_eq_left hi.le] at h
    exact ⟨_,⟨n.pos.le,le_rfl⟩,hi,(cost_free n).trans_lt h⟩
  have gap := falls n (show 0 ∈ Icc 0 n.p from ⟨le_rfl,n.pos.le⟩) ⟨ht.le,lo⟩ ht
  obtain ⟨w,low,high⟩ := exists_between (lt_min h gap)
  obtain ⟨u,mem,eq⟩ := intermediate_value_Ioo' ht.le
    ((continuous_cost n).mono (Icc_subset_Icc_right lo)) (show w ∈ Ioo _ _ from
      ⟨low,high.trans_le (min_le_right _ _)⟩)
  exact ⟨u,⟨mem.1.le,mem.2.le.trans lo⟩,mem.2,eq.trans_lt (high.trans_le (min_le_left _ _))⟩

end Rati.Condensation.NoisyParity.Words.Distortion
