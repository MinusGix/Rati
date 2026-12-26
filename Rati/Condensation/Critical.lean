/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Overlap

/-! # Fixed points and critical prices for noisy bundles

The input transform is a probability generating function at 1 - t.
The price comparison uses masses of the two error endpoints added
together. See docs/PARITY_CRITICAL.md for the probabilistic applications.
-/

noncomputable section
namespace Rati.Condensation.Critical
open Real Filter Topology

/-- Pool b independent counts and retain each point with probability 1/b. -/
def thin (b : ℕ) (G : ℝ → ℝ) (t : ℝ) := G (t / b) ^ b

def poisson (θ t : ℝ) := exp (-θ * t)

theorem poisson_fixed (b : ℕ) (hb : 0 < b) (θ : ℝ) :
    thin b (poisson θ) = poisson θ := by
  have hn : (b : ℝ) ≠ 0 := by positivity
  funext t
  rw [thin, poisson, poisson, ← exp_nat_mul]
  congr 1
  field_simp

/-- Extend the logarithmic slope using its proposed limit at zero. -/
def rate (G : ℝ → ℝ) (θ t : ℝ) := if t = 0 then θ else -log (G t) / t

/-- Two stages of independent thinning multiply the pooling factors. -/
theorem thin_mul (b c : ℕ) (G : ℝ → ℝ) :
    thin (b*c) G = thin c (thin b G) := by
  funext t
  simp only [thin, Nat.cast_mul, pow_mul]
  rw [div_div, mul_comm (c : ℝ)]

/-- After n+1 pooling steps the transform converges pointwise to the
Poisson transform. A right limit suffices. Positivity at 1 is unnecessary. -/
theorem attract {b : ℕ} (hb : 1 < b) {G : ℝ → ℝ} {θ : ℝ}
    (zero : G 0 = 1) (pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < G t)
    (slope : ContinuousWithinAt (rate G θ) (Set.Ici 0) 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => thin (b^(n+1)) G t) atTop (𝓝 (poisson θ t)) := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, thin, zero, poisson]
  have big : 1 < (b : ℝ) := by exact_mod_cast hb
  have bp : 0 < (b : ℝ) := by linarith
  have lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ big
  let x := fun n : ℕ => t / (b : ℝ)^(n+1)
  have mem (n : ℕ) : x n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos h (by positivity), (div_lt_one (by positivity)).mpr
      (ht.2.trans_lt (one_lt_pow₀ big (Nat.succ_ne_zero n)))⟩
  have lim : Tendsto x atTop (𝓝 0) := by
    simpa [x, div_eq_mul_inv] using (tendsto_const_nhds (x := t)).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr bp).le lt).comp
        (tendsto_add_atTop_nat 1))
  have within : Tendsto x atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall fun n => (mem n).1.le⟩
  have a : Tendsto (fun n => rate G θ (x n)) atTop (𝓝 θ) := by
    simpa [Function.comp_def, show rate G θ 0 = θ by simp [rate]] using slope.tendsto.comp within
  have conv := Real.continuous_exp.continuousAt.tendsto.comp
    (a.neg.mul (tendsto_const_nhds (x := t)))
  refine conv.congr (fun n => ?_)
  change exp (-rate G θ (x n) * t) = G (t / ↑(b^(n+1))) ^ (b^(n+1))
  rw [rate, ite_eq_right (mem n).1.ne', neg_div, neg_neg, Nat.cast_pow]
  change exp (log (G (x n)) / x n * t) = G (x n) ^ (b^(n+1))
  conv_rhs => rw [← exp_log (pos _ (mem n)), ← exp_nat_mul, Nat.cast_pow]
  congr 1
  dsimp [x]
  field_simp

/-- The fixed-point equation and the slope at the origin determine the
entire transform on [0,1]. The continuity hypothesis expresses finite mean. -/
theorem fixed_unique {b : ℕ} (hb : 1 < b) {G : ℝ → ℝ} {θ : ℝ}
    (zero : G 0 = 1) (pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < G t)
    (slope : ContinuousWithinAt (rate G θ) (Set.Ici 0) 0)
    (fixed : ∀ t ∈ Set.Ioc (0 : ℝ) 1, thin b G t = G t)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : G t = poisson θ t := by
  have same (n : ℕ) : thin (b^(n+1)) G t = G t := by
    induction n generalizing t with
    | zero =>
      rcases ht.1.eq_or_lt with h | h
      · simp [← h, thin, zero]
      simpa using fixed t ⟨h, ht.2⟩
    | succ n ih =>
      have big : 1 < (b : ℝ) := by exact_mod_cast hb
      have bp : 0 < (b : ℝ) := by linarith
      rw [pow_succ, thin_mul, thin, ih _ ⟨div_nonneg ht.1 bp.le,
        (div_le_one bp).mpr (ht.2.trans big.le)⟩]
      rcases ht.1.eq_or_lt with h | h
      · simp [← h, zero]
      exact fixed t ⟨h, ht.2⟩
  have conv := attract hb zero pos slope t ht
  simp only [same] at conv
  exact tendsto_nhds_unique tendsto_const_nhds conv

/-- The unthinned zero/one/tail state has no interior fixed point. -/
theorem raw_fixed (x : Scale.Counts) (h : x.merge x = x) :
    (x.zero = 0 ∨ x.zero = 1) ∧ x.one = 0 := by
  have a : x.zero * x.zero = x.zero := congrArg Scale.Counts.zero h
  have b : x.one * x.zero + x.zero * x.one = x.one := congrArg Scale.Counts.one h
  have d := mul_eq_zero.mp (show x.zero * (x.zero - 1) = 0 by linarith only [a])
  rcases d with l | r
  · exact ⟨Or.inl l, by simpa [l] using b.symm⟩
  · have e := sub_eq_zero.mp r
    rw [e, mul_one, one_mul] at b
    exact ⟨Or.inr e, by linarith only [b]⟩

/-- The chord of x log x above one bounds the entropy gain of increasing
a nonzero atom. A depleted atom is allowed to disappear altogether. -/
theorem chord {x M : ℝ} (hx : 0 ≤ x) (hm : 1 < M) (le : x ≤ M) :
    x * log x ≤ M * log M / (M-1) * max (x-1) 0 := by
  rcases le_total x 1 with a | a
  · rw [max_eq_right (sub_nonpos.mpr a), mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx a)
  have h := convexOn_mul_log.2 (show (1:ℝ) ∈ Set.Ici (0:ℝ) by simp)
    (show M ∈ Set.Ici (0:ℝ) from hx.trans le)
    (div_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hm.le))
    (div_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hm.le))
    (by field_simp; ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add] at h
  rw [show (M-x)/(M-1)*1 + (x-1)/(M-1)*M = x by field_simp; ring] at h
  rw [max_eq_left (sub_nonneg.mpr a)]
  exact h.trans_eq (by ring)


/-- The empty endpoint loses s units of mass to nontrivial splits. -/
theorem empty_loss {a z s : ℝ} (ha : 0 < a) (hz : 0 < z) (hs : 0 ≤ s) :
    z * log (z/a) - (z+s) * log ((z+s)/a) ≤ -s * (1 + log (z/a)) := by
  have h := log_le_sub_one_of_pos (div_pos hz (add_pos_of_pos_of_nonneg hz hs))
  have h' := mul_le_mul_of_nonneg_left h (add_pos_of_pos_of_nonneg hz hs).le
  rw [log_div hz.ne' (by positivity), mul_sub (z+s) (_ / _) _,
    mul_div_cancel₀ _ (by positivity)] at h'
  rw [log_div hz.ne' ha.ne', log_div (by positivity) ha.ne']
  linarith only [h']

/-- A sparse critical-price bound, expressed in units of twice the entropy
gain. The inputs are the unsplit reference masses, the observed ratios
for nonempty words and the total mass s of split disagreements. -/
theorem price_cap {I : Type} [Fintype I] (w x : I → ℝ)
    {M a z s : ℝ} (hm : 1 < M) (ha : 0 < a) (hz : 0 < z) (hs : 0 ≤ s)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) M)
    (budget : ∑ i, w i * max (x i - 1) 0 ≤ 2 * s) :
    z * log (z/a) - (z+s) * log ((z+s)/a) + ∑ i, w i * (x i * log (x i)) ≤
      s * (2 * (M * log M / (M-1)) - 1 - log (z/a)) := by
  let c := M * log M / (M-1)
  have hc : 0 ≤ c := div_nonneg
    (mul_nonneg (by linarith) (log_nonneg hm.le)) (by linarith)
  have le : ∑ i, w i * (x i * log (x i)) ≤ c * (2 * s) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left budget hc)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (chord (hx i).1 hm (hx i).2) (hw i)
  unfold c at le
  linarith only [empty_loss ha hz hs, le]

/-- A first available nonempty j-set has conditional chance at most p^j.
Its entropy pays for the log odds and one further nat per success. -/
theorem first_hit {p z : ℝ} {j : ℕ} (hp : 0 < p) (hu : p < 1) (hj : 0 < j)
    (hz : 0 ≤ z) (le : z ≤ p ^ j) :
    z * (1 - (j : ℝ) * log (p/(1-p))) ≤ binEntropy z := by
  rcases hz.eq_or_lt with h | h
  · simp [← h]
  have jp : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have zp : z ≤ p := le.trans (pow_le_of_le_one hp.le hu.le hj.ne')
  have lx := log_le_log h le
  rw [log_pow] at lx
  have py := sub_pos.mpr hu
  have zy := sub_pos.mpr (zp.trans_lt hu)
  have ly := log_le_sub_one_of_pos py
  have lz := log_le_sub_one_of_pos zy
  have jbound : z ≤ -(j : ℝ) * log (1-p) := by
    linarith only [zp, mul_le_mul_of_nonneg_right jp hp.le,
      mul_le_mul_of_nonneg_left ly (show 0 ≤ (j : ℝ) by positivity)]
  rw [binEntropy, log_inv, log_inv, log_div hp.ne' py.ne']
  linarith only [mul_le_mul_of_nonneg_left lx h.le,
    mul_le_mul_of_nonneg_left lz zy.le, mul_le_mul_of_nonneg_left jbound h.le]

end Rati.Condensation.Critical
