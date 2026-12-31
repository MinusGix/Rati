/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.GaussianComparison

/-!
# Infinitely many strict overshoots of the iterated-logarithm radius

At equality of a singular penalty and the LIL radius the compact
cluster law alone is silent. With a third absolute moment the walk
overshoots in either direction by an unbounded multiple of
√(n / log log n). This is enough to absorb fixed prior and amplitude
differences even at a multiplicity threshold.

The proof uses disjoint blocks of length (2 + ⌈log j⌉)^(6j). The old
prefix costs little on this grid and a short Gaussian interval still
gives divergent probabilities by comparison with 1/(j log j).
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {f h : X → ℝ} {n : ℕ} {a b c ε : ℝ}


def height (n : ℕ) := √(2 * time n)

theorem height_top : Tendsto height atTop atTop :=
  tendsto_sqrt_atTop.comp (time_top.const_mul_atTop two_pos)

theorem radius_eq (ht : 0 ≤ time n) : radius n = height n * √n :=
  sqrt_mul (by positivity : 0 ≤ 2 * time n) _

theorem height_sq (ht : 0 ≤ time n) : height n ^ 2 = 2 * time n :=
  sq_sqrt (by positivity)

theorem logpow_div_sqrt (k : ℕ) :
    Tendsto (fun n : ℕ => log n ^ k / √n) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x ^ (k*2) / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 (k*2) one_ne_zero
  have he := (h.comp tendsto_natCast_atTop_atTop).sqrt
  rw [sqrt_zero] at he
  refine he.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  simp only [comp_apply, pow_mul, sqrt_div (sq_nonneg _), sqrt_sq (pow_nonneg hn.le _)]

namespace Overshoot

private theorem error_limit :
    Tendsto (fun n : ℕ => log n * height n ^ 4 / √n) atTop (𝓝 0) := by
  have hh := (logpow_div_sqrt 3).const_mul 4
  rw [mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [Profile.log_top.eventually_gt_atTop 0,
    time_top.eventually_gt_atTop 0] with n hn ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show height n ^ 4 = (height n ^ 2)^2 by ring, height_sq ht.le, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : time n ≤ log n := (log_le_sub_one_of_pos hn).trans (by linarith)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le he 2) hn.le]

def high (f : X → ℝ) (K : ℝ) (n : ℕ) :=
  {z | height n ^ 2 + K < height n / √n * total f n z}

theorem prob_high (hf : Score q f) (hf₃ : MemLp f 3 q) (hv : cross q f f = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, Spline.mass K / 16 / (log n * height n) ≤
      (law q).real (high f K n) := by
  let C := 16 * (Spline.third q f + Spline.third (gaussianReal 0 1) id)
  have he := error_limit.const_mul C
  rw [mul_zero] at he
  have hp := Spline.mass_pos K
  filter_upwards [he.eventually_le_const (show 0 < Spline.mass K/2 by positivity),
    height_top.eventually_ge_atTop 1, Profile.log_top.eventually_gt_atTop 0,
    time_top.eventually_ge_atTop 0, eventually_gt_atTop 0] with n hn hh hl ht hn'
  have hm := Spline.excursion hf hf₃ hv hn' hh hK
  have hx : exp (-(height n ^ 2 / 2)) = (log n)⁻¹ := by
    rw [height_sq ht, mul_div_cancel_left₀ _ two_ne_zero, exp_neg, time, exp_log hl]
  rw [hx] at hm
  have hu := one_pos.trans_le hh
  have ha : C * height n^3 / √n ≤ Spline.mass K / 2 / (log n * height n) := by
    rw [le_div_iff₀ (by positivity)]
    convert hn using 1
    ring
  change _ - C * height n^3 / √n ≤ (law q).real (high f K n) * 8 at hm
  rw [← div_eq_mul_inv, div_div] at hm
  rw [div_right_comm] at ha ⊢
  linarith only [ha, hm]

theorem divergent : ¬ Summable (fun j : ℕ => 1 / (j * log j)) := by
  let r (j : ℕ) := 1 / (j * log j)
  have hr : 0 ≤ᶠ[atTop] r :=
    (Profile.log_top.eventually_gt_atTop 0).mono fun j hj => by
      change 0 ≤ 1 / (j * log j)
      positivity
  have hm : ∀ᶠ j in atTop, r (j+1) ≤ r j := by
    filter_upwards [Profile.log_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with j hj hj'
    unfold r
    apply one_div_le_one_div_of_le (by positivity)
    gcongr <;> omega
  intro hs
  have hd := (summable_condensed_iff_of_eventually_nonneg hr hm).mpr hs
  apply Real.not_summable_one_div_natCast
  refine (hd.mul_left (log 2)).congr fun j => ?_
  unfold r
  push_cast
  rw [log_pow]
  have ht : 0 < log 2 := log_pos (by norm_num)
  by_cases hj : j = 0
  · simp [hj]
  field_simp

def base (j : ℕ) := 2 + ⌈log j⌉₊

def size (j : ℕ) := base j ^ (6*j)

def start (j : ℕ) := ∑ i ∈ Finset.range j, size i

theorem base_mono : Monotone base := by
  intro i j hij
  unfold base
  apply Nat.add_le_add_left
  by_cases h : i = 0
  · simp [h]
  exact Nat.ceil_mono (log_le_log (by positivity) (Nat.cast_le.mpr hij))

theorem base_ge (j : ℕ) : 2 ≤ base j := by unfold base; omega

theorem size_pos (j : ℕ) : 0 < size j :=
  pow_pos (zero_lt_two.trans_le (base_ge j)) _

theorem size_jump (j : ℕ) : base (j+1)^6 * size j ≤ size (j+1) := by
  unfold size
  rw [Nat.mul_succ, pow_add, mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (base_mono (Nat.le_succ j)) _)

theorem size_double (j : ℕ) : 2 * size j ≤ size (j+1) := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (size_jump j)
  exact le_trans (by decide : 2 ≤ (2:ℕ)^6) (Nat.pow_le_pow_left (base_ge _) _)

theorem size_top : Tendsto size atTop atTop :=
  StrictMono.tendsto_atTop (strictMono_nat_of_lt_succ fun j => by
    have := size_double j
    have := size_pos j
    omega)

theorem start_succ (j : ℕ) : start (j+1) = start j + size j :=
  Finset.sum_range_succ _ _

theorem start_strict : StrictMono start :=
  strictMono_nat_of_lt_succ fun j => by rw [start_succ]; exact Nat.lt_add_of_pos_right (size_pos _)

theorem start_le (j : ℕ) : start j ≤ size j := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    rw [start_succ]
    have := size_double j
    omega

theorem past_le (j : ℕ) : base j ^ 6 * start j ≤ 2 * size j := by
  cases j with
  | zero => simp [start]
  | succ j =>
    rw [start_succ]
    calc
      _ ≤ base (j+1)^6 * (2 * size j) :=
        Nat.mul_le_mul_left _ (by have := start_le j; omega)
      _ = 2 * (base (j+1)^6 * size j) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (size_jump _)

private theorem size_bound :
    ∀ᶠ j : ℕ in atTop, log (size j) ≤ 12 * j * √(log j) := by
  have hu : Tendsto (fun j : ℕ => log (log j) / √(log j)) atTop (𝓝 0) := by
    simp_rw [sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      Profile.log_top
  filter_upwards [hu.eventually_le_const zero_lt_one, Profile.log_top.eventually_ge_atTop 3,
    (tendsto_sqrt_atTop.comp Profile.log_top).eventually_ge_atTop (log 2)] with j hj hl hs
  have hp : 0 < log j := by linarith
  have he : (base j:ℝ) ≤ 2 * log j := by
    unfold base
    push_cast
    linarith only [hl, Nat.ceil_lt_add_one hp.le]
  have hb := log_le_log (by have := base_ge j; positivity) he
  rw [log_mul two_ne_zero hp.ne'] at hb
  have h : log (base j) ≤ 2 * √(log j) := by
    change log 2 ≤ √(log j) at hs
    linarith only [hs, hb, (div_le_iff₀ (sqrt_pos.mpr hp)).mp hj]
  unfold size
  push_cast
  rw [log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j)]

theorem time_bound :
    ∀ᶠ j : ℕ in atTop, time (size j) ≤ 2 * log j := by
  have hh := (Profile.log_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 144
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const zero_lt_one, size_bound,
    (Profile.log_top.comp size_top).eventually_gt_atTop 0, eventually_gt_atTop 0,
    Profile.log_top.eventually_gt_atTop 0] with j hj he hl hp ht
  have hb : 12 * √(log j) ≤ j := by
    have hu : 144 * log j ≤ (j:ℝ) := by
      change 144 * (log j / j) ≤ 1 at hj
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hj
      linarith
    nlinarith [sq_sqrt ht.le, show (1:ℝ) ≤ j by exact_mod_cast hp]
  have hs : log (size j) ≤ (j:ℝ)^2 := he.trans (by
    linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg j)])
  simpa only [time, comp_apply, log_pow, Nat.cast_ofNat] using log_le_log hl hs

theorem thin_past :
    ∀ᶠ j in atTop, time (size j) ^ 2 * start j ≤ (size j : ℝ) := by
  filter_upwards [Profile.log_top.eventually_ge_atTop 3, time_bound,
    (time_top.comp size_top).eventually_ge_atTop 0] with j hj ht hp
  have hx : 3 ≤ (base j : ℝ) := by
    unfold base
    push_cast
    linarith only [hj, Nat.le_ceil (log j)]
  have hy : time (size j) ≤ 2 * base j := ht.trans (by
    unfold base
    push_cast
    linarith only [Nat.le_ceil (log j)])
  have hu : 2 * time (size j) ^ 2 ≤ (base j:ℝ)^6 := by
    change 0 ≤ time (size j) at hp
    have h₁ := pow_le_pow_left₀ hp hy 2
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hx 4
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg (base j:ℝ)),
      sq_nonneg (base j:ℝ)]
  have hh : (base j:ℝ)^6 * start j ≤ 2 * (size j:ℝ) := by exact_mod_cast past_le j
  linarith only [hh, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (start j))]

private theorem denominator :
    ∀ᶠ j : ℕ in atTop, log (size j) * height (size j) ≤ 24 * (j * log j) := by
  filter_upwards [time_bound, size_bound, Profile.log_top.eventually_gt_atTop 0]
    with j ht hj hp
  have hb : height (size j) ≤ 2 * √(log j) := by
    rw [height, sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [sq_sqrt hp.le, ht]⟩
  have hu : 0 ≤ height (size j) := sqrt_nonneg _
  refine (mul_le_mul hj hb hu (by positivity)).trans_eq ?_
  linarith only [congrArg (fun x : ℝ => x * j) (sq_sqrt hp.le)]

/-- Independent large deviations at the critical exponent. -/
theorem blocks (hf : Score q f) (hf₃ : MemLp f 3 q) (hv : cross q f f = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ᵐ z ∂law q, ∃ᶠ j in atTop, Blocks.data obs (start j) z ∈ high f K (size j) := by
  refine fresh (K := size) start_strict.monotone (fun j => (start_succ j).ge)
    (fun j => measurableSet_lt measurable_const
      (measurable_const.mul (measurable_total hf.measurable _))) ?_ ?_
  · intro j x y h
    simp only [high, mem_ofPred_eq, total_past f h]
  intro hs
  apply divergent
  have hp := Spline.mass_pos K
  apply (summable_mul_left_iff (show Spline.mass K/16/24 ≠ 0 by positivity)).mp
  refine hs.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [denominator, size_top.eventually (prob_high hf hf₃ hv hK),
    Profile.log_top.eventually_gt_atTop 0, (Profile.log_top.comp size_top).eventually_gt_atTop 0,
    (height_top.comp size_top).eventually_gt_atTop 0, eventually_gt_atTop 0]
    with j hj he ht hl hh hm
  change 0 < height (size j) at hh
  change 0 < log (size j) at hl
  rw [norm_of_nonneg (by positivity), ← div_eq_mul_one_div, div_div]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hj).trans he

theorem time_shift {p m : ℕ} (hm : 1 < m) (hp : p ≤ m) :
    time (p+m) ≤ time m + 1 := by
  have he : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp' : (p:ℝ) ≤ m := by exact_mod_cast hp
  have hl : 0 < log m := log_pos (by linarith)
  have hu : (p+m:ℕ) ≤ (m : ℝ)^2 := by push_cast; nlinarith
  have hb := log_le_log (by positivity) hu
  rw [log_pow, Nat.cast_ofNat] at hb
  have ht : 0 < log (p+m:ℕ) := log_pos (by exact_mod_cast (by omega : 1 < p+m))
  have h := log_le_log ht hb
  rw [log_mul two_ne_zero hl.ne'] at h
  unfold time
  linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem radius_shift {p m : ℕ} (hm : 1 < m) (ht : 1 ≤ time m)
    (hp : p ≤ m) (hs : time m ^ 2 * p ≤ (m : ℝ)) :
    time m * radius (p+m) ≤ (time m + 1) * radius m := by
  have h : 0 < time m := one_pos.trans_le ht
  have hn := h.trans_le (time_mono hm (Nat.le_add_left m p))
  have hh : time m ^ 2 * (p+m:ℕ) ≤ ((time m + 1) * time m) * m := by
    push_cast
    linarith only [hs, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)]
  have he := mul_le_mul (time_shift hm hp) hh
    (by positivity) (by positivity)
  have hu : 0 ≤ radius m := sqrt_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, radius, radius, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  linarith only [he]

theorem past_radius {p m : ℕ} (hp : 1 < p) (ht : 0 < time p) (hm : p ≤ m)
    (hs : time m ^ 2 * p ≤ (m : ℝ)) :
    time m * radius p ≤ radius m := by
  have he := time_mono hp hm
  have hu := ht.trans_le he
  refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
  rw [mul_pow, radius, radius, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  linarith only [mul_le_mul he hs (by positivity) hu.le]

omit [MeasurableSpace X] in
private theorem block_total (f : X → ℝ) {z : ℕ → X} {K : ℝ}
    (hn : 0 < n) (ht : 0 < time n) (hz : z ∈ high f K n) :
    (2 * time n + K) * radius n < 2 * time n * total f n z := by
  have hu : 0 < height n := by unfold height; positivity
  have hv : 0 < (n:ℝ) := by positivity
  change height n ^ 2 + K < height n / √n * total f n z at hz
  have hh := mul_lt_mul_of_pos_right hz (radius_pos hn ht)
  rw [radius_eq ht.le, height_sq ht.le] at hh
  rw [radius_eq ht.le]
  refine hh.trans_eq ?_
  rw [← height_sq ht.le]
  field_simp

omit [MeasurableSpace X] in
private theorem attach (f : X → ℝ) {z : ℕ → X} {p m : ℕ} {K : ℝ}
    (hK : 0 ≤ K) (hp : 1 < p) (ht : 0 < time p) (hm : p ≤ m)
    (hl : 1 ≤ time m) (hs : time m ^ 2 * p ≤ (m : ℝ))
    (h₀ : |reading f p z| < 2) (hh : Blocks.data obs p z ∈ high f (4 * K + 8) m) :
    K < time (p+m) * (reading f (p+m) z - 1) := by
  have hm' := hp.trans_le hm
  have ht' := one_pos.trans_le hl
  have hu := time_mono hm' (Nat.le_add_left m p)
  have hv := ht'.trans_le hu
  have hr := radius_pos (by omega : 0 < p+m) hv
  have ha := block_total f (by omega : 0 < m) ht' hh
  have hb := past_radius hp ht hm hs
  have hc := radius_shift hm' hl hm hs
  have hd := (lt_div_iff₀ (radius_pos (by omega : 0 < p) ht)).mp (abs_lt.mp h₀).1
  have h₁ : (time m + 2*K + 2) * radius m < time m * total f (p+m) z := by
    rw [total_add]
    linarith only [ha, hb, mul_lt_mul_of_pos_left hd ht']
  have h₂ : K * radius (p+m) < time m * (total f (p+m) z - radius (p+m)) := by
    have hw : radius (p+m) ≤ 2 * radius m := by
      have hrm := (radius_pos (by omega : 0 < m) ht').le
      apply le_of_mul_le_mul_left _ ht'
      linarith only [hc, mul_le_mul_of_nonneg_right hl hrm]
    linarith only [hc, h₁, mul_le_mul_of_nonneg_left hw hK,
      radius_pos (by omega : 0 < m) ht']
  have h₃ : 0 < total f (p+m) z - radius (p+m) :=
    pos_of_mul_pos_right ((mul_nonneg hK hr.le).trans_lt h₂) ht'.le
  rw [reading, div_sub_one hr.ne', ← mul_div_assoc, lt_div_iff₀ hr]
  exact h₂.trans_le (mul_le_mul_of_nonneg_right hu h₃.le)

theorem frequent (hf : Score q f) (hf₃ : MemLp f 3 q) (hv : cross q f f = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ᵐ z ∂law q, ∃ᶠ n in atTop, K < time n * (reading f n z - 1) := by
  have h := blocks hf hf₃ hv (show 0 ≤ 4 * K + 8 by positivity)
  have ht := start_strict.tendsto_atTop
  filter_upwards [h, hf.upper (a := 2) (by rw [hv, sqrt_one]; norm_num)] with z hz hu
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨j,hj,hm,hp,hh,hl,he,hs⟩ := (hz.and_eventually <|
    (ht.eventually_ge_atTop N).and <| (ht.eventually_gt_atTop 1).and <|
      ((time_top.comp ht).eventually_gt_atTop 0).and <|
        ((time_top.comp size_top).eventually_ge_atTop 1).and <|
          (ht.eventually hu).and thin_past).exists
  exact ⟨start j + size j, hm.trans (Nat.le_add_right _ _),
    attach f hK hp hh (start_le j) hl hs he hj⟩

end Overshoot

/-- At the positive LIL endpoint, the excess in units of radius over
log log n is unbounded above. Variance need not be normalized. -/
theorem Score.overshoot (hf : Score q f) (hf₃ : MemLp f 3 q) (hv : 0 < cross q f f) :
    ∀ᵐ z ∂law q, ∀ K : ℝ, ∃ᶠ n in atTop,
      K < time n * (reading f n z - √(cross q f f)) := by
  let σ := √(cross q f f)
  have hσ : 0 < σ := sqrt_pos.mpr hv
  have hs : σ ^ 2 = cross q f f := sq_sqrt hv.le
  have he : cross q (fun x => σ⁻¹ * f x) (fun x => σ⁻¹ * f x) = 1 := by
    rw [cross_scale, ← hs, ← mul_pow, inv_mul_cancel₀ hσ.ne', one_pow]
  filter_upwards [ae_all_iff.mpr fun k : ℕ =>
    Overshoot.frequent (hf.scale _) (hf₃.const_mul _) he (Nat.cast_nonneg (α := ℝ) k)]
    with z hz K
  obtain ⟨k,hk⟩ := exists_nat_gt (K / σ)
  refine (hz k).mono fun n hn => ?_
  rw [reading_scale] at hn
  apply (div_lt_iff₀ hσ).mp hk |>.trans
  refine (mul_lt_mul_of_pos_right hn hσ).trans_eq ?_
  change _ = time n * (reading f n z - σ)
  field_simp

/-- Both signs on any iid realization. -/
theorem iid_overshoot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xs : ℕ → Ω → X}
    (hiid : IsIIDSample q Xs P) (hf : Score q f) (hf₃ : MemLp f 3 q)
    (hv : 0 < cross q f f) :
    ∀ᵐ ω ∂P, ∀ K : ℝ,
      (∃ᶠ n in atTop, K < time n * (reading f n (fun i => Xs i ω) - √(cross q f f))) ∧
      (∃ᶠ n in atTop, K < time n * (-reading f n (fun i => Xs i ω) - √(cross q f f))) := by
  have hh := (hf.scale (-1)).overshoot (hf₃.const_mul _) (by
    rw [cross_scale, neg_sq, one_pow, one_mul]; exact hv)
  have he := (hf.overshoot hf₃ hv).and hh
  filter_upwards [(preserving hiid).quasiMeasurePreserving.ae he] with ω h K
  refine ⟨h.1 K, ?_⟩
  have hg := h.2 K
  simp only [cross_scale, reading_scale, neg_sq, one_pow, one_mul] at hg
  simpa only [neg_one_mul] using hg

end Rati.SLT.Phase.Stream.LIL
