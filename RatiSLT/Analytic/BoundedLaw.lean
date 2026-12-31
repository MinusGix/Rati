/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LogDeviation

/-!
# Sharp iterated-logarithm law for bounded reference contrasts

A tilt at the left endpoint n pays for a crossing anywhere up to
a fixed multiple of n. On a sufficiently fine geometric grid the
probabilities are summable whenever the limiting exponent is strictly
greater than one. Using finitely many multiples of the dyadic grid
avoids any loss from rounding the dates.

For the converse, disjoint blocks of sufficient relative length
realize all simultaneous displacements from a common tilt whose
second moment is below one.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {f h : X → ℝ} {n : ℕ} {a b c ε : ℝ}

theorem time_mono {k : ℕ} (hn : 1 < n) (hk : n ≤ k) : time n ≤ time k :=
  log_le_log (log_pos (by exact_mod_cast hn : (1:ℝ) < n))
    (log_le_log (by positivity) (Nat.cast_le.mpr hk))

theorem radius_mono {k : ℕ} (hn : 1 < n) (ht : 0 < time n) (hk : n ≤ k) :
    radius n ≤ radius k := by
  unfold radius
  have := time_mono hn hk
  gcongr
  exact mul_nonneg zero_le_two (ht.le.trans this)

omit [IsProbabilityMeasure q] in
private theorem crossing {k : ℕ} (hn : 1 < n) (ht : 0 < time n) (hk : n ≤ k)
    (hk' : (k : ℝ) ≤ a * n) (hb : 0 < b) (hx : normalized q f n ≤ b)
    (z : ℕ → X) (hz : 1 ≤ reading f k z) :
    exp ((2 - a*b) * time n) ≤ density q f (rate n) k z := by
  have hn' : (0:ℝ) < n := by positivity
  have hk'' : 0 < time k := ht.trans_le (time_mono hn hk)
  have hr := radius_pos (lt_trans one_pos hn) ht
  have hR := radius_pos (lt_of_lt_of_le (lt_trans one_pos hn) hk) hk''
  have hy : radius n ≤ total f k z := (radius_mono hn ht hk).trans (by
    simpa only [one_mul] using (le_div_iff₀ hR).mp hz)
  have ht' : 2 * time n ≤ rate n * total f k z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (div_nonneg hr.le hn'.le))
    rw [rate, div_mul_eq_mul_div, ← sq, radius, sq_sqrt (by positivity),
      mul_div_cancel_right₀ _ hn'.ne']
  have hu : k * cgf f q (rate n) ≤ a*b * time n := by
    have hc := (div_le_iff₀ ht).mp hx
    apply le_of_mul_le_mul_left _ hn'
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hk' (mul_pos hb ht).le]
  rw [density, exp_le_exp]
  linarith

/-- Exponential decay for the entire block, with arbitrary stretch a.
To gain summability take b above the second moment and a*b below one. -/
theorem Bounded.block (hf : Bounded q f) (a : ℝ) (hb : cross q f f < b) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (N : ℝ) ≤ a * n →
      (law q).real {z | ∃ k ∈ Icc n N, 1 ≤ reading f k z} ≤
        exp (-((2 - a*b) * time n)) := by
  have hp := lt_of_le_of_lt (cross_nonneg q f) hb
  filter_upwards [hf.normalized_limit.eventually_le_const hb, eventually_gt_atTop 1,
    time_top.eventually_gt_atTop 0] with n hn hn' ht N hN
  rw [exp_neg, ← one_div]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hf.maximal (rate n) N (exp_pos _))
  rintro z ⟨k, hk, hz⟩
  exact ⟨k, hk.2, crossing hn' ht hk.1 ((Nat.cast_le.mpr hk.2).trans hN) hp hn z hz⟩

/-- Exponential probabilities in iterated time become powers of the
block number on any geometric grid. -/
theorem prob_time (hn : 1 < n) (c : ℝ) :
    exp (-(c * time n)) = log n ^ (-c) := by
  rw [rpow_def_of_pos (log_pos (by exact_mod_cast hn : (1:ℝ) < n))]
  rw [mul_neg, mul_comm _ c]
  rfl

theorem dyadic_top {d : ℕ} (hd : 0 < d) :
    Tendsto (fun j : ℕ => d * 2^j) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hd)
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))


theorem time_summable {d : ℕ} (hd : 0 < d) (hc : 1 < c) :
    Summable (fun j : ℕ => exp (-(c * time (d * 2^j)))) := by
  have hs := (Real.summable_nat_rpow.mpr (neg_lt_neg hc)).mul_left (log 2 ^ (-c))
  refine hs.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0, (dyadic_top hd).eventually_gt_atTop 1] with j hj hn
  rw [norm_of_nonneg (exp_pos _).le, prob_time hn]
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [← Real.mul_rpow hl.le (Nat.cast_nonneg _)]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  have h : (2:ℝ) ^ j ≤ (d * 2^j : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left (2^j) hd
  simpa only [log_pow, mul_comm] using log_le_log (by positivity) h

private theorem strip (hf : Bounded q f) (hb : cross q f f < b)
    (hab : a * b < 1) {d : ℕ} (hd : 0 < d) (hx : 1 ≤ (d : ℝ) * (a - 1)) :
    ∀ᵐ z ∂law q, ∀ᶠ j : ℕ in atTop,
      ∀ k ∈ Icc (d * 2^j) ((d+1) * 2^j), reading f k z < 1 := by
  let S (j : ℕ) := {z | ∃ k ∈ Icc (d * 2^j) ((d+1) * 2^j), 1 ≤ reading f k z}
  have hs : Summable (fun j => (law q).real (S j)) := by
    refine (time_summable hd (show 1 < 2 - a*b by linarith)).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(dyadic_top hd).eventually (hf.block a hb)] with j hj
    rw [norm_of_nonneg measureReal_nonneg]
    apply hj
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hx
      (show (0:ℝ) ≤ 2 ^ j by positivity)]
  have h : (∑' j, law q (S j)) ≠ ⊤ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem h] with z hz
  filter_upwards [hz] with j hj k hk
  exact lt_of_not_ge fun h' => hj ⟨k,hk,h'⟩

private theorem grid {D : ℕ} (hd : 0 < D) {n : ℕ} (hn : D ≤ n) :
    let j := Nat.log 2 (n / D)
    ∃ d ∈ Finset.Ico D (2*D), n ∈ Icc (d * 2^j) ((d+1) * 2^j) := by
  let j := Nat.log 2 (n / D)
  have hp : 0 < 2^j := by positivity
  have hl : 2^j ≤ n / D := Nat.pow_log_le_self 2 (Nat.div_pos hn hd).ne'
  have hu : n / D < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n / D)
  refine ⟨n / 2^j, Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr ?_,
    (Nat.div_lt_iff_lt_mul hp).mpr ?_⟩, Nat.div_mul_le_self _ _, ?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp hl
  · rw [show 2*D*2^j = 2^(j+1)*D by ring]
    exact (Nat.div_lt_iff_lt_mul hd).mp hu
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ _ hp).le

/-- The normalized reference walk stays below one eventually when its
variance is strictly below one. -/
theorem Bounded.upper (hf : Bounded q f) (hv : cross q f f < 1) :
    ∀ᵐ z ∂law q, ∀ᶠ k in atTop, reading f k z < 1 := by
  obtain ⟨b, hb, hb'⟩ := exists_between hv
  have hp := lt_of_le_of_lt (cross_nonneg _ _) hb
  obtain ⟨a, ha, hab⟩ := exists_between (show 1 < 1/b from (lt_div_iff₀ hp).mpr (by linarith))
  have h : 0 < a-1 := by linarith
  obtain ⟨D, hD⟩ := exists_nat_gt (1/(a-1))
  have hd : 0 < D := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hD)
  have hh : ∀ᵐ z ∂law q, ∀ d ∈ Finset.Ico D (2*D), ∀ᶠ j : ℕ in atTop,
      ∀ k ∈ Icc (d * 2^j) ((d+1) * 2^j), reading f k z < 1 := by
    refine ae_all_iff.mpr fun d => ae_all_iff.mpr fun he => ?_
    have h₁ := (Finset.mem_Ico.mp he).1
    exact strip hf hb ((lt_div_iff₀ hp).mp hab) (hd.trans_le h₁)
      ((div_le_iff₀ h).mp (hD.le.trans (Nat.cast_le.mpr h₁)))
  have ht : Tendsto (fun n => Nat.log 2 (n / D)) atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    exact ((Nat.tendsto_div_const_atTop hd.ne').eventually_ge_atTop (2^j)).mono
      fun _ h => Nat.le_log_of_pow_le (by decide) h
  filter_upwards [hh] with z hz
  filter_upwards [ht.eventually ((eventually_all_finset _).mpr hz),
    eventually_ge_atTop D] with n hn hd'
  obtain ⟨d, he, hw⟩ := grid hd hd'
  exact hn d he n hw


omit [IsProbabilityMeasure q] in
theorem Score.scale (hf : Score q f) (a : ℝ) : Score q (fun x => a * f x) := by
  refine ⟨measurable_const.mul hf.measurable, hf.second.const_mul _, ?_⟩
  rw [integral_const_mul, hf.zero, mul_zero]

omit [IsProbabilityMeasure q] in
theorem Bounded.scale (hf : Bounded q f) (a : ℝ) : Bounded q (fun x => a * f x) := by
  obtain ⟨M, hm⟩ := hf.bound
  exact ⟨hf.toScore.scale a, |a| * M, fun x => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hm _) (abs_nonneg _)⟩

omit [IsProbabilityMeasure q] in
theorem cross_scale (q : Measure X) (f : X → ℝ) (a : ℝ) :
    cross q (fun x => a * f x) (fun x => a * f x) = a^2 * cross q f f := by
  unfold cross
  rw [← integral_const_mul]
  exact integral_congr_ae <| ae_of_all _ fun x => by ring

omit [MeasurableSpace X] in
theorem reading_scale (f : X → ℝ) (n : ℕ) (z : ℕ → X) (a : ℝ) :
    reading (fun x => a * f x) n z = a * reading f n z := by
  simp only [reading, total, ← Finset.mul_sum, mul_div_assoc]

theorem Bounded.absolute (hf : Bounded q f) (ha : 0 < a) (hv : cross q f f < a ^ 2) :
    ∀ᵐ z ∂law q, ∀ᶠ n in atTop, |reading f n z| < a := by
  have h₁ : a⁻¹ ^ 2 * cross q f f < 1 := by
    rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact hv
  have h₂ := (hf.scale a⁻¹).upper (by rwa [cross_scale])
  have h₃ := (hf.neg.scale a⁻¹).upper (by
    rw [cross_scale]
    simpa only [cross_self, neg_sq] using h₁)
  filter_upwards [h₂, h₃] with z hz hw
  filter_upwards [hz, hw] with n hn hm
  rw [reading_scale, inv_mul_lt_iff₀ ha, mul_one] at hn
  rw [reading_scale, reading_neg, inv_mul_lt_iff₀ ha, mul_one] at hm
  exact abs_lt.mpr ⟨neg_lt.mp hm, hn⟩

open scoped ENNReal in
/-- Independent tests of disjoint successive pieces of the same stream.
No agreement of the block lengths or of the tests is needed. -/
theorem fresh {E : ℕ → Set (ℕ → X)} {N K : ℕ → ℕ} (hN : Monotone N)
    (hK : ∀ i, N i + K i ≤ N (i + 1)) (hm : ∀ i, MeasurableSet (E i))
    (he : ∀ i x y, (∀ j < K i, x j = y j) → (x ∈ E i ↔ y ∈ E i))
    (hs : ¬ Summable fun i => (law q).real (E i)) :
    ∀ᵐ z ∂law q, ∃ᶠ i in atTop, Blocks.data obs (N i) z ∈ E i := by
  let A := fun i => Blocks.data obs (N i) ⁻¹' E i
  have hm' i : MeasurableSet (A i) := (Blocks.preserves (iid q) (N i)).measurable (hm i)
  have hp i : (law q).real (A i) = (law q).real (E i) :=
    (Blocks.preserves (iid q) (N i)).measureReal_preimage (hm i).nullMeasurableSet
  have hi : iIndepSet A (law q) := by
    apply (iIndepSet_iff_meas_biInter hm').mpr
    intro s
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert j s hj ih =>
      have hne : j ∉ s := fun h => (hj _ h).false
      rw [Finset.set_biInter_insert, inter_comm, Finset.prod_insert hne, ← ih, mul_comm]
      let S := ⋂ i ∈ s, A i
      have hmS : MeasurableSet S := MeasurableSet.biInter s.countable_toSet fun i _ => hm' i
      have hu : ∀ z w, (∀ k < N j, z k = w k) → (z ∈ S ↔ w ∈ S) := by
        intro z w h
        simp only [S, A, mem_iInter, mem_preimage]
        refine forall_congr' fun i => forall_congr' fun hi => he i _ _ fun k hk => ?_
        exact h _ ((Nat.add_lt_add_left hk (N i)).trans_le
          ((hK i).trans (hN (hj i hi))))
      have h := Gauge.past_future (q := q) (n := N j) (k := K j) hmS (hm j) hu (he j)
      rw [← hp j] at h
      change (law q) (S ∩ A j) = (law q) S * (law q) (A j)
      simp only [measureReal_def, ← ENNReal.toReal_mul] at h
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp h
  have ht : ∑' j, law q (A j) = ∞ := by
    by_contra h
    exact hs ((ENNReal.summable_toReal h).congr hp)
  have hh : ∀ᵐ z ∂law q, z ∈ limsup A atTop := by
    rw [ae_iff]
    change law q (limsup A atTop)ᶜ = 0
    rw [prob_compl_eq_one_sub (MeasurableSet.measurableSet_limsup hm'),
      measure_limsup_eq_one hm' hi ht, tsub_self]
  exact hh.mono fun _ h => mem_limsup_iff_frequently_mem.mp h

variable {D : ℕ} {F : I → X → ℝ}

private theorem grows (hd : 0 < D) :
    Tendsto (fun j : ℕ => D * (D+1)^j) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hd)
    (tendsto_pow_atTop_atTop_of_one_lt (by omega))

private theorem harmonic (hd : 0 < D) :
    ¬ Summable (fun j : ℕ => 1 / 2 * exp (-(1 * time (D * (D+1)^j)))) := by
  intro hs
  have hl : 0 < log (D+1 : ℝ) := log_pos (by simp [hd])
  have hp : 0 < (1:ℝ)/2 * (log (D+1 : ℝ))⁻¹ := by positivity
  have hh : Summable (fun j : ℕ => 1 / ((↑(j+1 : ℕ) : ℝ)^1)) := by
    apply (summable_mul_left_iff hp.ne').mp
    refine hs.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(grows hd).eventually_gt_atTop 1] with j hj
    rw [norm_of_nonneg (by positivity), prob_time hj, Real.rpow_neg_one,
      pow_one, one_div (↑(j+1 : ℕ) : ℝ), mul_assoc, ← mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ ?_ ?_) (by norm_num)
    · exact log_pos (by exact_mod_cast hj)
    · have h : D * (D+1)^j ≤ (D+1)^(j+1) := by
        rw [pow_succ']
        gcongr
        omega
      have he := log_le_log (by positivity : (0:ℝ) < (D * (D+1)^j : ℕ)) (Nat.cast_le.mpr h)
      push_cast at he ⊢
      simpa only [log_pow, Nat.cast_add, Nat.cast_one, mul_comm] using he
  exact (lt_irrefl (1:ℕ)) (Real.summable_one_div_nat_pow.mp ((summable_nat_add_iff 1).mp hh))


private theorem radius_mul (hd : 0 < D) :
    Tendsto (fun n : ℕ => radius (D*n) / radius n) atTop (𝓝 (√D)) := by
  have hd' : (0:ℝ) < D := by positivity
  have h : Tendsto (fun n : ℕ => log ((D*n : ℕ) : ℝ) / log n) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := log D) |>.div_atTop Profile.log_top).add_const 1
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0, Profile.log_top.eventually_gt_atTop 0] with n hn hl
    simp only [Nat.cast_mul, log_mul hd'.ne' (by positivity : (n : ℝ) ≠ 0), add_div,
      div_self hl.ne']
  have ha : Tendsto (fun n : ℕ => time (D*n) - time n) atTop (𝓝 0) := by
    have hl := h.log one_ne_zero
    rw [log_one] at hl
    refine hl.congr' ?_
    filter_upwards [Profile.log_top.eventually_gt_atTop 0, eventually_gt_atTop 1] with n hn hu
    have hv := log_pos (show (1:ℝ) < (D*n : ℕ) by
      exact_mod_cast hu.trans_le (Nat.le_mul_of_pos_left _ hd))
    exact log_div hv.ne' hn.ne'
  have he := (((ha.div_atTop time_top).add_const 1).mul_const (D:ℝ)).sqrt
  rw [zero_add, one_mul] at he
  refine he.congr' ?_
  filter_upwards [time_top.eventually_gt_atTop 0, eventually_gt_atTop 1] with n hn hu
  have hy : 0 < time (D*n) := hn.trans_le (time_mono hu (Nat.le_mul_of_pos_left _ hd))
  rw [radius, radius, ← sqrt_div (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

private theorem portions (hd : 0 < D) :
    Tendsto (fun n : ℕ => radius n / radius (n + D*n))
      atTop (𝓝 ((√((D:ℝ)+1))⁻¹)) ∧
    Tendsto (fun n : ℕ => radius (D*n) / radius (n + D*n))
      atTop (𝓝 (√D / √((D:ℝ)+1))) := by
  have ht := radius_mul (Nat.succ_pos D)
  rw [Nat.cast_succ] at ht
  have hp : √((D:ℝ)+1) ≠ 0 := by positivity
  constructor
  · exact (ht.inv₀ hp).congr fun n => by simp [add_mul, add_comm]
  refine ((radius_mul hd).div ht hp).congr' ?_
  filter_upwards [eventually_gt_atTop 0, time_top.eventually_gt_atTop 0] with n hn ht
  rw [Pi.div_apply, div_div_div_cancel_right₀ (radius_pos hn ht).ne', Nat.succ_mul,
    add_comm (D*n)]

private theorem fractions (ha : 0 < a) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ n in atTop,
      |radius n / radius (n + D*n)| < a ∧
      |radius (D*n) / radius (n + D*n) - 1| < a ∧
      |radius (D*n) / radius (n + D*n)| < 2 := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) ht
  have hv := (tendsto_sqrt_atTop.comp hu).inv_tendsto_atTop
  have hw : Tendsto (fun D : ℕ => √D / √((D:ℝ)+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hu)
    rw [sub_zero] at h
    have h' := h.sqrt
    rw [sqrt_one] at h'
    refine h'.congr fun D => ?_
    rw [← sqrt_div (by positivity)]
    congr 1
    field_simp
    ring
  obtain ⟨D, hd, hi, hj, hk⟩ := ((eventually_gt_atTop 0).and
    ((hv.abs.eventually_lt_const (by simpa using ha)).and
      (((hw.sub_const 1).abs.eventually_lt_const (by simpa using ha)).and
      (hw.abs.eventually_lt_const (show |(1:ℝ)| < 2 by norm_num))))).exists
  have h := portions hd
  exact ⟨D, hd, (h.1.abs.eventually_lt_const hi).and
    (((h.2.sub_const _).abs.eventually_lt_const hj).and (h.2.abs.eventually_lt_const hk))⟩


private theorem long_blocks [Finite I] (hf : ∀ i, Bounded q (F i)) (hh : Bounded q h)
    (hv : cross q h h < 1) (he : 0 < ε) (hd : 0 < D) :
    ∀ᵐ z ∂law q, ∃ᶠ j : ℕ in atTop,
      Blocks.data obs ((D+1)^j) z ∈ box q F h ε (D * (D+1)^j) := by
  let N (j : ℕ) := (D+1)^j
  let K (j : ℕ) := D * N j
  have hn : Monotone N := pow_right_mono₀ (by omega)
  have hs (i) : N i + K i ≤ N (i+1) := by
    unfold N K N
    rw [pow_succ']
    exact le_of_eq (by ring)
  refine fresh (K := K) hn hs (fun _ => measurable_box _ (fun i => (hf i).measurable) ..)
    (fun i z w h => ?_) ?_
  · change ∀ j < D * (D+1)^i, z j = w j at h
    exact forall_congr' fun k => by simp only [reading, total_past (F k) h]
  intro h
  refine harmonic hd (h.of_norm_bounded_eventually ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(grows hd).eventually (deviation_lower hf hh he hv)] with j hj
  rw [norm_of_nonneg (by positivity)]
  exact hj

private theorem transfer {x y v u w M δ : ℝ}
    (hd : δ * M < ε / 4) (hx : |x| ≤ M) (hv : |v| ≤ M) (hy : |y - v| < ε / 4)
    (hu : |u| < δ) (hw : |w - 1| < δ) (hw' : |w| < 2) :
    |u*x + w*y - v| < ε := by
  have h₁ : |u*x| < ε / 4 := by
    rw [abs_mul]
    exact (mul_le_mul hu.le hx (abs_nonneg _) ((abs_nonneg _).trans hu.le)).trans_lt hd
  have h₂ : |(w-1)*v| < ε / 4 := by
    rw [abs_mul]
    exact (mul_le_mul hw.le hv (abs_nonneg _) ((abs_nonneg _).trans hw.le)).trans_lt hd
  have h₃ : |w*(y-v)| ≤ 2*(ε / 4) := by
    rw [abs_mul]
    exact mul_le_mul hw'.le hy.le (abs_nonneg _) zero_le_two
  rw [show u*x + w*y - v = u*x + (w-1)*v + w*(y-v) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [abs_add_le (u*x) ((w-1)*v), h₁, h₂, h₃])

omit [MeasurableSpace X] in
theorem reading_add {k : ℕ} (z : ℕ → X) (f : X → ℝ) (hn : 0 < radius n)
    (hk : 0 < radius k) :
    reading f (n+k) z =
      radius n / radius (n+k) * reading f n z +
      radius k / radius (n+k) * reading f k (Blocks.data obs n z) := by
  unfold reading
  rw [total_add, add_div]
  congr 1 <;> field_simp

/-- Every direction of squared length below one gives infinitely
many simultaneous visits on the original stream. -/
theorem recurrent [Finite I] (hf : ∀ i, Bounded q (F i)) (hh : Bounded q h)
    (hv : cross q h h < 1) (he : 0 < ε) :
    ∀ᵐ z ∂law q, ∃ᶠ n in atTop, z ∈ box q F h ε n := by
  obtain ⟨B, hB⟩ := (finite_range (fun i =>
    max (√(cross q (F i) (F i))) |cross q (F i) h|)).bddAbove
  let M := |B| + 1
  have hm : 0 < M := by unfold M; positivity
  have hb (i : I) : cross q (F i) (F i) < M^2 ∧ |cross q (F i) h| ≤ M := by
    have ht := hB (mem_range_self i)
    have ht' : B < M := lt_of_le_of_lt (le_abs_self B) (lt_add_one _)
    exact ⟨(sqrt_lt' hm).mp ((max_le_iff.mp ht).1.trans_lt ht'),
      (max_le_iff.mp ht).2.trans ht'.le⟩
  let δ := ε / 8 / M
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ * M < ε / 4 := by rw [show δ * M = ε/8 from div_mul_cancel₀ _ hm.ne']; linarith
  obtain ⟨D, hD, hδ⟩ := fractions hd
  have hu := ae_all_iff.mpr fun i => (hf i).absolute hm (hb i).1
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < D+1)
  have ht' : Tendsto (fun j : ℕ => (D+1)^j + D * (D+1)^j) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) ht
  filter_upwards [hu, long_blocks hf hh hv (show 0 < ε / 4 by positivity) hD] with z hz h
  apply ht'.frequently
  refine h.mp ?_
  have hp : ∀ᶠ n in atTop, 0 < radius n :=
    ((eventually_gt_atTop 0).and (time_top.eventually_gt_atTop 0)).mono
      fun _ h => radius_pos h.1 h.2
  filter_upwards [ht.eventually (eventually_all.mpr hz), ht.eventually hδ,
    ht.eventually hp, (grows hD).eventually hp] with j hj he' hn hk hw i
  rw [reading_add z _ hn hk]
  exact transfer hd' (hj i).le (hb i).2 (hw i) he'.1 he'.2.1 he'.2.2

end Rati.SLT.Phase.Stream.LIL
