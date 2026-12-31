/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.SmallCost
import RatiSLT.Analytic.RevisionPath

/-!
# Almost sure exponents of revision cost and passage time

At geometric dates with quadratic exponents the small-ball estimate
for leader shortfall and its uniform second moment give summable
tail bounds in opposite directions. Monotonicity fills the gaps.
This is enough to turn an additive tracking theorem at the quarter
power into relative tracking of cumulative KL, despite arbitrarily
small normalized accumulation on every sparse calendar.

Inverting the result allows every diverging path of budgets and
every rule between the first hit and strict settlement.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace SmallCost

variable {F : ℕ → Ω → ℝ} {m : ℕ} {a : ℝ}

/-- Consecutive log dates have ratio tending to one. -/
def tick (m k : ℕ) := m ^ k * m ^ (k^2)

theorem summable_events {A : ℕ → Set Ω} {f : ℕ → ℝ} (hs : Summable f)
    (h : ∀ᶠ k in atTop, P.real (A k) ≤ f k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k := by
  have ht : Summable (fun k => P.real (A k)) := by
    refine hs.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] using h
  apply ae_eventually_notMem
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ht.tsum_ofReal_ne_top

theorem ceiling (h : Second P (fun n ω => F n ω / √n)) (hm : 2 ≤ m) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, F (tick m k) ω ≤ (m : ℝ) ^ k * √(tick m k) := by
  obtain ⟨C,hC⟩ := h
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have hs := (summable_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hm')).mul_left C
  let A k := {ω | (m : ℝ) ^ k * √(tick m k) < F (tick m k) ω}
  suffices ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k by
    simpa only [A,mem_ofPred_eq,not_lt] using this
  refine summable_events hs (.of_forall fun k => ?_)
  let n := tick m k
  have hn : 0 < n := by unfold n tick; positivity
  let g ω := (F n ω / √n)^2
  have ht : A k ⊆ {ω | (m : ℝ) ^ k ≤ g ω} := by
    intro ω hω
    have hu : (m : ℝ) ^ k < F n ω / √n := (lt_div_iff₀ (by positivity)).mpr hω
    have hv := one_le_pow₀ hm'.le (n := k)
    exact hu.le.trans (by unfold g; nlinarith)
  refine (measureReal_mono ht).trans ?_
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => sq_nonneg _) (hC n).1.integrable_sq _).trans (hC n).2

theorem Decay.floor (h : Decay P F) :
    ∃ (m : ℕ) (a : ℝ), 2 ≤ m ∧ 0 < a ∧
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, a * √((m : ℝ) ^ (k ^ 2)) < F (tick m k) ω := by
  obtain ⟨m,a,K,ρ,hm,ha,hK,hr,hr',hu⟩ := h
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < m from hm)).comp
    (tendsto_pow_atTop (by decide : 2 ≠ 0))
  let A k := {ω | F (tick m k) ω ≤ a * √((m : ℝ) ^ (k ^ 2))}
  refine ⟨m,a,hm,ha,?_⟩
  suffices ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k by
    simpa only [A,mem_ofPred_eq,not_le] using this
  refine summable_events ((summable_geometric_of_lt_one hr.le hr').mul_left K) ?_
  filter_upwards [ht.eventually hu] with k hk
  simpa only [A,tick,comp_apply,Nat.cast_pow] using hk k

/-- Interpolation uses the last tick no greater than n. -/
theorem bracket (hm : 2 ≤ m) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      ∀ᶠ n in atTop, tick m (r n) ≤ n ∧ n < tick m (r n + 1) := by
  let r (n : ℕ) := Nat.findGreatest (fun k => tick m k ≤ n) n
  refine ⟨r,tendsto_atTop.2 fun k => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (tick m k)] with n hn ht
    exact Nat.le_findGreatest hn ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hb : tick m (r n) ≤ n :=
    Nat.findGreatest_spec (P := fun k => tick m k ≤ n) (Nat.zero_le n) (by simpa [tick] using hn)
  have hu : r n < tick m (r n) := lt_of_lt_of_le (Nat.lt_pow_self hm)
    (Nat.le_mul_of_pos_right _ (by positivity))
  exact ⟨hb,lt_of_not_ge (Nat.findGreatest_is_greatest
    (P := fun k => tick m k ≤ n) (n := n) (k := r n + 1)
    (Nat.lt_succ_self (r n)) (Nat.succ_le_of_lt (hu.trans_le hb)))⟩

theorem next {u : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun k => u k / (k : ℝ) ^ 2) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => u (k+1) / (k : ℝ) ^ 2) atTop (𝓝 c) := by
  have h₁ := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have h₂ := (h.comp (tendsto_add_atTop_nat 1)).mul (h₁.pow 2)
  rw [add_zero,one_pow,mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [comp_apply,Nat.cast_add,Nat.cast_one]
  field_simp

theorem tick_log (hm : 2 ≤ m) :
    Tendsto (fun k : ℕ => log (tick m k) / (k : ℝ) ^ 2) atTop (𝓝 (log m)) := by
  have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const 1).mul_const (log m)
  rw [zero_add,one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [tick,Nat.cast_mul,Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_pow]
  field_simp

theorem logs {u : ℕ → ℝ} (hm : 2 ≤ m) (ha : 0 < a)
    (hl : ∀ᶠ k in atTop, a * √((m : ℝ) ^ (k ^ 2)) < u (tick m k))
    (hh : ∀ᶠ k in atTop, u (tick m k) ≤ (m : ℝ) ^ k * √(tick m k)) :
    Tendsto (fun k : ℕ => log (u (tick m k)) / (k : ℝ) ^ 2) atTop (𝓝 (log m / 2)) := by
  have h₁ : Tendsto (fun k : ℕ => log a / (k : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have h₂ := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (log m)
  have hx := h₁.add_const (log m / 2)
  have hy := h₂.add ((tick_log hm).div_const 2)
  rw [zero_add] at hx
  rw [zero_mul,zero_add] at hy
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hy ?_ ?_
  · filter_upwards [hl,eventually_gt_atTop 0] with k hk hp
    have ht := log_lt_log (by positivity) hk
    rw [Real.log_mul ha.ne' (by positivity),Real.log_sqrt (by positivity),
      Real.log_pow,Nat.cast_pow] at ht
    field_simp
    linarith
  filter_upwards [hl,hh,eventually_gt_atTop 0] with k hk hh' hp
  have ht := Real.log_le_log (lt_trans (by positivity) hk) hh'
  have hT : 0 < tick m k := by unfold tick; positivity
  rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),
    Real.log_pow] at ht
  field_simp
  linarith

theorem extend {u : ℕ → ℝ} {c : ℝ} {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (ht : ∀ᶠ n in atTop, tick m (r n) ≤ n ∧ n < tick m (r n + 1))
    (hu : Monotone u) (hp : ∀ᶠ k in atTop, 0 < u (tick m k))
    (he : Tendsto (fun k : ℕ => log (u (tick m k)) / (k : ℝ) ^ 2) atTop (𝓝 c)) :
    Tendsto (fun n => log (u n) / (r n:ℝ)^2) atTop (𝓝 c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (he.comp hr) ((next he).comp hr) ?_ ?_
  · filter_upwards [ht,hr.eventually hp] with n hn h
    exact div_le_div_of_nonneg_right (Real.log_le_log h (hu hn.1)) (sq_nonneg _)
  filter_upwards [ht,hr.eventually hp] with n hn h
  exact div_le_div_of_nonneg_right (Real.log_le_log (h.trans_le (hu hn.1))
    (hu hn.2.le)) (sq_nonneg _)

/-- Logarithmic growth exponent from small-ball decay and a second
moment bound. The normalizing constant need not converge on a path. -/
theorem Decay.growth (h : Decay P F)
    (hM : ∀ᵐ ω ∂P, Monotone (fun n => F n ω))
    (h₂ : Second P (fun n ω => F n ω / √n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop atTop ∧
      Tendsto (fun n => log (F n ω) / log n) atTop (𝓝 (1 / 2 : ℝ)) := by
  obtain ⟨m,a,hm,ha,hl⟩ := h.floor
  obtain ⟨r,hr,ht⟩ := bracket hm
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m from hm)
  have hg := (tendsto_pow_atTop_atTop_of_one_lt hm').comp
    (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hg' := ((tendsto_sqrt_atTop.comp hg).const_mul_atTop ha).comp hr
  have hv := extend (u := fun n => (n:ℝ)) hr ht Nat.mono_cast
    (.of_forall fun k => by unfold tick; positivity) (tick_log hm)
  filter_upwards [hl,ceiling h₂ hm,hM] with ω hw hq hω
  have hx := extend (u := fun n => F n ω) hr ht hω
    (hw.mono fun k hk => lt_trans (by positivity) hk) (logs (u := fun n => F n ω) hm ha hw hq)
  constructor
  · refine tendsto_atTop_mono' _ ?_ hg'
    filter_upwards [ht,hr.eventually hw] with n hn h'
    exact h'.le.trans (hω hn.1)
  have hy := hx.div hv (Real.log_pos hm').ne'
  rw [show log m / 2 / log m = 1 / 2 by have := Real.log_pos hm'; field_simp] at hy
  refine hy.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ (c := (r n:ℝ)^2) (by positivity) _ _

open Sequential.Occupation Sequential.LogAverage

variable {u v : ℕ → ℝ} {d : ℝ}

theorem log_ratio (hv : Tendsto v atTop atTop) (hd : 0 < d)
    (h : Tendsto (fun n => u n / v n) atTop (𝓝 d)) :
    Tendsto (fun n => log (u n) / log (v n)) atTop (𝓝 1) := by
  have ht := ((h.log hd.ne').div_atTop (tendsto_log_atTop.comp hv)).add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 1,h.eventually_const_lt hd] with n hn hh
  have hp := zero_lt_one.trans hn
  have hu := (div_pos_iff_of_pos_right hp).mp hh
  have hv' := Real.log_pos hn
  rw [comp_apply,Real.log_div hu.ne' hp.ne']
  field_simp
  ring

theorem rate_exponent (p : ℝ) :
    Tendsto (fun n => log (rate p n) / log n) atTop (𝓝 (1/4:ℝ)) := by
  have hx : Tendsto (fun n => clock n / log n) atTop (𝓝 1) := by
    refine log_ratio (v := fun n => (n:ℝ)) (u := fun n => (n:ℝ)+2)
      tendsto_natCast_atTop_atTop zero_lt_one ?_
    have hu := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const 2).const_add 1
    rw [zero_mul,add_zero] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have hz := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp clock_top).mul hx
  have hh := (hx.div_const 4).add (hz.const_mul p)
  rw [zero_mul,mul_zero,add_zero] at hh
  refine hh.congr fun n => ?_
  have hc := clock_pos n
  simp only [comp_apply,id_eq,rate]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),
    Real.log_sqrt (by positivity),Real.log_rpow hc]
  change clock n / log n / 4 + p * (log (clock n) / clock n * (clock n / log n)) =
    (clock n / 2 / 2 + p * log (clock n)) / log n
  rw [div_mul_div_cancel₀ hc.ne']
  ring

/-- Every fraction of a quarter power remains available after
passing from absolute to relative error. -/
theorem savings (hv : Tendsto v atTop atTop)
    (h : Tendsto (fun n => log (v n) / log n) atTop (𝓝 (1 / 2 : ℝ)))
    {s : ℝ} (hs : s < 1 / 4) (p : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^s * rate p n / v n) atTop (𝓝 0) := by
  have ht := ((h.sub (rate_exponent p)).sub_const s).pos_mul_atTop
    (by linarith : 0 < 1/2 - 1/4 - s) (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).congr' ?_
  filter_upwards [hv.eventually_gt_atTop 0,eventually_gt_atTop 1] with n hn hn'
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn')
  have hp := rate_pos p n
  simp only [comp_apply]
  rw [← Real.exp_log (show 0 < (n:ℝ)^s * rate p n / v n by positivity),
    Real.log_div (by positivity) hn.ne',Real.log_mul (by positivity) hp.ne',
    Real.log_rpow (by positivity)]
  congr 1
  field_simp
  ring

theorem relative (hv : Tendsto v atTop atTop)
    (h : Tendsto (fun n => log (v n) / log n) atTop (𝓝 (1 / 2 : ℝ)))
    {p s : ℝ} (hs : s < 1 / 4)
    (hu : Tendsto (fun n => (u n - v n) / rate p n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^s * (u n / v n - 1)) atTop (𝓝 0) := by
  have ht := hu.mul (savings hv h hs p)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 0] with n hn
  have hp := rate_pos p n
  field_simp

end SmallCost

open Learning Grid SmallCost Sequential.Occupation

variable {I X : Type*} [Fintype I] [Nonempty I] [MeasurableSpace X]
  {q : Measure X} [IsProbabilityMeasure q] {Xs : ℕ → Ω → X} {hiid : IsIIDSample q Xs P}
  {D : I → Basin q} {a : I} {b : ℕ → Ω → ProbDist I ℝ} {β γ : ℝ}

/-- The log slope of the accumulated hindsight shortfall is 1/2
almost surely, even if the empirical maximizer is often tied. -/
theorem Follows.growth (h : Follows D a hiid b)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᵐ ω ∂P, Tendsto (fun n => switchingCost D a Xs b n ω) atTop atTop ∧
      Tendsto (fun n => log (switchingCost D a Xs b n ω) / log n) atTop (𝓝 (1 / 2 : ℝ)) :=
  (h.small_cost hi h₂ hc).growth h.monotone (h.budget hi h₂).1

/-- Cumulative posterior KL per unit of leader shortfall approaches
the inverse temperature. The same event works for every error
exponent below 1/4. -/
theorem Follows.relative_tracking (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, s < 1 / 4 → Tendsto (fun n : ℕ =>
      (n : ℝ)^s * (movement D β Xs n ω / switchingCost D a Xs b n ω - β)) atTop (𝓝 0) := by
  filter_upwards [h.growth hi h₂ hc,h.tracking_rate (by norm_num : (1:ℝ) < 2)
    ha hi h₂ hβ] with ω hw ht s hs
  have hu := (SmallCost.relative (u := fun n => movement D β Xs n ω / β)
    hw.1 hw.2 hs ht).mul_const β
  rw [zero_mul] at hu
  refine hu.congr fun n => ?_
  rw [div_right_comm,mul_assoc,sub_mul,div_mul_cancel₀ _ hβ.ne',one_mul]

/-- Almost-sure exponent of cumulative old-to-new KL, with no
fixed tie size or nonsingularity requirement on the score vector. -/
theorem movement_growth (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᵐ ω ∂P, Tendsto (fun n => log (movement D β Xs n ω) / log n) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := follows_leaders D a hiid
  filter_upwards [h.growth hi h₂ hc,h.relative_tracking ha hi h₂ hβ hc] with ω hw ht
  have hr := ht 0 (by norm_num)
  simp only [rpow_zero,one_mul] at hr
  have hr' := hr.add_const β
  simp only [sub_add_cancel,zero_add] at hr'
  have hu := (log_ratio (u := fun n => movement D β Xs n ω) hw.1 hβ hr').mul hw.2
  rw [one_mul] at hu
  refine hu.congr' ?_
  filter_upwards [(tendsto_log_atTop.comp hw.1).eventually_gt_atTop 0] with n hn
  exact div_mul_div_cancel₀ hn.ne'

/-- Two positive fixed temperatures on the same data have pathwise
proportional cumulative KL, with vanishing relative error at every
power strictly smaller than one quarter. -/
theorem temperature_ratio_rate (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) (hγ : 0 < γ)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, s < 1 / 4 → Tendsto (fun n : ℕ =>
      (n : ℝ)^s * (movement D β Xs n ω / movement D γ Xs n ω - β/γ)) atTop (𝓝 0) := by
  filter_upwards [temperature_path D a hiid (by norm_num : (1:ℝ) < 2) ha hi h₂ hβ hγ,
    movement_diverges D a hiid ha hi h₂ hγ hc,
    movement_growth D a hiid ha hi h₂ hγ hc] with ω ht hv hw s hs
  have hu := (ht.mul (savings hv hw hs 2)).mul_const β
  rw [zero_mul,zero_mul] at hu
  refine hu.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 0] with n hn
  have hp := rate_pos 2 n
  field_simp

theorem temperature_ratio (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) (hγ : 0 < γ)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᵐ ω ∂P, Tendsto (fun n => movement D β Xs n ω / movement D γ Xs n ω)
      atTop (𝓝 (β/γ)) := by
  filter_upwards [temperature_ratio_rate D a hiid ha hi h₂ hβ hγ hc] with ω ht
  simpa using (ht 0 (by norm_num)).add_const (β/γ)

/-- Pathwise inversion of a logarithmic exponent. A budget can
depend on the whole path and need not be monotone. Long intervals
at exact equality are included. -/
theorem Between.exponent {F B : ℕ → ℝ} {τ : ℕ → ℕ} {d : ℝ}
    (h : Between F B τ) (hm : Monotone F)
    (hF : Tendsto F atTop atTop) (hd : 0 < d)
    (he : Tendsto (fun n => log (F n) / log n) atTop (𝓝 d))
    (hB : Tendsto B atTop atTop) :
    Tendsto (fun n => log (τ n) / log (B n)) atTop (𝓝 d⁻¹) := by
  have hu : ∀ᶠ n in atTop, F (τ n - 1) ≤ B n ∧ B n ≤ F (τ n) := by
    filter_upwards [h,hB.eventually_gt_atTop (F 0)] with n hn h₀
    obtain ⟨H,hH⟩ := eventually_atTop.1 (hF.eventually_gt_atTop (B n))
    have hh : Passage.Bracket 0 (fun k => F k - B n) H :=
      Passage.bracket (sub_neg.mpr h₀) (fun k hk => sub_pos.mpr (hH k hk))
    obtain ⟨hl,hr⟩ := hn H hh
    exact ⟨(hm (Nat.sub_le_sub_right hr _)).trans (sub_nonpos.mp hh.previous),
      (sub_nonneg.mp hh.reached).trans (hm hl)⟩
  have ht : Tendsto τ atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hu,hB.eventually_gt_atTop (F k)] with n hn hk
    exact (lt_of_not_ge fun h' => hk.not_ge (hn.2.trans (hm h'))).le
  have hl : Tendsto (fun k : ℕ => log (↑(k-1) : ℝ) / log k) atTop (𝓝 1) := by
    refine log_ratio (u := fun k => (↑(k-1) : ℝ)) (v := fun k => (k:ℝ))
      tendsto_natCast_atTop_atTop zero_lt_one ?_
    have hx := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    rw [sub_zero] at hx
    refine hx.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Nat.cast_sub hk,Nat.cast_one]
    field_simp
  have hx := (he.comp (tendsto_sub_atTop_nat 1)).mul hl
  rw [mul_one] at hx
  have hh : Tendsto (fun n => log (B n) / log (τ n)) atTop (𝓝 d) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hx.comp ht) (he.comp ht) ?_ ?_
    · filter_upwards [hu,ht.eventually (eventually_gt_atTop 2),
        (hF.comp ((tendsto_sub_atTop_nat 1).comp ht)).eventually_gt_atTop 0] with n hn ht' hf
      have hp : 1 < (↑(τ n - 1) : ℝ) := by exact_mod_cast (by omega : 1 < τ n - 1)
      simp only [comp_apply]
      rw [div_mul_div_cancel₀ (Real.log_pos hp).ne']
      exact div_le_div_of_nonneg_right (Real.log_le_log hf hn.1)
        (Real.log_natCast_nonneg _)
    filter_upwards [hu,hB.eventually_gt_atTop 0] with n hn hb
    exact div_le_div_of_nonneg_right (Real.log_le_log hb hn.2) (Real.log_natCast_nonneg _)
  simpa only [inv_div] using hh.inv₀ hd.ne'

/-- One probability-one event for *every* diverging budget and
choice of crossing date along the realized posterior path. -/
theorem budget_growth (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᵐ ω ∂P, ∀ (B : ℕ → ℝ) (τ : ℕ → ℕ), Tendsto B atTop atTop →
      Between (fun k => movement D β Xs k ω) B τ →
      Tendsto (fun n => log (τ n) / log (B n)) atTop (𝓝 2) := by
  filter_upwards [movement_diverges D a hiid ha hi h₂ hβ hc,
    movement_growth D a hiid ha hi h₂ hβ hc] with ω hf he B τ hb ht
  simpa using ht.exponent (movement_mono D β Xs ω) hf (by norm_num : (0:ℝ) < 1/2) he hb

end Rati.SLT.Phase.Basin.Ensemble
