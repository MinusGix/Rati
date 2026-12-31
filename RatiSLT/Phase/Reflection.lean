/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Sequential
import RatiSLT.Phase.Fluctuations

/-!
# Predictable signs and reflection of an empirical score

An iid real contrast with zero mean and unit second moment may be
flipped before each observation using any rule based on earlier draws.
The rule can also depend on the final horizon. The terminal statistic
still satisfies the CLT. The maximum has a half-normal limit, by a
second such sign rule that reflects after a level is first crossed.

No symmetric increments, strong approximation or third moments are
assumed. This gives an explicit law for a running correction supported
at ties between two reference scores.
-/

noncomputable section
namespace Rati.SLT.Phase.Sequential.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ProbabilityTheory

variable {X Ω : Type*} [mx : MeasurableSpace X] [m : MeasurableSpace Ω]
  {q : Measure X} {P : Measure Ω} {Xs : ℕ → Ω → X} {g : X → ℝ}
  {a : ℕ → Ω → ℝ}

/-- Sum after predictable investment at rate a. -/
def walk (g : X → ℝ) (Xs : ℕ → Ω → X) (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range n, a k ω * g (Xs k ω)

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem step (g : X → ℝ) (Xs : ℕ → Ω → X) (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walk g Xs a (n+1) ω = walk g Xs a n ω + a n ω * g (Xs n ω) := by
  rw [walk, walk, Finset.sum_range_succ]

structure Signs (hiid : IsIIDSample q Xs P) (a : ℕ → Ω → ℝ) : Prop where
  past_meas : ∀ k, Measurable[past hiid k] (a k)
  values : ∀ k ω, a k ω = 1 ∨ a k ω = -1

variable {hiid : IsIIDSample q Xs P}

theorem adapted (hiid : IsIIDSample q Xs P) (hg : Measurable g)
    (ha : ∀ k, Measurable[past hiid k] (a k)) (n : ℕ) :
    Measurable[past hiid n] (walk g Xs a n) := by
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  have hkn := Finset.mem_range.mp hk
  exact ((ha k).mono ((past hiid).mono hkn.le) le_rfl).mul (hg.comp (observed hiid hkn))

theorem Signs.measurable (ha : Signs hiid a) (hg : Measurable g) (n : ℕ) :
    Measurable (walk g Xs a n) :=
  (adapted hiid hg ha.past_meas n).mono ((past hiid).le n) le_rfl

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P]

/-- A contrast standardized under the one-draw law. -/
structure Standard (q : Measure X) (g : X → ℝ) : Prop where
  meas : Measurable g
  center : ∫ x, g x ∂q = 0
  second : ∫ x, g x ^ 2 ∂q = 1

omit [IsProbabilityMeasure q] in
theorem Standard.two (h : Standard q g) : MemLp g 2 q :=
  (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr
    (.of_integral_ne_zero (h.second.trans_ne one_ne_zero))

private def wave (t x : ℝ) := Complex.exp (t * (x : ℂ) * Complex.I)

private lemma modulus (t x : ℝ) : ‖wave t x‖ = 1 := by
  rw [wave, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_wave (t : ℝ) : Continuous (wave t) := by
  unfold wave
  fun_prop

private theorem wave_integrable {f : Ω → ℝ} (hf : Measurable f) (t : ℝ) :
    Integrable (fun ω => wave t (f ω)) P :=
  (integrable_const (1:ℝ)).mono' (((continuous_wave t).measurable.comp hf).aestronglyMeasurable)
    (Eventually.of_forall fun _ => (modulus ..).le)

omit [IsProbabilityMeasure P] in
private theorem wave_mean {f : Ω → ℝ} (hf : Measurable f) (t : ℝ) (P : Measure Ω) :
    (∫ ω, wave t (f ω) ∂P) = charFun (P.map f) t := by
  rw [charFun_apply_real]
  exact (integral_map hf.aemeasurable (continuous_wave t).aestronglyMeasurable).symm

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
private theorem factor {n : ℕ} {V : Ω → ℂ} (hv : Measurable[past hiid n] V)
    (hg : Measurable g) (t : ℝ) :
    (∫ ω, V ω * wave t (g (Xs n ω)) ∂P) = (∫ ω, V ω ∂P) * charFun (q.map g) t := by
  have hr := (continuous_wave t).measurable.comp hg
  have hm : AEStronglyMeasurable V P :=
    (hv.mono ((past hiid).le n) le_rfl).aestronglyMeasurable
  have hh : AEStronglyMeasurable (wave t ∘ g ∘ Xs n) P :=
    (hr.comp (hiid.measurePreserving n).measurable).aestronglyMeasurable
  have ht : IndepFun V (wave t ∘ g ∘ Xs n) P :=
    indep_of_indep_of_le (fresh hiid n).symm hv.comap_le
      (hr.comp (comap_measurable (Xs n))).comap_le
  refine (ht.integral_fun_mul_eq_mul_integral hm hh).trans (congrArg (_ * ·) ?_)
  rw [← wave_mean hg, ← (hiid.measurePreserving n).map_eq]
  exact (integral_map (hiid.measurePreserving n).measurable.aemeasurable
    hr.aestronglyMeasurable).symm

omit [IsProbabilityMeasure q] in
private theorem one_step (hg : Measurable g) (ha : Signs hiid a) (n : ℕ) (t : ℝ) :
    ‖charFun (P.map (walk g Xs a (n+1))) t -
      charFun (P.map (walk g Xs a n)) t * charFun (q.map g) t‖ ≤
      ‖charFun (q.map g) (-t) - charFun (q.map g) t‖ := by
  let U (ω) := wave t (walk g Xs a n ω)
  let V (ω) := if a n ω = 1 then 0 else U ω
  have hu : Measurable[past hiid n] U :=
    (continuous_wave t).measurable.comp (adapted hiid hg ha.past_meas n)
  have hv : Measurable[past hiid n] V :=
    Measurable.ite (measurableSet_eq_fun (ha.past_meas n) measurable_const) measurable_const hu
  have hb (ω) : ‖V ω‖ ≤ 1 := by
    unfold V U
    split <;> simp [modulus]
  have hv' := hv.mono ((past hiid).le n) le_rfl
  have hi : Integrable V P :=
    (integrable_const (1:ℝ)).mono' hv'.aestronglyMeasurable (Eventually.of_forall hb)
  let w (t : ℝ) ω := wave t (g (Xs n ω))
  have hw (r) : Measurable (w r) :=
    (continuous_wave r).measurable.comp (hg.comp (hiid.measurePreserving n).measurable)
  have hw' (r) : ∀ᵐ ω ∂P, ‖w r ω‖ ≤ 1 := Eventually.of_forall fun _ => (modulus ..).le
  have hp (r) := hi.mul_bdd (hw r).aestronglyMeasurable (hw' r)
  have hp' := (wave_integrable (ha.measurable hg n) t).mul_bdd
    (hw t).aestronglyMeasurable (hw' t)
  have he (ω) : wave t (walk g Xs a (n+1) ω) - U ω * w t ω =
      V ω * w (-t) ω - V ω * w t ω := by
    rw [step]
    rcases ha.values n ω with h | h
    · simp [V, U, w, h, wave, mul_add, add_mul, Complex.exp_add]
    · norm_num [V, U, w, h, wave, mul_add, add_mul, Complex.exp_add]
  rw [← wave_mean (ha.measurable hg _), ← wave_mean (ha.measurable hg _),
    ← factor hu hg, ← integral_sub (wave_integrable (ha.measurable hg _) _) hp']
  change ‖∫ ω, wave t (walk g Xs a (n+1) ω) - U ω * w t ω ∂P‖ ≤ _
  simp only [he]
  rw [integral_sub (hp (-t)) (hp t)]
  unfold w
  rw [factor hv hg, factor hv hg, ← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((norm_integral_le_of_norm_le
    (integrable_const (1:ℝ)) (Eventually.of_forall hb)).trans_eq (by simp))

/-- Every predictable sign choice incurs only the odd part of the
one-step characteristic function per step. -/
theorem Signs.comparison (ha : Signs hiid a) (hg : Measurable g) (n : ℕ) (t : ℝ) :
    ‖charFun (P.map (walk g Xs a n)) t - charFun (q.map g) t ^ n‖ ≤
      n * ‖charFun (q.map g) (-t) - charFun (q.map g) t‖ := by
  have : IsProbabilityMeasure (q.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  induction n with
  | zero => simp [← wave_mean (ha.measurable hg _), walk, wave]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul, add_comm (_ * ‖_‖)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (one_step hg ha n t) ?_)
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)).trans ih

omit [IsProbabilityMeasure P] in
private theorem odd_small (h : Standard q g) (t : ℝ) :
    Tendsto (fun n : ℕ => n * ‖charFun (q.map g) (-((√n)⁻¹ * t)) -
      charFun (q.map g) ((√n)⁻¹ * t)‖) atTop (𝓝 0) := by
  have he := taylor_charFun_two h.meas.aemeasurable h.center h.second
  have ht : Tendsto (fun n : ℕ => (√n)⁻¹ * t) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const t
  have hh : (fun x => charFun (q.map g) (-x) - charFun (q.map g) x) =o[𝓝 0]
      fun x => x ^ 2 := by
    have hm := he.comp_tendsto (show Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).neg)
    simp only [Function.comp_def, Complex.ofReal_neg, neg_sq] at hm
    simpa only [sub_sub_sub_cancel_right] using hm.sub he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / (t^2 + 1) := by positivity
  filter_upwards [ht.eventually (hh.bound hp), eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)).trans_lt ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, inv_pow,
    sq_sqrt (Nat.cast_nonneg _)]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn'
  field_simp
  linarith

/-- A triangular array version of the predictable-sign CLT. No
independence of the transformed increments is needed. -/
theorem signed_clt (h : Standard q g) {b : ℕ → ℕ → Ω → ℝ}
    (hb : ∀ n, Signs hiid (b n)) :
    TendstoInDistribution (fun (n : ℕ) ω => (√n)⁻¹ * walk g Xs (b n) n ω)
      atTop id (fun _ => P) (gaussianReal 0 1) where
  forall_aemeasurable n := (measurable_const.mul ((hb n).measurable h.meas n)).aemeasurable
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    have hc := tendsto_charFun_inv_sqrt_mul_pow h.meas.aemeasurable h.center h.second t
    have ht : Tendsto (fun n : ℕ => charFun (P.map (walk g Xs (b n) n)) ((√n)⁻¹ * t) -
        charFun (q.map g) ((√n)⁻¹ * t) ^ n) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hb n).comparison h.meas n _) (odd_small h t)
    have he := ht.add hc
    simp only [sub_add_cancel, zero_add] at he
    change Tendsto (fun n : ℕ => charFun (P.map (fun ω => (√n)⁻¹ *
      walk g Xs (b n) n ω)) t) atTop (𝓝 (charFun ((gaussianReal 0 1).map id) t))
    simpa only [charFun_map_mul_comp ((hb _).measurable h.meas _).aemeasurable,
      Measure.map_id, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      NNReal.coe_one, Complex.ofReal_one, one_mul, neg_div] using he

/-- Running maximum, including time zero. -/
def peak (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => z 0
  | n+1 => max (peak z n) (z (n+1))

variable {z : ℕ → ℝ} {n k : ℕ}

theorem le_peak (z : ℕ → ℝ) (h : k ≤ n) : z k ≤ peak z n := by
  induction n with
  | zero => simp [Nat.eq_zero_of_le_zero h, peak]
  | succ n ih =>
    rw [peak]
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_max_right _ _
    exact le_max_of_le_left (ih (Nat.le_of_lt_succ h'))

theorem peak_le {t : ℝ} (h : ∀ k ≤ n, z k ≤ t) : peak z n ≤ t := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [peak]
    exact max_le (ih fun k hk => h k (Nat.le_succ_of_le hk)) (h _ le_rfl)

theorem peak_meas {Y : ℕ → Ω → ℝ} (h : ∀ k ≤ n, Measurable (Y k)) :
    Measurable (fun ω => peak (fun i => Y i ω) n) := by
  induction n with
  | zero => exact h _ le_rfl
  | succ n ih =>
    simp only [peak]
    exact (ih fun k hk => h k (Nat.le_succ_of_le hk)).max (h _ le_rfl)

/-- A deterministic endpoint estimate. -/
theorem peak_small (h : Tendsto (fun n => z n / √n) atTop (𝓝 0)) :
    Tendsto (fun n => peak (fun i => |z i|) n / √n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.eventually (Metric.ball_mem_nhds _
    (half_pos hε))).and (eventually_gt_atTop 0))
  let A := peak (fun i => |z i|) N
  filter_upwards [hs.eventually_gt_atTop 0,
    ((tendsto_const_nhds (x := A)).div_atTop hs).eventually_le_const (half_pos hε)]
    with n hn ha
  dsimp only [comp_apply] at ha hn
  have hp : 0 ≤ peak (fun i => |z i|) n :=
    (abs_nonneg (z n)).trans (le_peak _ le_rfl)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hp hn.le)]
  refine lt_of_le_of_lt ((div_le_iff₀ hn).mpr (peak_le fun k hk => ?_)) (half_lt_self hε)
  rcases le_total k N with hkn | hkn
  · exact (le_peak (fun i => |z i|) hkn).trans ((div_le_iff₀ hn).mp ha)
  obtain ⟨ht,hk'⟩ := hN k hkn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sqrt_nonneg _),
    div_lt_iff₀ (by positivity)] at ht
  exact ht.le.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast hk))
    (half_pos hε).le)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
/-- Each fresh draw is negligible on the square-root scale whenever
the observation has a finite second moment. -/
theorem increment_small (hiid : IsIIDSample q Xs P) (hg : Measurable g) (hL : MemLp g 2 q) :
    ∀ᵐ ω ∂P, Tendsto (fun n => g (Xs n ω) / √n) atTop (𝓝 0) := by
  let f x := g x ^ 2
  have hm : Measurable f := hg.pow_const _
  have hd (i) : IdentDistrib (f ∘ Xs i) (f ∘ Xs 0) P P :=
    (show IdentDistrib (Xs i) (Xs 0) P P from
      ⟨(hiid.measurePreserving i).measurable.aemeasurable,
        (hiid.measurePreserving 0).measurable.aemeasurable,
        (hiid.measurePreserving i).map_eq.trans (hiid.measurePreserving 0).map_eq.symm⟩).comp hm
  have ht := strong_law_ae_real (fun i => f ∘ Xs i)
    ((hiid.measurePreserving 0).integrable_comp_of_integrable hL.integrable_sq)
    (fun i j hij => (hiid.indep.indepFun hij).comp hm hm) hd
  filter_upwards [ht] with ω hw
  have h₁ := (hw.comp (tendsto_add_atTop_nat 1)).sub
    (hw.mul (tendsto_natCast_div_add_atTop (1:ℝ)))
  rw [mul_one, sub_self] at h₁
  have h₂ : Tendsto (fun n : ℕ => g (Xs n ω)^2 / n) atTop (𝓝 0) := by
    have he := h₁.div (tendsto_natCast_div_add_atTop (1:ℝ)) one_ne_zero
    rw [zero_div] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply, comp_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, f]
    field_simp
    ring
  have hs := h₂.sqrt
  rw [Real.sqrt_zero] at hs
  refine squeeze_zero_norm' ?_ hs
  filter_upwards with n
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _),sqrt_div (sq_nonneg _),
    sqrt_sq_eq_abs]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
/-- The overshoot scale is negligible even for unbounded draws. -/
theorem jump_small (hiid : IsIIDSample q Xs P) (h : Standard q g) :
    ∀ᵐ ω ∂P, Tendsto (fun n => peak (fun i => |g (Xs i ω)|) n / √n)
      atTop (𝓝 0) :=
  (increment_small hiid h.meas h.two).mono fun _ hw => peak_small hw

section Flip
omit [IsProbabilityMeasure q] [IsProbabilityMeasure P]

def record (g : X → ℝ) (Xs : ℕ → Ω → X) (a : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  peak (fun i => walk g Xs a i ω) n

def jumps (g : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  peak (fun i => |g (Xs i ω)|) n

def flip (g : X → ℝ) (Xs : ℕ → Ω → X) (a : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (ω : Ω) :=
  if b < record g Xs a n ω then -a n ω else a n ω

theorem Signs.record_past (ha : Signs hiid a) (hg : Measurable g) (n : ℕ) :
    Measurable[past hiid n] (record g Xs a n) := by
  exact peak_meas (m := past hiid n) (Y := walk g Xs a) fun k hk =>
    (adapted hiid hg ha.past_meas k).mono ((past hiid).mono hk) le_rfl

theorem Signs.reflected (ha : Signs hiid a) (hg : Measurable g) (b : ℝ) :
    Signs hiid (flip g Xs a b) := by
  refine ⟨fun n => Measurable.ite (measurableSet_lt measurable_const
    (ha.record_past hg n)) (ha.past_meas n).neg (ha.past_meas n), fun n ω => ?_⟩
  unfold Reflection.flip
  rcases ha.values n ω with h | h <;> split <;> simp [h]

theorem Signs.record_bound (ha : Signs hiid a) (b : ℝ) (hb : 0 ≤ b)
    (g : X → ℝ) (n : ℕ) (ω : Ω) :
    let u := walk g Xs a n ω
    let v := walk g Xs (flip g Xs a b) n ω
    (record g Xs a n ω ≤ b → v = u) ∧
    (b < record g Xs a n ω → u + v ∈ Ioc (2*b) (2*b + 2*jumps g Xs n ω)) := by
  induction n with
  | zero => simp [record, peak, walk, hb.not_gt]
  | succ n ih =>
    dsimp only
    have hm : record g Xs a (n+1) ω = max (record g Xs a n ω)
        (walk g Xs a (n+1) ω) := rfl
    have hj : jumps g Xs n ω ≤ jumps g Xs (n+1) ω := le_max_left _ _
    rw [hm, step, step, flip]
    split <;> rename_i h
    · have ht := ih.2 h
      exact ⟨fun hw => (h.not_ge (le_trans (le_max_left _ _) hw)).elim,
        fun _ => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · have he := ih.1 (le_of_not_gt h)
      have h₁ : walk g Xs a n ω ≤ b :=
        (le_peak (fun k => walk g Xs a k ω) le_rfl).trans (le_of_not_gt h)
      have h₂ : a n ω * g (Xs n ω) ≤ jumps g Xs n ω := by
        refine le_trans ?_ (le_peak (fun j => |g (Xs j ω)|) le_rfl)
        rcases ha.values n ω with hv | hv
        · rw [hv,one_mul]; exact le_abs_self _
        · rw [hv,neg_one_mul]; exact neg_le_abs _
      rw [he]
      refine ⟨fun _ => rfl, fun hw => ?_⟩
      have hx := (lt_max_iff.mp hw).resolve_left h
      exact ⟨by linarith, by linarith⟩

end Flip

section Laws
variable {Y : ℕ → Ω → ℝ}

/-- A direct conversion from survival functions. We use half-open
intervals to allow atoms on the approximating laws. -/
theorem of_tails {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {W : Ω' → ℝ} (hm : ∀ n, AEMeasurable (Y n) P)
    (hw : AEMeasurable W Q)
    (h : ∀ r : ℝ, Tendsto (fun n => P.real {ω | r < Y n ω}) atTop
      (𝓝 (Q.real {ω | r < W ω}))) :
    TendstoInDistribution Y atTop W (fun _ => P) Q where
  forall_aemeasurable := hm
  tendsto := by
    have he (r : ℝ) : Tendsto (fun n => (P.map (Y n)).real (Ioi r))
        atTop (𝓝 ((Q.map W).real (Ioi r))) := by
      simp only [measureReal_def, Measure.map_apply_of_aemeasurable (hm _) measurableSet_Ioi,
        Measure.map_apply_of_aemeasurable hw measurableSet_Ioi]
      exact h r
    refine (isPiSystem_Ioc (id : ℝ → ℝ) id).tendsto_probabilityMeasure_of_tendsto_of_mem
      ?_ ?_ ?_
    · rintro _ ⟨a,b,_,rfl⟩
      exact measurableSet_Ioc
    · intro u hu x hx
      obtain ⟨a,b,⟨h₁,h₂⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
      obtain ⟨c,hc,hc'⟩ := exists_between h₂
      exact ⟨Ioc a c, ⟨a,c,h₁.trans hc,rfl⟩, Ioc_mem_nhds h₁ hc,
        fun _ hy => hs ⟨hy.1,hy.2.trans_lt hc'⟩⟩
    · rintro _ ⟨a,b,hab,rfl⟩
      apply NNReal.tendsto_coe.mp
      change Tendsto (fun n => (P.map (Y n)).real (Ioc a b)) atTop
        (𝓝 ((Q.map W).real (Ioc a b)))
      have heq (μ : Measure ℝ) [IsFiniteMeasure μ] :
          μ.real (Ioc a b) = μ.real (Ioi a) - μ.real (Ioi b) := by
        rw [← Ioi_sdiff_Ioi, measureReal_sdiff (Ioi_subset_Ioi (show a ≤ b from hab.le))
          measurableSet_Ioi]
      simp only [heq]
      exact (he a).sub (he b)

theorem gaussian_tail (h : TendstoInDistribution Y atTop id (fun _ => P) (gaussianReal 0 1))
    (r : ℝ) :
    Tendsto (fun n => P.real {ω | r < Y n ω}) atTop (𝓝 ((gaussianReal 0 1).real (Ioi r))) := by
  have hz : ((gaussianReal 0 1).map id) (frontier (Ioi r)) = 0 := by
    rw [Measure.map_id, frontier_Ioi]
    exact gaussianReal_absolutelyContinuous _ one_ne_zero (measure_singleton _)
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Ioi r) hz
  change Tendsto (fun n => (P.map (Y n)) (Ioi r)) atTop
    (𝓝 (((gaussianReal 0 1).map id) (Ioi r))) at ht
  rw [Measure.map_id] at ht
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).congr fun n => ?_
  rw [comp_apply,Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Ioi]
  rfl

theorem abs_tail {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {x | r < |x|} =
      (gaussianReal 0 1).real (Ioi r) + (gaussianReal 0 1).real (Ioi r) := by
  have he : {x : ℝ | r < |x|} = Ioi r ∪ (fun x => -x) ⁻¹' Ioi r := by
    ext x
    simp only [mem_ofPred, mem_union, mem_Ioi, mem_preimage, lt_abs]
  have hd : Disjoint (Ioi r) ((fun x => -x) ⁻¹' Ioi r) :=
    disjoint_left.mpr fun x (h : r < x) (h' : r < -x) => by linarith
  rw [he, measureReal_union hd (measurable_neg measurableSet_Ioi)]
  simp only [measureReal_def, ← Measure.map_apply measurable_neg measurableSet_Ioi,
    gaussianReal_map_neg, neg_zero]

end Laws

/-- Joint tail of the maximum and the endpoint below the barrier.
The threshold and the endpoint may coincide. -/
theorem passage (h : Standard q g) {b : ℕ → ℕ → Ω → ℝ}
    (hb : ∀ n, Signs hiid (b n)) {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ r) :
    Tendsto (fun n : ℕ => P.real {ω | r < (√n)⁻¹ * record g Xs (b n) n ω ∧
      (√n)⁻¹ * walk g Xs (b n) n ω ≤ s}) atTop
      (𝓝 ((gaussianReal 0 1).real (Ioi (2*r - s)))) := by
  let d (n : ℕ) := r * √n
  let c n := flip g Xs (b n) (d n)
  have hc (n) : Signs hiid (c n) := (hb n).reflected h.meas (d n)
  have hc' := signed_clt h hc
  let E (n : ℕ) ω := -2 * (jumps g Xs n ω / √n)
  have hm (n : ℕ) : Measurable (E n) := by
    have hj : Measurable (jumps g Xs n) :=
      peak_meas (Y := fun k ω => |g (Xs k ω)|) fun i _ =>
        (h.meas.comp (hiid.measurePreserving i).measurable).abs
    exact measurable_const.mul (hj.div_const _)
  have he : TendstoInMeasure P E atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) ?_
    filter_upwards [jump_small hiid h] with ω hh
    simpa only [mul_zero, E, jumps] using hh.const_mul (-2)
  have ht : TendstoInDistribution
      (fun n : ℕ => (fun ω => (√n)⁻¹ * walk g Xs (c n) n ω) + E n)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
    simpa only [add_zero] using
      hc'.add_of_tendstoInMeasure_const he (fun n => (hm n).aemeasurable)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (gaussian_tail ht _)
    (gaussian_tail hc' _) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < √(n:ℝ) := by positivity
    refine measureReal_mono fun ω hw => ?_
    have hd : 0 ≤ d n := mul_nonneg hr hp.le
    have hh := (hb n).record_bound _ hd g n ω
    have hj : 0 ≤ jumps g Xs n ω :=
      (abs_nonneg (g (Xs n ω))).trans (le_peak (fun k => |g (Xs k ω)|) le_rfl)
    change 2*r - s < (√n)⁻¹ * walk g Xs (c n) n ω + E n ω at hw
    have hv : (2*r - s) * √n < walk g Xs (c n) n ω - 2*jumps g Xs n ω := by
      dsimp only [E] at hw
      rw [← div_eq_inv_mul] at hw
      field_simp at hw
      linarith
    have ha : d n < record g Xs (b n) n ω := by
      by_contra! hx
      have hl := (le_peak (fun k => walk g Xs (b n) k ω) (le_refl n)).trans hx
      have heq : walk g Xs (c n) n ω = walk g Xs (b n) n ω := hh.1 hx
      unfold d at hl
      linarith [mul_le_mul_of_nonneg_right hs hp.le]
    have hu : walk g Xs (b n) n ω + walk g Xs (c n) n ω ≤
        2 * d n + 2 * jumps g Xs n ω := (hh.2 ha).2
    unfold d at hu
    exact ⟨by rw [← div_eq_inv_mul,lt_div_iff₀ hp]; exact ha,
      by rw [← div_eq_inv_mul,div_le_iff₀ hp]; linarith⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < √(n:ℝ) := by positivity
    refine measureReal_mono fun ω hw => ?_
    have ha : d n < record g Xs (b n) n ω := by
      unfold d
      rw [← lt_div_iff₀ hp,div_eq_inv_mul]
      exact hw.1
    have hk : walk g Xs (b n) n ω ≤ s * √n := by
      rw [← div_le_iff₀ hp, div_eq_inv_mul]; exact hw.2
    have hu : 2 * d n < walk g Xs (b n) n ω + walk g Xs (c n) n ω :=
      ((hb n).record_bound _ (mul_nonneg hr hp.le) g n ω |>.2 ha).1
    unfold d at hu
    change 2*r - s < (√n)⁻¹ * walk g Xs (c n) n ω
    rw [← div_eq_inv_mul,lt_div_iff₀ hp]
    linarith

/-- The half-normal law of the largest gain from predictable signs.
The sign strategy is allowed to change with the sample horizon. -/
theorem record_limit (h : Standard q g) {b : ℕ → ℕ → Ω → ℝ}
    (hb : ∀ n, Signs hiid (b n)) :
    TendstoInDistribution (fun (n : ℕ) ω => (√n)⁻¹ * record g Xs (b n) n ω)
      atTop (fun x : ℝ => |x|) (fun _ => P) (gaussianReal 0 1) := by
  have hm (n) : Measurable (record g Xs (b n) n) :=
    ((hb n).record_past h.meas n).mono ((past hiid).le _) le_rfl
  refine of_tails (fun _ => (measurable_const.mul (hm _)).aemeasurable)
    measurable_id.abs.aemeasurable (fun r => ?_)
  by_cases hr : 0 ≤ r
  · have ht := (gaussian_tail (signed_clt h hb) r).add (passage h hb hr (le_refl r))
    rw [show 2*r-r = r by ring, ← abs_tail hr] at ht
    refine ht.congr fun n => ?_
    let A := {ω | r < (√n)⁻¹ * walk g Xs (b n) n ω}
    let B := {ω | r < (√n)⁻¹ * record g Xs (b n) n ω}
    have hs : A ⊆ B := fun ω ha => lt_of_lt_of_le ha
      (mul_le_mul_of_nonneg_left (le_peak (fun i => walk g Xs (b n) i ω) (le_refl n))
        (by positivity : (0:ℝ) ≤ (√n)⁻¹))
    have hA : MeasurableSet A := measurableSet_lt measurable_const
      (measurable_const.mul ((hb n).measurable h.meas _))
    have he : {ω | r < (√n)⁻¹ * record g Xs (b n) n ω ∧
        (√n)⁻¹ * walk g Xs (b n) n ω ≤ r} = B \ A := by
      ext ω
      simp only [A,B,mem_ofPred,Set.mem_sdiff,not_lt]
    rw [he, measureReal_sdiff hs hA]
    exact add_sub_cancel _ _
  · have h₁ : {x : ℝ | r < |x|} = univ :=
      eq_univ_of_forall fun x => lt_of_lt_of_le (not_le.mp hr) (abs_nonneg x)
    rw [h₁,probReal_univ]
    refine tendsto_const_nhds.congr fun n => ?_
    have hp (ω) : 0 ≤ record g Xs (b n) n ω := by
      simpa only [walk, Finset.range_zero, Finset.sum_empty, record] using
        le_peak (fun i => walk g Xs (b n) i ω) (Nat.zero_le n)
    have he : {ω | r < (√n)⁻¹ * record g Xs (b n) n ω} = univ :=
      eq_univ_of_forall (fun ω => lt_of_lt_of_le (not_le.mp hr)
        (mul_nonneg (by positivity : 0 ≤ (√n)⁻¹) (hp ω)))
    rw [he,probReal_univ]

/-- Cumulative standardized contrast. -/
def total (g : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range n, g (Xs k ω)

/-- Take the side opposite to the current sign, breaking ties to the
positive side. -/
def hedge (g : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : ℝ :=
  if 0 < total g Xs n ω then -1 else 1

/-- Discrete local time in the absolute-value identity. The increments
are twice the distance crossed beyond zero when the leader changes.
From a tie they are counted on the positive side. -/
def localTime (g : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  |total g Xs n ω| + walk g Xs (hedge g Xs) n ω

section
omit [IsProbabilityMeasure P] [IsProbabilityMeasure q]

theorem total_past (hiid : IsIIDSample q Xs P) (h : Measurable g) (k : ℕ) :
    Measurable[past hiid k] (total g Xs k) :=
  Finset.measurable_fun_sum _ fun _ hj => h.comp (observed hiid (Finset.mem_range.mp hj))

theorem hedge_signs (hiid : IsIIDSample q Xs P) (h : Measurable g) :
    Signs hiid (hedge g Xs) := by
  refine ⟨fun n => Measurable.ite (measurableSet_lt measurable_const
    (total_past hiid h n)) measurable_const measurable_const, fun n ω => ?_⟩
  unfold hedge
  split <;> simp

theorem localTime_meas (hiid : IsIIDSample q Xs P) (h : Measurable g) (n : ℕ) :
    Measurable (localTime g Xs n) :=
  ((total_past hiid h n).mono ((past hiid).le n) le_rfl).abs.add
    ((hedge_signs hiid h).measurable h n)

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem localTime_step (g : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    localTime g Xs (n+1) ω - localTime g Xs n ω =
      if 0 < total g Xs n ω then 2 * max 0 (-total g Xs (n+1) ω)
      else 2 * max 0 (total g Xs (n+1) ω) := by
  have hs : total g Xs (n+1) ω = total g Xs n ω + g (Xs n ω) :=
    Finset.sum_range_succ _ _
  rw [localTime, localTime, step]
  conv_lhs => arg 1; arg 2; arg 2; arg 1; rw [hedge]
  split <;> rename_i h
  · rw [abs_of_pos h]
    rcases le_total 0 (total g Xs (n+1) ω) with ht|ht
    · rw [abs_of_nonneg ht, max_eq_left (neg_nonpos.mpr ht)]
      linarith
    · rw [abs_of_nonpos ht, max_eq_right (neg_nonneg.mpr ht)]
      linarith
  · rw [abs_of_nonpos (not_lt.mp h)]
    rcases le_total 0 (total g Xs (n+1) ω) with ht|ht
    · rw [abs_of_nonneg ht, max_eq_right ht]
      linarith
    · rw [abs_of_nonpos ht, max_eq_left ht]
      linarith

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem localTime_bound (g : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    localTime g Xs n ω - record g Xs (hedge g Xs) n ω ∈ Icc 0 (jumps g Xs n ω) := by
  induction n with
  | zero => simp [localTime, total, record, peak, jumps, walk]
  | succ n ih =>
    let H := walk g Xs (hedge g Xs)
    let M := record g Xs (hedge g Xs)
    let L := localTime g Xs
    let S := total g Xs
    have he : M (n+1) ω = max (M n ω) (H (n+1) ω) := rfl
    have h₁ := le_max_left (M n ω) (H (n+1) ω)
    have h₂ := le_max_right (M n ω) (H (n+1) ω)
    have hp : L n ω ≤ L (n+1) ω := by
      apply sub_nonneg.mp
      rw [localTime_step]
      split <;> exact mul_nonneg (by norm_num) (le_max_left _ _)
    have hd : L (n+1) ω = |S (n+1) ω| + H (n+1) ω := rfl
    have hj : jumps g Xs n ω ≤ jumps g Xs (n+1) ω := le_max_left _ _
    change L (n+1) ω - M (n+1) ω ∈ _
    rw [he]
    refine ⟨sub_nonneg.mpr (max_le ((sub_nonneg.mp ih.1).trans hp)
      (le_add_of_nonneg_left (abs_nonneg _))), ?_⟩
    by_cases hh : L (n+1) ω = L n ω
    · rw [hh]
      exact (sub_le_sub_left h₁ _).trans (ih.2.trans hj)
    have hx : S (n+1) ω = S n ω + g (Xs n ω) := Finset.sum_range_succ _ _
    have hf : |S (n+1) ω| ≤ |g (Xs n ω)| := by
      have ht : L (n+1) ω - L n ω ≠ 0 := sub_ne_zero.mpr hh
      unfold L at ht
      rw [localTime_step] at ht
      split at ht <;> rename_i h
      · have hw : S (n+1) ω ≤ 0 := le_of_not_gt fun hu => ht (by
          rw [max_eq_left (neg_nonpos.mpr hu.le),mul_zero])
        rw [abs_of_nonpos hw]
        change 0 < S n ω at h
        linarith [neg_le_abs (g (Xs n ω))]
      · have hw : 0 ≤ S (n+1) ω := le_of_not_gt fun hu => ht (by
          rw [max_eq_left hu.le,mul_zero])
        rw [abs_of_nonneg hw]
        change ¬ 0 < S n ω at h
        linarith [le_abs_self (g (Xs n ω))]
    rw [hd]
    refine (sub_le_sub_left h₂ _).trans ?_
    rw [add_sub_cancel_right]
    exact hf.trans ((le_peak (fun i => |g (Xs i ω)|) (le_refl n)).trans hj)

end

/-- Lévy's half-normal law at discrete crossing times. -/
theorem localTime_limit (hiid : IsIIDSample q Xs P) (h : Standard q g) :
    TendstoInDistribution (fun (n : ℕ) ω => (√n)⁻¹ * localTime g Xs n ω)
      atTop (fun x : ℝ => |x|) (fun _ => P) (gaussianReal 0 1) := by
  have ha := hedge_signs hiid h.meas
  let M := record g Xs (hedge g Xs)
  let Δ (n : ℕ) ω := (√n)⁻¹ * (localTime g Xs n ω - M n ω)
  have hm (n) : Measurable (Δ n) := measurable_const.mul ((localTime_meas hiid h.meas n).sub
    ((ha.record_past h.meas n).mono ((past hiid).le _) le_rfl))
  have hd : TendstoInMeasure P Δ atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun i => (hm i).aestronglyMeasurable) ?_
    filter_upwards [jump_small hiid h] with ω hw
    refine squeeze_zero (fun n => mul_nonneg (by positivity)
      (localTime_bound g Xs n ω).1) ?_ hw
    intro n
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (localTime_bound g Xs n ω).2 (by positivity)
  have ht := (record_limit h (fun _ => ha)).add_of_tendstoInMeasure_const hd
    (fun n => (hm n).aemeasurable)
  refine ht.congr (fun n => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun x => add_zero _)
  simp only [Pi.add_apply,Δ,M,mul_sub]
  ring

end Rati.SLT.Phase.Sequential.Reflection
