/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Panels
import RatiSLT.Phase.Detection

/-!
# Selection for arbitrary bounded inverse temperatures

A version of the stochastic free energy expansion simultaneously in
all inverse temperatures β above a fixed effective size nβ. The error
is bounded by a deterministic constant plus β times a tight random
variable. In particular random bounded temperatures are allowed.

For deterministic schedules, the resulting comparison with a Gaussian
reference contrast gives necessary and sufficient conditions. The same
formulas handle arbitrary log prior offsets, including time-varying
weights that put competing basins on different sides of a transition.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Set Real SingularLearningTheory

variable {I X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} (B : Basin q)

theorem population_antitone : Antitone B.population := by
  intro s t h
  have hi := B.integral_exp B.standing.conditionI.continuousOn_K
  simp only [population, SingularLearningTheory.laplaceIntegral, mul_one]
  refine integral_mono_ae (hi t) (hi s) ?_
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet] with w hw
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h
    (B.standing.rfv.excessLoss_nonneg w hw)))) (B.prior.nonneg hw)

private theorem population_bounds {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    ∃ a > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ t in atTop,
      a ≤ B.population (t * u) / laplaceScale B.lam B.m t ∧
      B.population (t * l) / laplaceScale B.lam B.m t ≤ c := by
  have hp (z : ℝ) (hz : 0 < z) := mul_pos B.amplitude_pos (rpow_pos_of_pos hz (-B.lam))
  refine ⟨_, half_pos (hp u hu), _, add_pos (hp l hl) one_pos, ?_⟩
  exact ((B.population_scaled tendsto_id tendsto_const_nhds hu).eventually_const_le
    (half_lt_self (hp u hu))).and
    ((B.population_scaled tendsto_id tendsto_const_nhds hl).eventually_le_const (lt_add_one _))

omit [MeasurableSpace Ω] in
/-- Normalize at any large scale t comparable to nβ. This includes
both t = n and t = nβ, with simultaneous control of all temperatures. -/
theorem deviation_error_scaled {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    ∃ C T : ℝ, ∀ (x : ℕ × Ω) (β D t : ℝ), B.Valid Xs x → B.Deviation Xs x D →
      0 ≤ D → 0 < β → T ≤ t → t * l ≤ x.1 * β → x.1 * β ≤ t * u →
      |B.energy β Xs x - B.approximation β t Xs x| ≤ C + D * β / 2 := by
  obtain ⟨a, ha, c, hc, he⟩ := B.population_bounds (half_pos hl)
    (mul_pos hu (by norm_num : (0:ℝ) < 1 + 1 / 2))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop 1))
  refine ⟨max (-log a) (log c), T, fun x β D t hv hd hp hb ht h₁ h₂ => ?_⟩
  obtain ⟨⟨hL, hU⟩, hs⟩ := hT _ ht
  have hy := laplaceScale_pos (lam := B.lam) (theta := B.m) hs
  have hz := B.partition_bounds_with_slack (z := D * β / 2) hv hd hp hb
    (by norm_num : (0 : ℝ) < 1 / 2) (by apply le_of_eq; ring)
  have hlo := (mul_le_mul_of_nonneg_left (((le_div_iff₀ hy).mp hL).trans
    (B.population_antitone (show x.1 * β * (1 + 1 / 2) ≤ t * (u * (1 + 1 / 2))
      by linarith))) (exp_pos _).le).trans hz.1
  have hup := hz.2.trans (mul_le_mul_of_nonneg_left ((B.population_antitone
    (show t * (l / 2) ≤ x.1 * β * (1 - 1 / 2) by linarith)).trans ((div_le_iff₀ hy).mp hU))
    (exp_pos _).le)
  have hr := mul_pos (exp_pos (-(D * β / 2))) (mul_pos ha hy)
  have ht' := hr.trans_le hlo
  have h₁ := log_le_log hr hlo
  have h₂ := log_le_log ht' hup
  rw [log_mul (exp_pos _).ne' (mul_pos ha hy).ne',log_exp,log_mul ha.ne' hy.ne'] at h₁
  rw [log_mul (exp_pos _).ne' (mul_pos hc hy).ne',log_exp,log_mul hc.ne' hy.ne'] at h₂
  rw [energy,freeEnergy_eq_add_neg_log_normalizedEvidence B.standing.compact.measurableSet
    hv.pos B.standing.mem _ _ ht',approximation,fit,abs_le]
  unfold relative at h₁ h₂
  constructor <;> linarith [le_max_left (-log a) (log c),le_max_right (-log a) (log c)]

omit [MeasurableSpace Ω] in
/-- The error at the effective sample size nβ. -/
theorem deviation_error_bound :
    ∃ C T : ℝ, ∀ (x : ℕ × Ω) (β D : ℝ), B.Valid Xs x → B.Deviation Xs x D →
      0 ≤ D → 0 < β → T ≤ x.1 * β →
      |B.energy β Xs x - B.approximation β (x.1 * β) Xs x| ≤ C + D * β / 2 := by
  obtain ⟨C, T, h⟩ := B.deviation_error_scaled (Xs := Xs) one_pos one_pos
  exact ⟨C, T, fun x β D hv hd hp hb ht => h x β D _ hv hd hp hb ht
    (mul_one _).le (mul_one _).symm.le⟩

/-- One tight random envelope per date, shared by the entire continuum
of inverse temperatures. Works for arbitrary observation spaces. -/
theorem joint_error (hiid : IsIIDSample q Xs P) :
    ∃ (C T : ℝ) (D : ℕ × Ω → ℝ), Tight P D ∧ (∀ x, 0 ≤ D x) ∧
      ∀ᵐ ω ∂P, ∀ (n : ℕ), 0 < n → ∀ β : ℝ, 0 < β → T ≤ n * β →
        |B.energy β Xs (n, ω) - B.approximation β (n * β) Xs (n, ω)| ≤
          C + D (n, ω) * β / 2 := by
  obtain ⟨D,hD,hp,hd⟩ := B.deviation_tight hiid
  obtain ⟨C,T,he⟩ := B.deviation_error_bound (Xs := Xs)
  refine ⟨C,T,D,hD,hp,?_⟩
  filter_upwards [B.ae_valid hiid,hd] with ω hv hw n hn β hb ht
  exact he _ _ _ (hv n) (hw n hn) (hp _) hb ht

/-- Even a temperature selected after seeing the sample is allowed
in the tight expansion. It need only be bounded in probability. -/
theorem adaptive_error (hiid : IsIIDSample q Xs P) {u : ℕ × Ω → ℝ}
    (hu : Tight P u) (ht : Tendsto (fun x => x.1 * u x) (inProbability P) atTop) :
    Tight P (fun x => B.energy (u x) Xs x - B.approximation (u x) (x.1 * u x) Xs x) := by
  obtain ⟨C,T,D,hD,_,he⟩ := B.joint_error hiid
  have hc : Tight P (fun _ => C) := Tight.bounded (K := |C|) (Eventually.of_forall fun _ => le_rfl)
  refine (hc.add ((hD.mul hu).div_const (by norm_num : (0 : ℝ) < 2))).dominate ?_
  have ha : ∀ᶠ x in inProbability P, ∀ β : ℝ, 0 < β → T ≤ x.1 * β →
      |B.energy β Xs x - B.approximation β (x.1 * β) Xs x| ≤ C + D x * β / 2 := by
    refine eventually_of_ae ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact he.mono fun _ h => h n hn
  filter_upwards [ha,ht.eventually_ge_atTop T,ht.eventually_gt_atTop 0] with x hx hn hpos
  have hb := pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
  exact hx _ hb hn

variable {b : ℕ → ℝ}

/-- A deterministic temperature need not have a limit. A perturbation
is allowed from any source, even dependent on the empirical evidence. -/
theorem tracks_energy (hiid : IsIIDSample q Xs P)
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    {V : ℕ × Ω → ℝ} (hv : Tight P V) :
    B.TracksEnergy P Xs b (fun x => B.energy (b x.1) Xs x + V x) := by
  obtain ⟨K,hK⟩ := hb.eventually_le
  have hu : Tight P (fun x => b x.1) := by
    refine Tight.bounded (K := K) ?_
    suffices he : ∀ᶠ n in atTop, |b n| ≤ K from horizon.eventually he
    filter_upwards [hK,ht.eventually_gt_atTop 0] with n hn hp
    rwa [abs_of_pos (pos_of_mul_pos_right hp (Nat.cast_nonneg _))]
  exact ((B.adaptive_error hiid hu (ht.comp horizon)).add hv).congr
    (Eventually.of_forall fun x => by ring)

variable [Fintype I] [Nonempty I] (D : I → Basin q)

/-- Select a single component with probability tending to one, with
any deterministic sequence of prior offsets. A smaller multiplicity
can win only when the budget overcomes the log log penalty and the
possible reference noise simultaneously. -/
theorem schedule_selection (hiid : IsIIDSample q Xs P) (i : I)
    (h : ∀ j, Integrable (D j).reference q) (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q)
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    (v : ℕ → I → ℝ) :
    Tendsto (fun x => posterior (energies D (b x.1) Xs x + v x.1) i)
        (inProbability P) (𝓝 1) ↔
      ∀ j, j ≠ i → Tendsto ((D j).margin (D i) b (fun n => v n j - v n i)) atTop atTop := by
  apply select_iff D hiid i h h₂ ht v
  intro j
  simpa only [energies,add_zero] using (D j).tracks_energy hiid hb ht
    (V := fun _ => 0) (Tight.of_tendsto_zero tendsto_const_nhds)

/-- A version for positive fixed prior weights, normalized *after*
pooling the actual local evidence integrals. -/
theorem share_amplification (hiid : IsIIDSample q Xs P) (i : I)
    (h : ∀ j, Integrable (D j).reference q) (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q)
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    {v : I → ℝ} (hv : ∀ j, 0 < v j)
    {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, 0 < N n) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun x => N x.1 * (share D i v Xs x.2 b x.1) ^ k) (inProbability P) atTop ↔
      ∀ j, Tendsto ((D j).margin (D i) b (fun n => log (N n) / k)) atTop atTop := by
  let F (x : ℕ × Ω) := energies D (b x.1) Xs x + fun j => -log (v j)
  have hf (j) : (D j).TracksEnergy P Xs b (fun x => F x j) :=
    (D j).tracks_energy hiid hb ht (V := fun _ => -log (v j))
      (Tight.bounded (K := |-log (v j)|) (Eventually.of_forall fun _ => le_rfl))
  rw [← amplify_iff D hiid i h h₂ ht hf hN hk]
  refine tendsto_congr' (eventually_of_ae (Eventually.of_forall fun n => ?_))
  filter_upwards [ae_share D hiid] with ω hω
  simp only [hω v hv b n i,F]

open Rati.Learning Panel

variable {Y : Type*} [Fintype Y] {N : ℕ → ℕ} {v : I → ℝ}

/-- The exact posterior share as a hidden source of signal strength.
No clipping or choice of a version of a conditional law. -/
def shareGate (i : I) (hiid : IsIIDSample q Xs P) (hv : ∀ j, 0 < v j) (b : ℕ → ℝ) :
    Gate P where
  prob x := share D i v Xs x.2 b x.1
  mem x := share_mem D hv i Xs x.2 b x.1
  measurable n := by
    have hb (n : ℕ) : AEMeasurable (fun _ : Ω => b n) P := aemeasurable_const
    have h (E : I → Basin q) := measurable_pool E v hiid (b := fun x => b x.1) hb n
    have he := measurable_pool (fun _ : Unit => D i) (fun _ => v i) hiid
      (b := fun x => b x.1) hb n
    simp only [pooledEvidence,Fintype.sum_unique] at he
    exact he.div (h D)

/-- Exact test against the background for a component of any finite
mixture. The training sample is hidden and only the panel is observed.
No assumption on the limiting winning reference or its uniqueness. -/
theorem detect_iff (hiid : IsIIDSample q Xs P) (i : I)
    (h : ∀ j, Integrable (D j).reference q) (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q)
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : Tendsto (fun n : ℕ => n * b n) atTop atTop)
    (hv : ∀ j, 0 < v j) (hN : Tendsto N atTop atTop) (ν p : ProbDist Y ℝ) :
    let G := shareGate D i hiid hv b
    Separates (G.report ν p) (G.report ν ν) N ↔
      p ≠ ν ∧ ∀ j, Tendsto ((D j).margin (D i) b
        (fun n => log (N n) / Gate.order ν p ν)) atTop atTop := by
  exact (Gate.background_iff ν p _ hN).trans (and_congr_right' (share_amplification D hiid i h h₂
    hb ht hv (hN.eventually_gt_atTop 0) (Gate.order_pos ν p ν)))

/-- The noise scale dominates the log of the effective sample size.
This includes every fixed positive temperature and temperatures
decaying more slowly than log n / √n. -/
structure AboveLog (b : ℕ → ℝ) : Prop where
  scale : Tendsto (fun n : ℕ => n * b n) atTop atTop
  noise : Tendsto (fun n : ℕ => b n * √n) atTop atTop
  small : Tendsto (fun n : ℕ => log (n * b n) / (b n * √n)) atTop (𝓝 0)

theorem AboveLog.fixed {β : ℝ} (hp : 0 < β) : AboveLog (fun _ => β) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := tendsto_sqrt_atTop.comp ht
  refine ⟨ht.atTop_mul_const hp,hs.const_mul_atTop hp,?_⟩
  have hu := (log_div_sqrt.add ((tendsto_const_nhds (x := log β)).div_atTop hs)).div_const β
  simp only [add_zero,zero_div,Function.comp_def] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [log_mul (by positivity) hp.ne',← add_div,div_div,mul_comm _ β]

omit [IsProbabilityMeasure q] in
theorem AboveLog.penalty (h : AboveLog b) :
    Tendsto (fun n : ℕ => ((B.profile 1).realScore (n * b n) - B.loss * (n * b n)) /
      (b n * √n)) atTop (𝓝 0) := by
  have hl := Profile.log_div.comp (tendsto_log_atTop.comp h.scale)
  have ht := (h.small.const_mul B.lam).sub ((hl.mul h.small).const_mul ((B.m : ℝ) - 1))
  simp only [mul_zero,sub_zero,Function.comp_def] at ht
  refine ht.congr' ?_
  filter_upwards [h.scale.eventually_gt_atTop 1] with n hn
  rw [div_mul_div_cancel₀ (log_pos hn).ne']
  unfold profile Profile.basin Profile.realScore
  dsimp
  ring

variable (C : Basin q)

omit [IsProbabilityMeasure q] in
/-- At a competing minimum with a distinct reference, a budget of
order β√n cannot buy reliable detection even if the component has
the most favorable learning coefficient. -/
theorem AboveLog.tie (h : AboveLog b) (he : B.loss = C.loss)
    (hv : Var[B.contrast C; q] ≠ 0) (d : ℕ → ℝ) :
    Tendsto (B.margin C b d) atTop atTop ↔
      Tendsto (fun n : ℕ => d n / (b n * √n)) atTop atTop := by
  have ht := (h.penalty B).sub (h.penalty C)
  have hu := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h.noise).add_const 1
  rw [zero_add] at hu
  unfold margin uncertainty
  simp only [ite_eq_right hv,he] at ht ⊢
  constructor
  · intro hh
    refine ((hh.atTop_mul_pos one_pos hu).atTop_add ht.neg).congr' ?_
    filter_upwards [h.noise.eventually_gt_atTop 0] with n hn
    generalize b n * √n = z at hn ⊢
    field_simp
    ring
  intro hh
  refine ((hh.atTop_add ht).atTop_mul_pos (inv_pos.mpr one_pos)
    (hu.inv₀ one_ne_zero)).congr' ?_
  filter_upwards [h.noise.eventually_gt_atTop 0] with n hn
  generalize b n * √n = z at hn ⊢
  field_simp
  ring


omit [IsProbabilityMeasure q] in
theorem AboveLog.sufficient (h : AboveLog b) (he : C.loss ≤ B.loss)
    {d : ℕ → ℝ} (hd : Tendsto (fun n : ℕ => d n / (b n * √n)) atTop atTop) :
    Tendsto (B.margin C b d) atTop atTop := by
  have ht := (h.penalty B).sub (h.penalty C)
  have hu := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h.noise).add_const 1
  rw [zero_add] at hu
  have hs := (hd.atTop_add ht).atTop_mul_pos (inv_pos.mpr one_pos) (hu.inv₀ one_ne_zero)
  have ha : Tendsto (fun n : ℕ => (d n + (B.profile 1).realScore (n * b n) -
      (C.profile 1).realScore (n * b n) - (B.loss - C.loss) * (n * b n)) /
      (1 + b n * √n)) atTop atTop := by
    refine hs.congr' ?_
    filter_upwards [h.noise.eventually_gt_atTop 0] with n hn
    generalize b n * √n = z at hn ⊢
    field_simp
    ring
  refine tendsto_atTop_mono' atTop ?_ ha
  filter_upwards [ha.eventually_ge_atTop 0,h.noise.eventually_gt_atTop 0,
    h.scale.eventually_gt_atTop 0] with n hn hp hs'
  have hc := mul_nonneg (sub_nonneg.mpr he) hs'.le
  have hk : 0 < 1 + b n * √n := by linarith
  unfold margin uncertainty
  have hl := div_le_div_of_nonneg_right (sub_le_self
    (d n + (B.profile 1).realScore (n * b n) - (C.profile 1).realScore (n * b n)) hc) hk.le
  split
  · rw [div_one]
    exact hl.trans (div_le_self (by simpa using (le_div_iff₀ hk).mp (hn.trans hl))
      (le_add_of_nonneg_right hp.le))
  exact hl

/-- A component minimizing population loss faces at least one distinct
tied reference. Then *every* nontrivial test against the background
has the same sharp width boundary. This applies also to components
which have no chance of leading at a typical large date. -/
theorem detect_above_log (hiid : IsIIDSample q Xs P) (i : I)
    (h : ∀ j, Integrable (D j).reference q) (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q)
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : AboveLog b)
    (hi : ∀ j, (D i).loss ≤ (D j).loss)
    (hj : ∃ j, (D j).loss = (D i).loss ∧ Var[(D j).contrast (D i); q] ≠ 0)
    (hv : ∀ j, 0 < v j) (hN : Tendsto N atTop atTop) (ν p : ProbDist Y ℝ) :
    let G := shareGate D i hiid hv b
    Separates (G.report ν p) (G.report ν ν) N ↔
      p ≠ ν ∧ Tendsto (fun n : ℕ => log (N n) / (b n * √n)) atTop atTop := by
  refine (detect_iff D hiid i h h₂ hb ht.scale hv hN ν p).trans (and_congr_right' ?_)
  let k : ℝ := Gate.order ν p ν
  have hk : 0 < k := Nat.cast_pos.mpr (Gate.order_pos _ _ _)
  constructor
  · intro ha
    obtain ⟨j,he,hn⟩ := hj
    have hu := (ht.tie (D j) (D i) he hn _).mp (ha j)
    refine (hu.atTop_mul_const hk).congr fun n => ?_
    change log (N n) / k / _ * k = _
    rw [div_right_comm,div_mul_cancel₀ _ hk.ne']
  intro ha j
  apply ht.sufficient (D j) (D i) (hi j)
  exact (ha.atTop_div_const hk).congr fun n => div_right_comm _ _ _

end Rati.SLT.Phase.Basin
