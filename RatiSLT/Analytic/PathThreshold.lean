/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Recrossing

/-!
# The two fixed-prior thresholds for recurrent selection failures

With Rₙ = √(2n log log n), the inverse temperature is c log n / Rₙ
for an RLCT comparison and c log log n / Rₙ for a multiplicity
comparison. The extensive term eliminates all higher-loss labels.
The second schedule eliminates higher learning coefficients as well.

The effective sample size is nβ, so the critical RLCT margin is half
the learning-coefficient gap. No factor of two enters the multiplicity
margin. Equality is included in the regime with recurrent reversals.
-/

noncomputable section

namespace Rati.SLT.Phase.Stream.LIL

open Real Filter Topology Function

theorem Slow.logarithm {u : ℕ → ℝ} (h : Slow u) (ht : Tendsto u atTop atTop) :
    Slow (fun n => log (u n)) := by
  have he := ((show Tendsto _ _ _ from h).div_atTop ht).add_const 1
  rw [zero_add] at he
  have hh := he.log one_ne_zero
  rw [log_one] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0,
    (tendsto_add_atTop_nat 1).eventually (ht.eventually_gt_atTop 0)] with n hn hn'
  rw [sub_div, div_self hn.ne', sub_add_cancel, log_div hn'.ne' hn.ne']

/-- Which term in the Watanabe expansion breaks the deterministic tie? -/
inductive Penalty where
  | rlct
  | multiplicity

end Rati.SLT.Phase.Stream.LIL

namespace Rati.SLT.Phase.Stream.LIL.Penalty

open MeasureTheory ProbabilityTheory Real Filter Topology Function Set SingularLearningTheory

variable (k : Penalty) {c : ℝ}

def size : Penalty → ℕ → ℝ
  | .rlct => fun n => log n
  | .multiplicity => time

def temperature (c : ℝ) (n : ℕ) := c * k.size n / radius n

def logSize (c : ℝ) (n : ℕ) := log (n * k.temperature c n)

theorem size_top : Tendsto k.size atTop atTop := by
  cases k
  · exact Profile.log_top
  exact time_top

theorem size_slow : Slow k.size := by
  cases k
  · exact slow_log
  exact slow_time

theorem exact_size (c : ℝ) :
    ∀ᶠ n in atTop, k.temperature c n * radius n = c * k.size n := by
  filter_upwards [eventually_gt_atTop 0, time_top.eventually_gt_atTop 0] with n hn ht
  exact div_mul_cancel₀ _ (radius_pos hn ht).ne'

theorem moderate (hc : 0 < c) : Moderate (k.temperature c) := by
  have h : ∀ᶠ n in atTop, time n ≤ k.size n ∧ k.size n ≤ log n := by
    filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
    have ht : time n ≤ log n := (log_le_sub_one_of_pos hn).trans (by linarith)
    cases k
    · exact ⟨ht, le_rfl⟩
    exact ⟨le_rfl, ht⟩
  refine ⟨⟨c,hc,?_⟩, ⟨c,hc,?_⟩, (k.size_slow.scale c).congr
    ((k.exact_size c).mono fun _ h => h.symm)⟩
  · filter_upwards [h, k.exact_size c] with n hn he
    rw [he]
    exact mul_le_mul_of_nonneg_left hn.1 hc.le
  filter_upwards [h, k.exact_size c] with n hn he
  rw [he]
  exact mul_le_mul_of_nonneg_left hn.2 hc.le

variable (hc : 0 < c)
include hc

theorem logSize_eq : ∀ᶠ n in atTop, k.logSize c n =
    (1/2) * log n + log (k.size n) + (log c - log 2 / 2) - (1/2) * log (time n) := by
  filter_upwards [eventually_gt_atTop 0, time_top.eventually_gt_atTop 0,
    k.size_top.eventually_gt_atTop 0] with n hn ht hs
  have hr := radius_pos hn ht
  have hp : 0 < (n:ℝ) := by positivity
  rw [logSize, temperature, log_mul hp.ne' (by positivity),
    log_div (by positivity) hr.ne', log_mul hc.ne' hs.ne', radius, log_sqrt (by positivity),
    log_mul (by positivity) hp.ne', log_mul two_ne_zero ht.ne']
  ring

theorem logSize_slow : Slow (k.logSize c) := by
  have h₁ := k.size_slow.logarithm k.size_top
  have h₂ := slow_time.logarithm time_top
  have h₃ : Slow (fun _ => log c - log 2 / 2) := Slow.of_limit tendsto_const_nhds
  exact ((((slow_log.scale (1/2)).add h₁).add h₃).sub (h₂.scale (1/2))).congr
    ((k.logSize_eq hc).mono fun _ h => h.symm)

theorem logSize_top : Tendsto (k.logSize c) atTop atTop :=
  tendsto_log_atTop.comp (k.moderate hc).effective

omit hc in
private theorem size_limit : Tendsto (fun n => log (k.size n) / time n) atTop
    (𝓝 (match k with | .rlct => (1:ℝ) | .multiplicity => 0)) := by
  cases k with
  | rlct =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [time_top.eventually_gt_atTop 0] with n hn
    exact (div_self hn.ne').symm
  | multiplicity => exact Profile.log_div.comp time_top

private theorem scaled_error :
    Tendsto (fun n => (k.logSize c n - (1/2) * log n) / time n) atTop
      (𝓝 (match k with | .rlct => (1:ℝ) | .multiplicity => 0)) := by
  have ht := (k.size_limit.add
    ((tendsto_const_nhds (x := log c - log 2 / 2)).div_atTop time_top)).sub
    ((Profile.log_div.comp time_top).const_mul (1/2))
  rw [mul_zero, sub_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [k.logSize_eq hc] with n hn
  rw [hn, comp_apply]
  ring

theorem logSize_ratio :
    Tendsto (fun n => k.logSize c n / log n) atTop (𝓝 (1/2)) := by
  have h := ((k.scaled_error hc).mul Profile.logLog_div_log).add_const (1/2)
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [time_top.eventually_gt_atTop 0, Profile.log_top.eventually_gt_atTop 0]
    with n ht hn
  change _ * (time n / log n) + _ = _
  field_simp
  ring

theorem logLog_limit :
    Tendsto (fun n => log (k.logSize c n) - time n) atTop (𝓝 (log (1/2))) := by
  refine ((k.logSize_ratio hc).log (by norm_num)).congr' ?_
  filter_upwards [(k.logSize_top hc).eventually_gt_atTop 0,
    Profile.log_top.eventually_gt_atTop 0] with n hn hl
  exact log_div hn.ne' hl.ne'

omit hc in
theorem time_sq_small :
    Tendsto (fun n : ℕ => time n ^ 2 / log n) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  exact ht.comp Profile.log_top

variable {X Ω I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (B C : Basin q) {v : ℕ → ℝ} {r : ℝ}

/-- Equal mean reference loss. The finer comparison also requires
an equal learning coefficient. -/
def peer : Prop := B.meanContrast C = 0 ∧ (k = .multiplicity → B.lam = C.lam)

/-- The deterministic advantage of C over B on the indicated scale. -/
def advantage : ℝ :=
  match k with
  | .rlct => (B.lam - C.lam) / 2
  | .multiplicity => (C.m:ℝ) - B.m

/-- C is ahead by a term of higher order. -/
def separated : Prop := B.meanContrast C < 0 ∨
  (B.meanContrast C = 0 ∧ k = .multiplicity ∧ C.lam < B.lam)

/-- C wins before or at this penalty. -/
def favors : Prop := k.separated B C ∨ (k.peer B C ∧ 0 < k.advantage B C)

omit hc [IsProbabilityMeasure q] in
theorem favors_rlct :
    rlct.favors B C ↔ B.meanContrast C < 0 ∨
      (B.meanContrast C = 0 ∧ C.lam < B.lam) := by
  simp [favors, separated, peer, advantage, div_pos_iff_of_pos_right, sub_pos]

omit hc [IsProbabilityMeasure q] in
theorem favors_multiplicity :
    multiplicity.favors B C ↔ B.meanContrast C < 0 ∨ (B.meanContrast C = 0 ∧
      (C.lam < B.lam ∨ (B.lam = C.lam ∧ B.m < C.m))) := by
  simp only [favors, separated, peer, advantage, true_implies, true_and, sub_pos, Nat.cast_lt]
  tauto

omit hc [IsProbabilityMeasure q] in
theorem peer_self : k.peer C C := by simp [peer, Basin.meanContrast, Basin.contrast]

omit hc [IsProbabilityMeasure q] in
theorem separated_not_peer (h : k.separated B C) : ¬ k.peer B C := by
  rintro ⟨h₀, h₁⟩
  rcases h with he|⟨_, hk, hl⟩
  · exact he.ne h₀
  exact hl.ne' (h₁ hk)

variable (hv : Tendsto v atTop (𝓝 r))
include hv

omit hc in
private theorem correction :
    Tendsto (fun n => v n + log C.amplitude - log B.amplitude) atTop
      (𝓝 (r + log C.amplitude - log B.amplitude)) :=
  (hv.add_const _).sub_const _

omit [IsProbabilityMeasure q] in
theorem linear_slow {g : ℕ → ℝ} (d e : ℝ)
    (he : ∀ᶠ n in atTop, g n = d * k.logSize c n + e * log (k.logSize c n) + v n) :
    Slow g := by
  have hl := k.logSize_slow hc
  have hu := (hl.scale d).add ((hl.logarithm (k.logSize_top hc)).scale e)
  exact (hu.add (Slow.of_limit hv)).congr (he.mono fun _ h => h.symm)

omit [IsProbabilityMeasure q] in
/-- Linear combinations of the two effective clocks with a converging
offset. At the multiplicity scale the primary coefficient must vanish. -/
theorem linear_drift {g : ℕ → ℝ} (d e : ℝ)
    (heq : ∀ᶠ n in atTop, g n = d * k.logSize c n + e * log (k.logSize c n) + v n)
    (hd : k = .multiplicity → d = 0) :
    Drift (k.temperature c) g ((match k with | .rlct => d / 2 | .multiplicity => e) / c) := by
  have hs := k.linear_slow hc hv d e heq
  have he := k.exact_size c
  have hl := k.logLog_limit hc
  cases k with
  | rlct =>
    have h₀ := ((rlct.scaled_error hc).mul time_sq_small).const_mul d
    have h₁ := ((hl.mul Profile.logLog_div_log).add time_sq_small).const_mul e
    have hu := ((h₀.add h₁).add (hv.mul Profile.logLog_div_log)).div_const c
    simp only [mul_zero, add_zero, zero_div] at hu
    refine Drift.of_limit (hu.congr' ?_) hs
    filter_upwards [heq, he, Profile.log_top.eventually_gt_atTop 0,
      time_top.eventually_gt_atTop 0] with n hn hx hn' hp
    rw [hn,hx]
    simp only [size,time]
    unfold time at hp
    field_simp
    ring
  | multiplicity =>
    have hu := ((hl.const_mul e).add hv).div_const c
    refine Drift.of_limit (hu.congr' ?_) hs
    filter_upwards [heq, he, time_top.eventually_gt_atTop 0] with n hn hx hp
    rw [hn,hd rfl,hx,size]
    field_simp
    ring

omit hv in
private theorem centered (h : B.meanContrast C = 0) (v : ℕ → ℝ) :
    ∀ᶠ n in atTop, B.pairCenter C (k.temperature c) v n =
      (B.lam - C.lam) * k.logSize c n + ((C.m:ℝ) - B.m) * log (k.logSize c n) +
        (v n + log C.amplitude - log B.amplitude) := by
  filter_upwards [(k.moderate hc).effective.eventually_gt_atTop 1] with n hn
  rw [B.pairCenter_eq C _ _ hn, h, mul_zero, zero_add]
  rfl

theorem center_slow (h : B.meanContrast C = 0) :
    Slow (B.pairCenter C (k.temperature c) v) :=
  k.linear_slow hc (correction B C hv) _ _ (k.centered hc B C h v)

/-- Both schedules give the precise accuracy needed for equality.
Convergent log prior ratios may have arbitrary limits. -/
theorem drift (h : k.peer B C) :
    Drift (k.temperature c) (B.pairCenter C (k.temperature c) v) (k.advantage B C / c) := by
  have he := k.linear_drift hc (correction B C hv) _ _ (k.centered hc B C h.1 v)
    (fun hk => sub_eq_zero.mpr (h.2 hk))
  cases k <;> exact he

theorem loss_separation (h : B.meanContrast C < 0) :
    Tendsto (fun n => B.pairCenter C (k.temperature c) v n / (k.temperature c n * radius n))
      atTop atTop := by
  have ht := (k.moderate hc).effective
  have hu := (((Profile.realPenalty_div (B.lam - C.lam) ((B.m:ℝ) - C.m)).comp ht).add
    ((correction B C hv).div_atTop ht)).const_add (-B.meanContrast C)
  rw [add_zero, add_zero] at hu
  have hr : Tendsto (fun n => (rate n)⁻¹) atTop atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨rate_zero, ?_⟩
    filter_upwards [eventually_gt_atTop 0, time_top.eventually_gt_atTop 0] with n hn hp
    exact div_pos (radius_pos hn hp) (Nat.cast_pos.mpr hn)
  refine (hr.atTop_mul_pos (neg_pos.mpr h) hu).congr' ?_
  filter_upwards [ht.eventually_gt_atTop 1, (k.moderate hc).positive,
    time_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hb hp hn'
  have hr := radius_pos hn' hp
  rw [B.pairCenter_eq C _ _ hn, rate, comp_apply]
  field_simp
  ring

theorem rlct_separation (hl : B.meanContrast C = 0) (h : C.lam < B.lam) :
    Tendsto (fun n => B.pairCenter C (multiplicity.temperature c) v n /
      (multiplicity.temperature c n * radius n)) atTop atTop := by
  have hr : Tendsto (fun n : ℕ => (time n / log n)⁻¹) atTop atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨Profile.logLog_div_log, ?_⟩
    filter_upwards [time_top.eventually_gt_atTop 0,
      Profile.log_top.eventually_gt_atTop 0] with n ht hn
    exact div_pos ht hn
  have he := (hr.atTop_mul_pos (show (0:ℝ) < 1/2 by norm_num)
    (multiplicity.logSize_ratio hc)).const_mul_atTop (sub_pos.mpr h)
  have hm := (multiplicity.logLog_limit hc).div_atTop time_top
  have hv' := (correction B C hv).div_atTop time_top
  have ht :=
    (he.atTop_add (((hm.add_const 1).const_mul ((C.m:ℝ) - B.m)).add hv')).atTop_div_const hc
  refine ht.congr' ?_
  filter_upwards [(multiplicity.moderate hc).effective.eventually_gt_atTop 1,
    multiplicity.exact_size c, time_top.eventually_gt_atTop 0,
    Profile.log_top.eventually_gt_atTop 0] with n hn hx hp hv
  rw [B.pairCenter_eq C _ _ hn, hl, hx, size, logSize]
  field_simp
  ring

theorem dominates (h : k.separated B C) :
    Tendsto (fun n => B.pairCenter C (k.temperature c) v n / (k.temperature c n * radius n))
      atTop atTop := by
  rcases h with h|⟨hl, rfl, he⟩
  · exact k.loss_separation hc B C hv h
  exact rlct_separation hc B C hv hl he

omit hv
variable (D : I → Basin q) (i : I)

/-- Rivals tied through all higher orders with a genuinely random contrast. -/
def challengers : Set I :=
  {j | j ≠ i ∧ k.peer (D j) (D i) ∧ 0 < (D j).width (D i)}

/-- Each critical coefficient is the deterministic margin divided by
the standard deviation of the log likelihood ratio. -/
def critical (j : I) := k.advantage (D j) (D i) / (D j).width (D i)

def Lasting (c : ℝ) := ∀ j ∈ k.challengers D i, c < k.critical D i j

omit hc [IsProbabilityMeasure q] in
theorem first_threshold [Finite I] (h : (k.challengers D i).Nonempty) :
    ∃ j ∈ k.challengers D i, ∀ c : ℝ, k.Lasting D i c ↔ c < k.critical D i j := by
  obtain ⟨j,hj,hm⟩ := (Set.toFinite (k.challengers D i)).toFinset.exists_min_image
    (k.critical D i) ((Set.toFinite _).toFinset_nonempty.mpr h)
  simp only [Set.Finite.mem_toFinset] at hj hm
  exact ⟨j,hj,fun _ => ⟨fun hh => hh j hj, fun he l hl => he.trans_le (hm l hl)⟩⟩

omit [IsProbabilityMeasure q] in
theorem lasting_iff (hf : ∀ j, j ≠ i → k.favors (D j) (D i)) :
    k.Lasting D i c ↔ ∀ j, k.peer (D j) (D i) → j ≠ i →
      (D j).width (D i) < k.advantage (D j) (D i) / c := by
  constructor
  · intro h j hp hj
    have ha := ((hf j hj).resolve_left
      (fun hs => k.separated_not_peer _ _ hs hp)).2
    by_cases hv : 0 < (D j).width (D i)
    · rw [lt_div_iff₀ hc, mul_comm]
      exact (lt_div_iff₀ hv).mp (h j ⟨hj,hp,hv⟩)
    exact (not_lt.mp hv).trans_lt (div_pos ha hc)
  rintro h j ⟨hj,hp,hv⟩
  rw [critical, lt_div_iff₀ hv, mul_comm]
  exact (lt_div_iff₀ hc).mp (h j hp hj)

variable [Fintype I] [Nonempty I] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {w : ℕ → I → ℝ} {w₀ : I → ℝ}

omit [Fintype I] [Nonempty I] [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem face_drift (hw : Tendsto w atTop (𝓝 w₀))
    (hf : ∀ j, j ≠ i → k.favors (D j) (D i)) :
    Basin.FaceDrift D i (k.temperature c) w {j | k.peer (D j) (D i)}
      (fun j => k.advantage (D j) (D i) / c) := by
  have hv (j : I) := (tendsto_pi_nhds.mp hw j).sub (tendsto_pi_nhds.mp hw i)
  refine ⟨k.peer_self (D i), fun j hp _ => k.drift hc (D j) (D i) (hv j) hp, ?_, ?_⟩
  · intro j hp hj
    exact div_pos ((hf j hj).resolve_left
      (fun hs => k.separated_not_peer _ _ hs hp)).2 hc
  intro j hj
  have hn : j ≠ i := fun e => hj (e.symm ▸ k.peer_self (D i))
  exact k.dominates hc (D j) (D i) (hv j) ((hf j hn).resolve_right (fun he => hj he.1))

/-- The second moment suffices for the convergence-in-probability side.
This includes every fixed choice of positive prior weights. -/
theorem dated (hiid : IsIIDSample q Xs P) (hw : Tendsto w atTop (𝓝 w₀))
    (h₂ : ∀ j, j ≠ i → MemLp ((D j).contrast (D i)) 2 q)
    (hf : ∀ j, j ≠ i → k.favors (D j) (D i)) :
    Tendsto (fun x : ℕ × Ω =>
      posterior (Basin.chargedEnergy D Xs x.2 (k.temperature c) w x.1) i)
      (inProbability P) (𝓝 1) :=
  (k.face_drift hc D i hw hf).dated hiid (k.moderate hc) h₂

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- The first tied competitor to reach the threshold gives recurrent
reversals for the full posterior. -/
theorem threshold {ω : Ω} (H : Basin.FamilyPath D i Xs ω) (hw : Tendsto w atTop (𝓝 w₀))
    (hf : ∀ j, j ≠ i → k.favors (D j) (D i)) :
    let p := fun n => posterior (Basin.chargedEnergy D Xs ω (k.temperature c) w n) i
    (Tendsto p atTop (𝓝 1) ↔ k.Lasting D i c) ∧
      (¬ k.Lasting D i c → ∀ r : ℝ, MapClusterPt r atTop p ↔ r ∈ Icc (0:ℝ) 1) := by
  have h := H.recross (k.moderate hc) (k.face_drift hc D i hw hf)
  refine ⟨h.1.trans (k.lasting_iff hc D i hf).symm, fun hn => h.2 ?_⟩
  rw [k.lasting_iff hc D i hf] at hn
  push Not at hn
  exact hn

omit hc [IsProbabilityMeasure P] in
/-- Simultaneous sharp thresholds. All coefficients and all convergent
charges use the same event, so the choice may depend on the data. -/
theorem simultaneous (hiid : IsIIDSample q Xs P)
    (h₃ : ∀ j, j ≠ i → MemLp ((D j).contrast (D i)) 3 q) :
    ∀ᵐ ω ∂P, ∀ k : Penalty, (∀ j, j ≠ i → k.favors (D j) (D i)) →
      ∀ c : ℝ, 0 < c → ∀ (w : ℕ → I → ℝ) (w₀ : I → ℝ), Tendsto w atTop (𝓝 w₀) →
      let p := fun n => posterior (Basin.chargedEnergy D Xs ω (k.temperature c) w n) i
      (Tendsto p atTop (𝓝 1) ↔ k.Lasting D i c) ∧
        (¬ k.Lasting D i c → ∀ r : ℝ, MapClusterPt r atTop p ↔ r ∈ Icc (0:ℝ) 1) := by
  filter_upwards [Basin.family_path D hiid i h₃] with ω H l hf c hc w w₀ hw
  exact l.threshold hc D i H hw hf

end Rati.SLT.Phase.Stream.LIL.Penalty
