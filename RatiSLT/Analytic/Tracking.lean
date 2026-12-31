/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Ensemble
import RatiSLT.Phase.Occupation
import RatiSLT.Phase.Panels

/-!
# Predictable allocation to empirical reference leaders

The cumulative size of posterior changes can be compared to the
regret of following the current empirical leader among the optimal
references. This reference strategy needs no data-dependent local
integrals. We let it randomize arbitrarily across exact ties.

Weighted prediction within each basin is negligible at the
quarter-power scale by the resolved fresh-draw envelope. Disagreement on
distinct optimal references outside a logarithmic strip is summable.
Inside the strip an occupation estimate gives a strong quarter-power
rate up to logarithms, also comparing powers on the same history.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Sequential LogAverage Learning Occupation
variable {I X Ω : Type*} [Fintype I] [Nonempty I] [mx : MeasurableSpace X]
  [m : MeasurableSpace Ω] {q : Measure X} [IsProbabilityMeasure q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {β : ℝ}
  {hiid : IsIIDSample q Xs P} {w v : ℕ → Ω → ℝ} {g : X → ℝ}

/-- A fraction allocated on the basis of the first k observations. -/
structure Stake (hiid : IsIIDSample q Xs P) (w : ℕ → Ω → ℝ) : Prop where
  adapted : ∀ k, AEStronglyMeasurable[past hiid k] (w k) P
  bound : ∀ k ω, w k ω ∈ Icc (0:ℝ) 1

namespace Stake

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P]

theorem abs (h : Stake hiid w) (k ω) : |w k ω| ≤ 1 :=
  (abs_of_nonneg (h.bound k ω).1).le.trans (h.bound k ω).2

theorem meas (h : Stake hiid w) (k) : AEStronglyMeasurable (w k) P :=
  (h.adapted k).mono ((past hiid).le k)

theorem mul (h : Stake hiid w) (h' : Stake hiid v) :
    Stake hiid (fun k ω => w k ω * v k ω) :=
  ⟨fun k => (h.adapted k).mul (h'.adapted k), fun k ω =>
    ⟨mul_nonneg (h.bound k ω).1 (h'.bound k ω).1,
      (mul_le_of_le_one_left (h'.bound k ω).1 (h.bound k ω).2).trans (h'.bound k ω).2⟩⟩

theorem weighted (h : Stake hiid w) {f : Ω → ℝ} (hf : Integrable f P) (k : ℕ) :
    Integrable (fun ω => w k ω * f ω) P :=
  hf.bdd_mul (h.meas k) (Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs] using h.abs k ω)

end Stake

/-- A first-moment test, applied also to nonnegative squares. -/
theorem small_mean {f : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (f n) P)
    (ht : Tendsto (fun n => ∫ ω, |f n ω| ∂P) atTop (𝓝 0)) :
    Tendsto (uncurry f) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_inProbability.mpr fun δ hδ => ?_
  filter_upwards [ht.eventually_le_const (mul_pos hε hδ)] with n hn
  have hh := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => abs_nonneg (f n ω)) (hi n).abs ε
  simp only [uncurry_apply_pair,Real.dist_eq,sub_zero,not_lt]
  exact le_of_mul_le_mul_left (hh.trans hn) hε

/-- A triangular martingale transform is negligible on any
deterministic scale exceeding its mean square exposure. -/
theorem Stake.triangular {v : ℕ → ℕ → Ω → ℝ} (h : ∀ j, Stake hiid (v j))
    (hg : Measurable g) (h₂ : MemLp g 2 q) (h₀ : ∫ x, g x ∂q = 0)
    {stop n : ℕ → ℕ} (hw : Tendsto (fun j =>
      (∑ k ∈ Finset.range (stop j), ∫ ω, v j k ω ^ 2 ∂P) / n j) atTop (𝓝 0)) :
    Tendsto (fun x => (∑ k ∈ Finset.range (stop x.1), v x.1 k x.2 * g (Xs k x.2)) / √(n x.1))
      (inProbability P) (𝓝 0) := by
  let V j ω := ∑ k ∈ Finset.range (stop j), v j k ω * g (Xs k ω)
  let U j ω := (V j ω / √(n j))^2
  have he j := isometry hiid (h j).adapted (h j).abs hg h₂ h₀ (stop j)
  have hu (j) : Integrable (U j) P := by
    simp only [U, div_pow]
    exact (he j).1.integrable_sq.div_const _
  have ht : Tendsto (fun j => ∫ ω, |U j ω| ∂P) atTop (𝓝 0) := by
    have hc := hw.mul_const (∫ x, g x ^ 2 ∂q)
    rw [zero_mul] at hc
    refine hc.congr fun j => ?_
    simp only [U,abs_of_nonneg (sq_nonneg (_ : ℝ))]
    simp only [div_pow,sq_sqrt (Nat.cast_nonneg _)]
    rw [integral_div]
    unfold V
    rw [(he j).2,div_mul_eq_mul_div]
  have ht' := (small_mean hu ht).sqrt
  rw [Real.sqrt_zero] at ht'
  refine squeeze_zero_norm ?_ ht'
  rintro ⟨j,ω⟩
  simp only [Real.norm_eq_abs, uncurry_apply_pair, U, V, sqrt_sq_eq_abs, le_refl]

/-- Omitting a vanishing fraction of final draws costs oₚ(√n)
for any predictable fractions. -/
theorem Stake.truncate (h : Stake hiid w)
    (hg : Measurable g) (h₂ : MemLp g 2 q) (h₀ : ∫ x, g x ∂q = 0)
    {l n : ℕ → ℕ} (hl : ∀ j, l j ≤ n j)
    (hr : Tendsto (fun j => (↑(n j - l j) : ℝ) / n j) atTop (𝓝 0)) :
    Tendsto (fun x => ((∑ k ∈ Finset.range (n x.1), w k x.2 * g (Xs k x.2)) -
      ∑ k ∈ Finset.range (l x.1), w k x.2 * g (Xs k x.2)) / √(n x.1))
      (inProbability P) (𝓝 0) := by
  let v (j k : ℕ) ω := if k < l j then 0 else w k ω
  have hv (j) : Stake hiid (v j) := by
    refine ⟨fun k => ?_,fun k ω => ?_⟩
    · by_cases hk : k < l j
      · simp only [v,hk,↓reduceIte]; exact aestronglyMeasurable_const
      simpa only [v,hk,↓reduceIte] using h.adapted k
    · unfold v
      split
      · exact left_mem_Icc.mpr zero_le_one
      exact h.bound k ω
  have he (j) (f : ℕ → ℝ) :
      (∑ k ∈ Finset.range (n j), if k < l j then 0 else f k) =
      (∑ k ∈ Finset.range (n j), f k) - ∑ k ∈ Finset.range (l j), f k := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hl j)
    rw [hk,Finset.sum_range_add, Finset.sum_range_add f]
    have hh : (∑ i ∈ Finset.range (l j), if i < l j then 0 else f i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi]
    simp [hh]
  have hh : Tendsto (fun j =>
      (∑ k ∈ Finset.range (n j), ∫ ω, v j k ω ^ 2 ∂P) / n j) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => div_nonneg
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (Nat.cast_nonneg _)) (fun j => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hr
    refine (Finset.sum_le_sum (g := fun k => if k < l j then (0:ℝ) else 1)
      (fun k _ => ?_)).trans_eq ?_
    · have hm : MemLp (v j k) 2 P := MemLp.of_bound ((hv j).meas k) 1
        (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact (hv j).abs k ω)
      by_cases hk : k < l j
      · simp [v,hk]
      simp only [hk,↓reduceIte]
      simpa using integral_mono hm.integrable_sq (integrable_const (1:ℝ))
        (fun ω => pow_le_one₀ ((hv j).bound k ω).1 ((hv j).bound k ω).2)
    · rw [he j (fun _ => 1),Nat.cast_sub (hl j)]
      simp
  refine (Stake.triangular hv hg h₂ h₀ (n := n) (stop := n) hh).congr fun x => ?_
  simpa only [v,ite_mul,zero_mul] using congrArg (· / √(n x.1))
    (he x.1 fun k => w k x.2 * g (Xs k x.2))

/-- Martingale fluctuations from a disappearing fraction vanish even
with only a second moment of the contrast. -/
theorem Stake.centered (h : Stake hiid w) (hg : Measurable g) (h₂ : MemLp g 2 q)
    (h₀ : ∫ x, g x ∂q = 0) (hw : Tendsto (uncurry w) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => (∑ k ∈ Finset.range x.1, w k x.2 * g (Xs k x.2)) / √x.1)
      (inProbability P) (𝓝 0) := by
  let f (k : ℕ) (ω : Ω) := w k ω ^ 2
  have hm (k) : Integrable (f k) P := by
    have hh : MemLp (w k) 2 P := MemLp.of_bound (h.meas k) 1
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.abs k ω)
    exact hh.integrable_sq
  have hh : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 0) :=
    (Panel.integral_zero_iff (u := uncurry f) hm (fun x =>
      ⟨sq_nonneg _, pow_le_one₀ (h.bound _ _).1 (h.bound _ _).2⟩)).mpr
        (by have ht := hw.pow 2; norm_num at ht; exact ht)
  exact Stake.triangular (v := fun _ => w) (stop := id) (n := id)
    (fun _ => h) hg h₂ h₀ (by simpa only [id,div_eq_inv_mul] using hh.cesaro)

/-- If a term is little-o of inverse square root of time, then its
sum is little-o of square root of time. -/
theorem root_sum {f : ℕ → ℝ} (h : Tendsto (fun n : ℕ => √n * |f n|) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, f k) / √n) atTop (𝓝 0) := by
  refine negligible (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) fun ε hε => ?_
  filter_upwards [h.eventually_le_const (show (0:ℝ) < ε / 3 by positivity),
    eventually_gt_atTop 0] with n hn hn'
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hs : √(n+1:ℝ) ≤ 2 * √n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have he : (√(n+1:ℝ) - √n) * (√(n+1:ℝ) + √n) = 1 := by
    rw [mul_comm, ← sq_sub_sq, sq_sqrt (by positivity), sq_sqrt (Nat.cast_nonneg _)]
    ring
  simp only [Nat.cast_add, Nat.cast_one]
  apply le_of_mul_le_mul_right _ (show 0 < √(n+1:ℝ) + √n by positivity)
  rw [mul_assoc ε, he, mul_one]
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (f n))]

omit [IsProbabilityMeasure P] in
/-- Uniform over arbitrary allocations of mass in [0,1] along a
typical path. No predictability is needed for conditional losses. -/
theorem allocation_loss_rate (p : ℝ) (B : Basin q) (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, ∀ v : ℕ → ℝ, (∀ n, |v n| ≤ 1) →
      Tendsto (fun n => (∑ i ∈ Finset.range n, v i * B.predictiveLoss β Xs i ω) / rate p n)
        atTop (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := B.deviation_lil hiid
  obtain ⟨C,hc,T,_,he⟩ := B.error_bound Xs
  filter_upwards [h, B.ae_valid hiid] with ω hw hv v hh
  refine harmonic_rate p (C := C*(1+β)*(1+K*β)) (by positivity) ?_
  filter_upwards [hw, (tendsto_natCast_atTop_atTop.atTop_mul_const hβ).eventually_ge_atTop T,
    Profile.log_top.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n hn ht hl hp
  have hlog := log_nonneg hl
  have hu := (he (n,ω) β _ (hv _) hn (mul_nonneg hK.le hlog) hβ ht).predictive hβ
  have h₁ : 1 + K*log (log n)*β ≤ (1+K*β)*log n := by
    have hg := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hl)
    linarith [mul_le_mul_of_nonneg_left hg (mul_nonneg hK.le hβ.le), mul_nonneg hK.le hβ.le]
  rw [abs_mul]
  have hh' := mul_le_of_le_one_left (abs_nonneg (B.predictiveLoss β Xs n ω)) (hh n)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hu
  calc
    _ ≤ (n:ℝ) * |B.predictiveLoss β Xs n ω| := by
      exact mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)
    _ ≤ _ := hu.trans (by
      rw [mul_right_comm C, mul_assoc (C * (1+β))]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity))

omit [IsProbabilityMeasure P] in
theorem allocation_loss (B : Basin q) (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, ∀ v : ℕ → ℝ, (∀ n, |v n| ≤ 1) →
      Tendsto (fun n => (∑ i ∈ Finset.range n, v i * B.predictiveLoss β Xs i ω) / √n)
        atTop (𝓝 0) := by
  filter_upwards [allocation_loss_rate 2 B hiid hβ] with ω h v hv
  exact to_root 2 (h v hv)

/-- Local prediction terms in realized log scores, charged only
according to a predictable weight. -/
theorem Stake.forecast_rate (p : ℝ) (h : Stake hiid w) (B : Basin q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n, w i ω *
      log (B.prediction β Xs i ω (Xs i ω))) / rate p n) atTop (𝓝 0) := by
  obtain ⟨U,s,T,hU,hp,hi,hs,he⟩ := B.prediction_envelope hiid hβ
  let u (i) := (h.adapted i).mk _
  have hu : ∀ᵐ ω ∂P, ∀ i, w i ω = u i ω := ae_all_iff.mpr fun i => (h.adapted i).ae_eq_mk
  let f i ω x := u i ω * log (B.prediction β Xs i ω x)
  have hm (n) : Measurable[(past hiid n).prod mx] (uncurry (f n)) :=
    (((h.adapted n).stronglyMeasurable_mk.measurable.comp measurable_fst).mul
      (B.prediction_measurable hiid n (b := fun _ => β) measurable_const).log)
  have hx : ∀ᵐ ω ∂P, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      ∀ x ∈ s, Fits n C (U x) (f n ω x) := by
    filter_upwards [he, hu] with ω he' hu'
    refine ⟨3*β,by positivity,?_⟩
    filter_upwards [he', (tendsto_natCast_atTop_atTop.atTop_mul_const hβ).eventually_ge_atTop T]
      with n hn ht x hxx
    unfold Fits f
    rw [abs_mul,← hu']
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.abs _ _)).trans
      (hn β ⟨hβ,le_rfl⟩ ht _ hxx)
  filter_upwards [hu,LogAverage.law hiid hm hU (fun x => (hp x).le) hi hs hx,
    allocation_loss_rate p B hiid hβ] with ω hw ht ha
  have hh := (ht.mul (log_rate p)).sub (ha (fun k => w k ω) (fun k => h.abs k ω))
  rw [zero_mul,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  rw [div_mul_div_cancel₀ hn.ne',← sub_div,← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)
  simp [f,predictiveLoss,integral_const_mul,hw]
theorem Stake.forecast (h : Stake hiid w) (B : Basin q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n, w i ω *
      log (B.prediction β Xs i ω (Xs i ω))) / √n) atTop (𝓝 0) := by
  filter_upwards [h.forecast_rate 2 B hβ] with ω hw
  exact to_root 2 hw

variable (D : I → Basin q) (a : I)

/-- Empirical reference log score, with no local complexity penalties. -/
def fitLog (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i : I) :=
  ∑ k ∈ Finset.range n, (D i).reference (Xs k ω)

def bestLog (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  (tied D a).sup' ⟨a,tied_self D a⟩ (fitLog D Xs n ω)

/-- A randomized follow-the-leader rule on the face of population
minimizers. This is an oracle benchmark. Only its realized choices
among those references need to use past data. -/
structure Follows (hiid : IsIIDSample q Xs P) (b : ℕ → Ω → ProbDist I ℝ) : Prop where
  past : ∀ j, Stake hiid fun n ω => b n ω j
  support : ∀ᵐ ω ∂P, ∀ n j, b n ω j ≠ 0 →
    j ∈ tied D a ∧ fitLog D Xs n ω j = bestLog D a Xs n ω

/-- Regret relative to the best population minimizer in hindsight. -/
def switchingCost (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ) (n : ℕ) (ω : Ω) :=
  bestLog D a Xs n ω - ∑ k ∈ Finset.range n, ∑ j, b k ω j * (D j).reference (Xs k ω)

def movement (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range n, change D β Xs k ω

section Oracle
omit [IsProbabilityMeasure q] [IsProbabilityMeasure P]

omit [Fintype I] [Nonempty I] in
theorem fitLog_past (hiid : IsIIDSample q Xs P) (n : ℕ) (j : I) :
    Measurable[past hiid n] (fun ω => fitLog D Xs n ω j) :=
  Reflection.total_past hiid (D j).measurable_reference n

omit [Nonempty I] in
theorem bestLog_past (hiid : IsIIDSample q Xs P) (n : ℕ) :
    Measurable[past hiid n] (bestLog D a Xs n) := by
  have hc : Continuous (fun v : I → ℝ => (tied D a).sup' ⟨a,tied_self D a⟩ v) :=
    Continuous.finset_sup'_apply _ fun i _ => continuous_apply _
  have hm := fitLog_past D hiid n
  let : MeasurableSpace Ω := past hiid n
  exact hc.measurable.comp (Measurable.of_eval (f := fitLog D Xs n) hm)

omit [Nonempty I] m in
theorem bestLog_attained (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    ∃ j ∈ tied D a, fitLog D Xs n ω j = bestLog D a Xs n ω := by
  obtain ⟨j,hj,he⟩ := (tied D a).exists_mem_eq_sup' ⟨a,tied_self D a⟩ (fitLog D Xs n ω)
  exact ⟨j,hj,he.symm⟩

private def vote (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (j : I) : ℝ := by
  classical
  exact if j ∈ tied D a ∧ fitLog D Xs n ω j = bestLog D a Xs n ω then 1 else 0

omit [Nonempty I] [MeasurableSpace Ω] in
private theorem vote_nonneg (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (j : I) :
    0 ≤ vote D a Xs n ω j := by unfold vote; split <;> norm_num

omit [Nonempty I] [MeasurableSpace Ω] in
private theorem votes (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    0 < ∑ j, vote D a Xs n ω j := by
  obtain ⟨j, hj, he⟩ := bestLog_attained D a Xs n ω
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := vote D a Xs n ω)
    (fun i _ => vote_nonneg ..) (Finset.mem_univ j))
  simp [vote,hj,he]

/-- A canonical benchmark uses uniform weights on all empirical ties. -/
def leaders (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ProbDist.ofNonnegWeights (vote D a Xs n ω) (vote_nonneg D a Xs n ω) (votes D a Xs n ω)

omit [Nonempty I] in
theorem follows_leaders (hiid : IsIIDSample q Xs P) :
    Follows D a hiid (leaders D a Xs) := by
  classical
  refine ⟨fun j => ⟨fun n => ?_, fun k ω => ⟨(leaders _ _ _ _ _).nonneg _,
    (leaders _ _ _ _ _).le_one _⟩⟩, .of_forall fun ω n j hj => ?_⟩
  · have hv (i) : Measurable[past hiid n] (fun ω => vote D a Xs n ω i) := by
      exact Measurable.ite ((MeasurableSet.const _).inter
        (measurableSet_eq_fun (fitLog_past D hiid n i) (bestLog_past D a hiid n)))
        measurable_const measurable_const
    exact ((hv j).div (Finset.measurable_fun_sum _ fun i _ => hv i)).aestronglyMeasurable
  · by_contra hn
    change vote D a Xs n ω j / _ ≠ 0 at hj
    exact hj (by simp [vote,hn])

end Oracle

variable {a D} {b : ℕ → Ω → ProbDist I ℝ}

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Nonempty I] in
theorem Follows.monotone (h : Follows D a hiid b) :
    ∀ᵐ ω ∂P, Monotone (fun n => switchingCost D a Xs b n ω) := by
  filter_upwards [h.support] with ω hw
  have hh (k : ℕ) : (∑ j, b k ω j * (D j).reference (Xs k ω)) ≤
      bestLog D a Xs (k+1) ω - bestLog D a Xs k ω := by
    refine (Finset.sum_le_sum (g := fun j => b k ω j *
      (bestLog D a Xs (k+1) ω - bestLog D a Xs k ω)) (fun j _ => ?_)).trans_eq ?_
    · by_cases hj : b k ω j = 0
      · simp [hj]
      refine mul_le_mul_of_nonneg_left ?_ ((b k ω).nonneg j)
      obtain ⟨ht,he⟩ := hw k j hj
      have hs : fitLog D Xs (k+1) ω j ≤ bestLog D a Xs (k+1) ω :=
        Finset.le_sup' _ ht
      rw [fitLog,Finset.sum_range_succ] at hs
      unfold fitLog at he
      linarith
    · rw [← Finset.sum_mul,(b k ω).sum_eq_one,one_mul]
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [switchingCost,Finset.sum_range_succ]
  linarith [hh k]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Nonempty I] in
theorem Follows.nonneg (h : Follows D a hiid b) :
    ∀ᵐ ω ∂P, ∀ n, 0 ≤ switchingCost D a Xs b n ω := by
  filter_upwards [h.monotone] with ω hw n
  obtain ⟨_,_,h₀⟩ := bestLog_attained D a Xs 0 ω
  have hu := hw (Nat.zero_le n)
  simpa only [switchingCost,← h₀,fitLog,Finset.range_zero,Finset.sum_empty,sub_zero] using hu

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem law_stake (D : I → Basin q) (hiid : IsIIDSample q Xs P) (β : ℝ) (i : I) :
    Stake hiid (fun k ω => law D β Xs k ω i) :=
  ⟨fun k => law_past D hiid β k i, fun _ _ => ⟨(law ..).nonneg _,(law ..).le_one _⟩⟩

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Fintype I] [Nonempty I] m in
theorem contrast_fitLog (D : I → Basin q) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i j : I) :
    ∑ k ∈ Finset.range n, (D i).contrast (D j) (Xs k ω) =
      fitLog D Xs n ω i - fitLog D Xs n ω j := by
  simp only [contrast, Pi.sub_apply, fitLog, Finset.sum_sub_distrib]

/-- At a typical date the current leader and the posterior can
disagree on indices, but no two *different reference functions*
retain positive joint weight. -/
theorem Follows.disagreement (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) (i j : I)
    (hne : ¬ (D i).reference =ᵐ[q] (D j).reference) :
    Tendsto (fun x => law D β Xs x.1 x.2 i * b x.1 x.2 j) (inProbability P) (𝓝 0) := by
  have hw := (law_stake D hiid β i).mul (h.past j)
  rcases (ha i).eq_or_lt with hi' | hg
  · have ht : ∀ᶠ x in inProbability P, b x.1 x.2 j ≠ 0 →
        j ∈ tied D a ∧ fitLog D Xs x.1 x.2 j = bestLog D a Xs x.1 x.2 :=
      eventually_of_ae (.of_forall fun n => h.support.mono fun ω hω => hω n j)
    by_cases hj : j ∈ tied D a
    swap
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht] with x hx
      rw [show b x.1 x.2 j = 0 by by_contra hu; exact hj (hx hu).1, mul_zero]
    have hT := (D i).residual_tight hβ hiid
    have hU := (D j).residual_tight hβ hiid
    let r (n : ℕ) := |(D i).penalty n - (D j).penalty n| + 2 * log n
    have hr : Tendsto (fun n => r n / √n) atTop (𝓝 0) := by
      simpa only [r, add_div, mul_div_assoc, ← sub_div, abs_div, abs_of_nonneg (sqrt_nonneg _),
        abs_zero, sub_zero, mul_zero, add_zero] using
        ((D i).penalty_div_sqrt.sub (D j).penalty_div_sqrt).abs.add (log_div_sqrt.const_mul 2)
    have hh := (D i).far_of_distinct (D j) (hi i) (hi j) (contrast_memLp D a i j h₂)
      hβ hiid hT hU (hi'.symm.trans ((mem_tied D a j).mp hj).symm) hne (r := r) hr
    have hs := (hU.sub hT).div_tendsto_zero Profile.log_top
    have hL := Profile.log_top.comp (horizon (P := P))
    refine squeeze_zero' (.of_forall fun x => (hw.bound x.1 x.2).1) ?_
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL))
    filter_upwards [ht,hh,hs.eventually_lt_const zero_lt_one,hL.eventually (eventually_gt_atTop 0)]
      with ⟨n,ω⟩ hn hd hu hl
    change law D β Xs n ω i * b n ω j ≤ exp (-log n)
    by_cases hz : b n ω j = 0
    · rw [hz, mul_zero]; exact (exp_pos _).le
    have hs' : fitLog D Xs n ω i ≤ fitLog D Xs n ω j := by
      rw [(hn hz).2]
      exact Finset.le_sup' _ ((mem_tied D a i).mpr hi'.symm)
    have hf := (D i).contrast_sum (D j) Xs n ω
    rw [contrast_fitLog] at hf
    have hm := mul_nonpos_of_nonneg_of_nonpos hβ.le (sub_nonpos.mpr hs')
    rw [hf] at hm
    have hu' := (div_lt_iff₀ hl).mp hu
    refine (mul_le_of_le_one_right ((law ..).nonneg i) ((b n ω).le_one j)).trans
      ((posterior_le_odds (energies D β Xs (n,ω)) i j).trans (exp_le_exp.mpr ?_))
    change (D j).energy β Xs (n,ω) - (D i).energy β Xs (n,ω) ≤ -log n
    simp only [energy_eq,r,comp_apply,one_mul] at hd hu' hl ⊢
    have hp := neg_le_abs ((D i).penalty n - (D j).penalty n)
    rcases lt_abs.mp hd with hd | hd <;> linarith [abs_nonneg ((D i).penalty n - (D j).penalty n)]
  · apply tendsto_inProbability_iff.mpr
    refine tendstoInMeasure_of_tendsto_ae hw.meas ?_
    filter_upwards [excluded_path D a i hiid hi hβ hg] with ω hω
    have ht := hω 0
    simp only [Real.rpow_zero,one_mul] at ht
    exact squeeze_zero (fun n => (hw.bound n ω).1)
      (fun n => mul_le_of_le_one_right ((law ..).nonneg i) ((b n ω).le_one j)) ht

omit [IsProbabilityMeasure P] in
/-- Outside a logarithmic strip the product of a posterior and a
leader weight is eventually at most n⁻³. The width is deterministic
and depends on the local learning coefficients and temperature. -/
theorem Follows.strip (h : Follows D a hiid b) (hβ : 0 < β) (i j : I)
    (ht : i ∈ tied D a) :
    ∃ C ≥ (0:ℝ), ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ω ∉ Occupation.strip ((D j).contrast (D i)) Xs C n →
      |law D β Xs n ω i * b n ω j| ≤ 1 / (n : ℝ) ^ 3 := by
  let L := |(D i).lam| + |(D j).lam| + 5
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L / β,div_nonneg hL hβ.le,?_⟩
  filter_upwards [h.support,(D i).ae_valid hiid,(D j).ae_valid hiid,
    (D i).relative_rate hiid hβ,(D j).relative_rate hiid hβ] with ω hw vi vj hi hj
  filter_upwards [hi.abs.eventually_le_const (lt_add_one _),hj.abs.eventually_le_const
    (lt_add_one _),Profile.log_top.eventually_gt_atTop 0,eventually_gt_atTop 0]
    with n hi' hj' hl hn hx
  by_cases hb : b n ω j = 0
  · rw [hb,mul_zero,abs_zero]; positivity
  have hs : fitLog D Xs n ω i ≤ fitLog D Xs n ω j := by
    rw [(hw n j hb).2]
    exact Finset.le_sup' _ ht
  have hu : L / β * clock n < fitLog D Xs n ω j - fitLog D Xs n ω i := by
    apply lt_of_not_ge
    intro hz
    apply hx
    change |∑ k ∈ Finset.range n, (D j).contrast (D i) (Xs k ω)| ≤ _
    rw [contrast_fitLog,abs_of_nonneg (sub_nonneg.mpr hs)]
    exact hz
  have hlog : log n ≤ clock n :=
    log_le_log (by positivity) (le_add_of_nonneg_right zero_le_two)
  have hh := mul_le_mul_of_nonneg_left hlog (div_nonneg hL hβ.le)
  have hh' := mul_lt_mul_of_pos_left (hh.trans_lt hu) hβ
  rw [← mul_assoc,mul_div_cancel₀ _ hβ.ne'] at hh'
  rw [abs_div,abs_neg,abs_of_pos hl,div_le_iff₀ hl] at hi' hj'
  rw [abs_of_nonneg (mul_nonneg ((law ..).nonneg i) ((b ..).nonneg j))]
  have hpow : 1 / (n:ℝ)^3 = exp (-(3 * log n)) := by
    rw [Real.exp_neg,← Nat.cast_ofNat (R := ℝ) (n := 3),Real.exp_nat_mul,
      Real.exp_log (by positivity),one_div]
  rw [hpow]
  refine (mul_le_of_le_one_right ((law ..).nonneg i) ((b ..).le_one j)).trans
    ((posterior_le_odds (energies D β Xs (n,ω)) i j).trans (exp_le_exp.mpr ?_))
  change (D j).energy β Xs (n,ω) - (D i).energy β Xs (n,ω) ≤ _
  have e (k : I) (hv : (D k).Valid Xs (n,ω)) : (D k).energy β Xs (n,ω) =
      -β * fitLog D Xs n ω k - log ((D k).relative β Xs (n,ω)) := hv.energy β
  rw [e _ (vj n),e _ (vi n)]
  unfold L at hh'
  linarith only [hh',(le_abs_self _).trans hi',(neg_le_abs _).trans hj']

private theorem Follows.pair_rate {p : ℝ} (hp : 1 < p) (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) (i j : I) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ k ∈ Finset.range n, law D β Xs k ω i * b k ω j *
      (D j).contrast (D i) (Xs k ω)) / rate p n) atTop (𝓝 0) := by
  by_cases hj : j ∈ tied D a
  swap
  · filter_upwards [h.support] with ω hw
    have hz (k) : b k ω j = 0 := by by_contra he; exact hj (hw k j he).1
    simp [hz]
  let w k ω := law D β Xs k ω i * b k ω j
  have hw : Stake hiid w := (law_stake D hiid β i).mul (h.past j)
  let g := (D j).contrast (D i)
  have hg : Measurable g := (D j).measurable_reference.sub (D i).measurable_reference
  have hg' : MemLp g 2 q := contrast_memLp D a j i h₂
  rcases (ha i).eq_or_lt with he|he
  · by_cases hn : g =ᵐ[q] 0
    · filter_upwards [ae_all_iff.mpr fun k =>
        (hiid.measurePreserving k).quasiMeasurePreserving.ae hn] with ω hω
      have hh (k) : (D j).contrast (D i) (Xs k ω) = 0 := hω k
      simp [hh]
    have hc : ∫ x, g x ∂q = 0 := by
      unfold g
      rw [contrast_mean _ _ (hi j) (hi i),
        (mem_tied _ _ _).mp hj,he,sub_self]
    obtain ⟨C,hC,hl⟩ := h.strip hβ i j ((mem_tied _ _ _).mpr he.symm)
    exact localized hiid hg hg' hc hn hp hw.adapted hw.abs hC hl
  filter_upwards [excluded_path D a i hiid hi hβ he, remainder hiid hg hg'] with ω hh hr
  refine (hr (fun k => w k ω) ?_).hasSum.tendsto_sum_nat.div_atTop
    (rate_top (zero_lt_one.trans hp))
  have ht := hh (↑(3:ℕ))
  simp only [Real.rpow_natCast] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one,eventually_gt_atTop 0] with n hn hn'
  rw [abs_of_nonneg (hw.bound _ _).1,le_div_iff₀' (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    ((law ..).nonneg i) ((b ..).le_one j)) (by positivity)) hn

/-- Almost-sure comparison at the quarter-power scale, up to logarithms. -/
theorem Follows.difference_rate {p : ℝ} (hp : 1 < p) (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ k ∈ Finset.range n,
      ((∑ j, b k ω j * (D j).reference (Xs k ω)) -
       ∑ i, law D β Xs k ω i * (D i).reference (Xs k ω))) / rate p n)
      atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    h.pair_rate hp ha hi h₂ hβ i j] with ω hw
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hw i j
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr fun n => ?_
  simp only [← Finset.sum_div]
  congr 1
  simp_rw [show ∀ i, (∑ j, ∑ k ∈ Finset.range n,
      law D β Xs k ω i * b k ω j * (D j).contrast (D i) (Xs k ω)) =
      ∑ k ∈ Finset.range n, ∑ j, law D β Xs k ω i * b k ω j *
      (D j).contrast (D i) (Xs k ω) from fun i => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [contrast,Pi.sub_apply,mul_sub,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]

/-- Following the empirical leader and allocating by posterior
weight earn the same cumulative reference score up to oₚ(√n). -/
theorem Follows.difference (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    Tendsto (fun x => (∑ k ∈ Finset.range x.1,
      ((∑ j, b k x.2 j * (D j).reference (Xs k x.2)) -
       ∑ i, law D β Xs k x.2 i * (D i).reference (Xs k x.2))) / √x.1)
      (inProbability P) (𝓝 0) := by
  refine tendsto_inProbability_iff.mpr (tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_)
  · have hx (k) : Integrable (fun ω => (∑ j, b k ω j * (D j).reference (Xs k ω)) -
        ∑ i, law D β Xs k ω i * (D i).reference (Xs k ω)) P :=
      (integrable_finsetSum Finset.univ fun j _ => (h.past j).weighted
        ((hiid.measurePreserving k).integrable_comp_of_integrable (hi j)) k).sub
        (integrable_finsetSum Finset.univ fun i _ => (law_stake D hiid β i).weighted
          ((hiid.measurePreserving k).integrable_comp_of_integrable (hi i)) k)
    exact ((integrable_finsetSum (Finset.range n) fun k _ => hx k).div_const
      (√(n:ℝ))).aestronglyMeasurable
  · filter_upwards [h.difference_rate (by norm_num : (1:ℝ) < 2) ha hi h₂ hβ] with ω hw
    exact to_root 2 hw

omit [Nonempty I] [IsProbabilityMeasure P] in
/-- Every minimizer of true empirical free energy eventually has
minimal population loss, simultaneously for all tie-breaks. -/
theorem optimal_eventually (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i, Leads (energies D β Xs (n,ω)) i → i ∈ tied D a := by
  filter_upwards [ae_all_iff.mpr fun i => per_sample (D i) hiid (hi i) hβ] with ω ht
  refine eventually_all.mpr fun i => ?_
  rcases (ha i).eq_or_lt with he|he
  · exact .of_forall fun _ _ => (mem_tied D a i).mpr he.symm
  filter_upwards [(ht a).eventually_lt (ht i)
    (mul_lt_mul_of_pos_left he hβ)] with n hn hh
  exact False.elim (hn.not_ge (div_le_div_of_nonneg_right (hh a) (Nat.cast_nonneg _)))

omit [IsProbabilityMeasure P] in
/-- The evidence cost at the endpoint tracks the best optimal
reference, pathwise. Both terms include the entire empirical fit. -/
theorem endpoint_rate {p : ℝ} (hp : 0 < p)
    (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (pooled D β Xs n ω + β * bestLog D a Xs n ω) / rate p n)
      atTop (𝓝 0) := by
  filter_upwards [optimal_eventually D a hiid ha hi hβ,
    ae_all_iff.mpr fun i => (D i).ae_valid hiid,
    ae_all_iff.mpr fun i => (D i).relative_rate hiid hβ] with ω hr hv ht
  let d i n := log ((D i).relative β Xs (n,ω))
  have hd (i) : Tendsto (fun n => |d i n| / rate p n) atTop (𝓝 0) := by
    have hh := ((ht i).mul (log_rate p)).abs
    rw [mul_zero,abs_zero] at hh
    refine hh.congr' ?_
    filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
    rw [div_mul_div_cancel₀ hn.ne',abs_div,abs_neg,abs_of_nonneg (rate_pos _ _).le]
  have hs := tendsto_finsetSum Finset.univ fun i _ => hd i
  simp only [Finset.sum_const_zero,← Finset.sum_div] at hs
  have hu := hs.add ((tendsto_const_nhds (x := |log (Fintype.card I)|)).div_atTop
    (rate_top hp))
  rw [add_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hr] with n hn
  rw [Real.norm_eq_abs,abs_div, abs_of_nonneg (rate_pos _ _).le,← add_div]
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) (rate_pos _ _).le
  have hh (i) : |d i n| ≤ ∑ j, |d j n| :=
    Finset.single_le_sum (f := fun j => |d j n|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have he (i) : energies D β Xs (n,ω) i = -β * fitLog D Xs n ω i - d i n :=
    (hv i n).energy β
  constructor
  · obtain ⟨i,hl⟩ := exists_leader (energies D β Xs (n,ω))
    have hf : fitLog D Xs n ω i ≤ bestLog D a Xs n ω := Finset.le_sup' _ (hn i hl)
    have hb := hl.bound
    rw [he] at hb
    unfold pooled
    linarith [mul_le_mul_of_nonneg_left hf hβ.le, (le_abs_self _).trans (hh i),
      le_abs_self (log (Fintype.card I))]
  · obtain ⟨i,_,hf⟩ := bestLog_attained D a Xs n ω
    have hb := totalEnergy_le (energies D β Xs (n,ω)) i
    rw [he,hf] at hb
    unfold pooled
    linarith [(neg_le_abs _).trans (hh i),abs_nonneg (log (Fintype.card I))]

omit [IsProbabilityMeasure P] in
theorem endpoint (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (pooled D β Xs n ω + β * bestLog D a Xs n ω) / √n)
      atTop (𝓝 0) := by
  filter_upwards [endpoint_rate (by norm_num : (0:ℝ) < 2) D a hiid ha hi hβ] with ω hw
  exact to_root 2 hw

theorem movement_integrable (D : I → Basin q)
    (hiid : IsIIDSample q Xs P) (hi : ∀ i, Integrable (D i).reference q)
    (β : ℝ) (n : ℕ) : Integrable (movement D β Xs n) P :=
  integrable_finsetSum _ fun k _ => change_integrable D hiid hi β k

section Pay
omit [IsProbabilityMeasure q] [IsProbabilityMeasure P]

omit [Nonempty I] in
theorem bestLog_integrable (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (n : ℕ) : Integrable (bestLog D a Xs n) P := by
  have hf (i) : Integrable (fun ω => fitLog D Xs n ω i) P :=
    integrable_finsetSum _ fun k _ =>
      (hiid.measurePreserving k).integrable_comp_of_integrable (hi i)
  have hh : Integrable (fun ω => ∑ i, |fitLog D Xs n ω i|) P :=
    integrable_finsetSum _ fun i _ => (hf i).abs
  refine hh.mono' ((bestLog_past D a hiid n).mono ((past hiid).le n) le_rfl
    |>.aestronglyMeasurable) (.of_forall fun ω => ?_)
  obtain ⟨i,_,he⟩ := bestLog_attained D a Xs n ω
  rw [Real.norm_eq_abs,← he]
  exact Finset.single_le_sum (f := fun j => |fitLog D Xs n ω j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

omit [Nonempty I] in
theorem cost_integrable (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q)
    (hb : ∀ i, Stake hiid (fun k ω => b k ω i)) (n : ℕ) :
    Integrable (switchingCost D a Xs b n) P :=
  (bestLog_integrable D a hiid hi n).sub (integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun i _ => (hb i).weighted
      ((hiid.measurePreserving k).integrable_comp_of_integrable (hi i)) k)

omit m in
theorem accounting (D : I → Basin q) (a : I) (Xs : ℕ → Ω → X) (β : ℝ) (n : ℕ) (ω : Ω)
    (hv : ∀ i k, (D i).Valid Xs (k, ω)) :
    movement D β Xs n ω - β * switchingCost D a Xs (law D β Xs) n ω =
      pooled D β Xs 0 ω - (pooled D β Xs n ω + β * bestLog D a Xs n ω) -
        ∑ i, ∑ k ∈ Finset.range n, law D β Xs k ω i *
          log ((D i).prediction β Xs k ω (Xs k ω)) := by
  have he (k) : change D β Xs k ω =
      -β * (∑ i, law D β Xs k ω i * (D i).reference (Xs k ω)) -
      (∑ i, law D β Xs k ω i * log ((D i).prediction β Xs k ω (Xs k ω))) -
      score D β Xs k ω := by
    rw [change_score, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hv i k).forecastScore (hv i (k+1))]
    ring
  simp only [movement,he,switchingCost,Finset.sum_sub_distrib,← Finset.mul_sum,accumulated]
  rw [Finset.sum_comm (s := Finset.univ)]
  ring

end Pay

/-- Before replacing posterior weights by the empirical leader, the
comparison holds on almost every sample path. -/
theorem path_tracking_rate {p : ℝ} (hp : 0 < p)
    (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (movement D β Xs n ω -
      β * switchingCost D a Xs (law D β Xs) n ω) / rate p n) atTop (𝓝 0) := by
  filter_upwards [endpoint_rate hp D a hiid ha hi hβ, ae_all_iff.mpr fun i => (D i).ae_valid hiid,
    ae_all_iff.mpr fun i => (law_stake D hiid β i).forecast_rate p (D i) hβ] with ω he hv hh
  have ht := tendsto_finsetSum Finset.univ fun i _ => hh i
  have hu := (tendsto_const_nhds (x := pooled D β Xs 0 ω)).div_atTop
    (rate_top hp)
  have hs := (hu.sub he).sub ht
  simp only [Finset.sum_const_zero,sub_zero] at hs
  refine hs.congr fun n => ?_
  rw [accounting D a Xs β n ω hv,← Finset.sum_div,← sub_div,← sub_div]

theorem path_tracking (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (movement D β Xs n ω -
      β * switchingCost D a Xs (law D β Xs) n ω) / √n) atTop (𝓝 0) := by
  filter_upwards [path_tracking_rate (by norm_num : (0:ℝ) < 2) D a hiid ha hi hβ] with ω hw
  exact to_root 2 hw

/-- The posterior's cumulative KL movement is asymptotically the
regret of a predictable strategy that plays empirical leaders among the
loss minimizers. This comparison is on the original probability space
and allows arbitrary randomization on ties. -/
theorem Follows.tracking (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    Tendsto (fun x => (movement D β Xs x.1 x.2 / β - switchingCost D a Xs b x.1 x.2)
      / √x.1) (inProbability P) (𝓝 0) := by
  have ht : Tendsto (fun x => (movement D β Xs x.1 x.2 -
      β * switchingCost D a Xs (law D β Xs) x.1 x.2) / √x.1)
      (inProbability P) (𝓝 0) := by
    refine tendsto_inProbability_iff.mpr (tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (path_tracking D a hiid ha hi hβ))
    exact (((movement_integrable D hiid hi β n).sub
      ((cost_integrable D a hiid hi (law_stake D hiid β) n).const_mul β)).div_const
      (√(n:ℝ))).aestronglyMeasurable
  have hu := (ht.div_const β).add (h.difference ha hi h₂ hβ)
  rw [zero_div,add_zero] at hu
  refine hu.congr fun x => ?_
  rw [div_right_comm,← add_div, Finset.sum_sub_distrib,switchingCost,switchingCost,
    sub_div, mul_div_cancel_left₀ _ hβ.ne']
  ring

/-- On the original history, after division by inverse temperature,
posterior movement tracks *any* predictable optimal leader's
shortfall to within o(n^(1/4) log(n)^p) for every p > 1. -/
theorem Follows.tracking_rate (h : Follows D a hiid b) {p : ℝ} (hp : 1 < p)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (movement D β Xs n ω / β - switchingCost D a Xs b n ω)
      / rate p n) atTop (𝓝 0) := by
  filter_upwards [path_tracking_rate (zero_lt_one.trans hp) D a hiid ha hi hβ,
    h.difference_rate hp ha hi h₂ hβ] with ω ht hd
  have hu := (ht.div_const β).add hd
  rw [zero_div,add_zero] at hu
  refine hu.congr fun n => ?_
  rw [div_right_comm,← add_div,Finset.sum_sub_distrib,switchingCost,switchingCost,
    sub_div,mul_div_cancel_left₀ _ hβ.ne']
  ring

/-- Pathwise comparison of two powers, with an explicit strong rate
and no assumptions on uniqueness, covariance rank or higher moments. -/
theorem temperature_path (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    {p γ : ℝ} (hp : 1 < p)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) (hγ : 0 < γ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (movement D β Xs n ω / β - movement D γ Xs n ω / γ)
      / rate p n) atTop (𝓝 0) := by
  have h := follows_leaders D a hiid
  filter_upwards [h.tracking_rate hp ha hi h₂ hβ,h.tracking_rate hp ha hi h₂ hγ] with ω hb hg
  simpa only [← sub_div,sub_sub_sub_cancel_right,sub_zero] using hb.sub hg

end Rati.SLT.Phase.Basin.Ensemble
