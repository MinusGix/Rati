/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.SamplePath
import RatiSLT.Analytic.Margins
import RatiSLT.Analytic.EmpiricalFace

/-!
# A simultaneous future bound for singular free energies

A tight residual at each sample size is insufficient to control the
last crossing on a single infinite data stream. The maximal inequality
for the likelihood sums gives control on a geometric sequence of
overlapping prefixes. A summable allocation of the error probability
then bounds *all* future residuals, allowing growth proportional to
the ratio of new to old sample size.

This is a probability statement uniform over dates after a
deterministic starting date. There is no independence requirement
between the dates or the competing resolution atlases.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {n m : ℕ} {ω : Ω} {C D l u δ : ℝ} (B : Basin q)

omit [IsProbabilityMeasure q] in
/-- Convert the bound on centered sums back to the deviation used in
the comparison of empirical and population partition functions. -/
theorem deviation_of_controlled (hm : 0 < m)
    (hc : B.Controlled m C (fun j => Xs j ω)) (hr : C ^ 2 ≤ D * m) :
    B.Deviation Xs (m, ω) D := by
  have h := (ae_withDensity_iff' B.prior_integrable.aemeasurable.ennreal_ofReal).mp hc
  filter_upwards [h, ae_restrict_mem B.standing.compact.measurableSet] with w hw hw' hφ
  have hk := B.standing.rfv.excessLoss_nonneg w hw'
  have h' := hw (ENNReal.ofReal_ne_zero_iff.mpr ((B.prior.nonneg hw').lt_of_ne hφ.symm))
  rw [B.fluctuation_eq] at h'
  have hh := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [sq_abs, mul_pow, mul_pow, sq_sqrt hk] at hh
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  convert hh.trans (mul_le_mul_of_nonneg_right hr hk) using 1 <;> ring

private def span (n j : ℕ) := n * (2 * 2 ^ j)

private theorem cover (hn : 0 < n) (hm : n ≤ m) :
    ∃ j, n * 2 ^ j ≤ m ∧ m ≤ span n j := by
  have he : ∃ j, m ≤ span n j := by
    refine ⟨m, Nat.lt_two_pow_self.le.trans ?_⟩
    unfold span
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  generalize hj : Nat.find he = j
  cases j with
  | zero => simpa using hm
  | succ j =>
    have h : ¬ m ≤ span n j := Nat.find_min he (show j < Nat.find he by omega)
    rw [pow_succ']
    exact (not_le.mp h).le

private def quota (δ : ℝ) (j : ℕ) := δ/2/2 ^ j

private theorem cost (hn : 0 < n) (j : ℕ) (hj : n * 2 ^ j ≤ m) (hC : 0 ≤ C) (hδ : 0 < δ) :
    (2 * √(C / (quota δ j / 2)) * √(span n j))^2 ≤ (32*C/δ * ((m:ℝ)/n)) * m := by
  have hh : 0 < quota δ j := by unfold quota; positivity
  have hj' : (n:ℝ) * 2 ^ j ≤ m := by exact_mod_cast hj
  have hn' : 0 < (n:ℝ) := by positivity
  calc
    _ = (32*C/δ * (((n:ℝ) * 2 ^ j)/n)) * ((n:ℝ) * 2 ^ j) := by
      rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), span, quota]
      push_cast
      field_simp
      ring
    _ ≤ _ := by gcongr

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem union_quota {A : ℕ → Set Ω} (hδ : 0 ≤ δ)
    (ha : ∀ j, P.real (A j) ≤ quota δ j) :
    P.real (⋃ j, A j) ≤ δ := by
  apply (ENNReal.toReal_le_of_le_ofReal hδ)
  refine (measure_iUnion_le A).trans ?_
  have hs : HasSum (quota δ) δ := hasSum_geometric_two' δ
  conv_rhs => rw [← hs.tsum_eq]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold quota; positivity) hs.summable]
  refine tsum_le_tsum fun j => ?_
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _)
    (by unfold quota; positivity)).mpr (ha j)

/-- A linear boundary in relative time controls the *entire* infinite
tail of resolved deviations at arbitrarily high confidence. -/
theorem future_deviation (hiid : IsIIDSample q Xs P) (hδ : 0 < δ) :
    ∃ M ≥ (0 : ℝ), ∀ n : ℕ, 0 < n → P.real {ω | ¬ ∀ m ≥ n,
      B.Deviation Xs (m, ω) (M * ((m:ℝ)/n))} ≤ δ := by
  obtain ⟨L, hl, hL⟩ := B.fluctuation_tail
  let ε := min δ 1
  have he : 0 < ε := lt_min hδ one_pos
  have hp (j : ℕ) : 0 < quota ε j := by unfold quota; positivity
  let R (n j : ℕ) := 2 * √(L / (quota ε j / 2)) * √(span n j)
  refine ⟨32 * L / ε, by positivity, fun n hn => ?_⟩
  let A (j : ℕ) := {ω | ¬ ∀ m ≤ span n j, B.Controlled m (R n j) (Blocks.data Xs 0 ω)}
  have ha (j : ℕ) : P.real (A j) ≤ quota ε j := by
    have hq : quota ε j / 2 ≤ 1 / 2 := by
      have h : quota ε j ≤ 1 :=
        (div_le_self (half_pos he).le (one_le_pow₀ one_le_two)).trans
          ((half_le_self he.le).trans (min_le_right δ 1))
      linarith
    exact (B.gauge.block_at hiid hq (sqrt_nonneg _)
      (hL _ (half_pos (hp j))) 0 (span n j)).trans_eq (mul_div_cancel₀ _ two_ne_zero)
  refine (measureReal_mono ?_).trans ((union_quota he.le ha).trans (min_le_left δ 1))
  intro ω hω
  by_contra h
  apply hω
  intro m hm
  obtain ⟨j, hj, hj'⟩ := cover hn hm
  have hh := not_not.mp (show ω ∉ A j from fun hw => h (mem_iUnion.mpr ⟨j, hw⟩))
  refine B.deviation_of_controlled (hn.trans_le hm) ?_ (cost hn j hj hl.le he)
  rw [show (fun i => Xs i ω) = Blocks.data Xs 0 ω by ext; simp [Blocks.data]]
  exact hh m hj'


/-- A compact temperature range, simultaneously at *every* future
sample size. There is no union over separately fitted samples. -/
theorem future_residual (hiid : IsIIDSample q Xs P)
    (hl : 0 < l) (hu : 0 < u) (hδ : 0 < δ) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, P.real {ω | ¬ ∀ m ≥ n, ∀ β ∈ Icc l u,
      |B.residual β Xs (m, ω)| ≤ M * ((m:ℝ)/n)} ≤ δ := by
  obtain ⟨D, hd, hD⟩ := B.future_deviation hiid hδ
  obtain ⟨C, T, hc⟩ := B.deviation_error_scaled (Xs := Xs) hl hu
  refine ⟨|C| + D * u / 2, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop 0] with n hn hn' hn''
  refine le_trans ?_ (hD n hn'')
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [B.ae_valid hiid] with ω hv he hm
  apply he
  intro m hmn β hβ
  have hmn' : (n:ℝ) ≤ m := by exact_mod_cast hmn
  have hp : 0 ≤ D * ((m:ℝ)/n) := by positivity
  have h := hc (m, ω) β _ m (hv m) (hm m hmn) hp (hl.trans_le hβ.1) (hn.trans hmn')
    (mul_le_mul_of_nonneg_left hβ.1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hβ.2 (Nat.cast_nonneg _))
  have eq : B.energy β Xs (m, ω) - B.approximation β m Xs (m, ω) =
      B.residual β Xs (m, ω) := by
    rw [energy_eq, approximation, B.log_scale (hn'.trans_le hmn')]
    unfold profile Profile.basin Profile.realScore penalty
    dsimp
    ring
  rw [eq] at h
  have hle : 1 ≤ (m:ℝ)/n := (one_le_div (one_pos.trans hn')).mpr hmn'
  refine h.trans ?_
  rw [add_mul]
  refine add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hle)) ?_
  convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ.2 hp)
    zero_le_two using 1
  ring

/-- Keep the penalty at the starting date fixed. A diverging
margin measured in units m/n absorbs all subsequent fluctuations
and changes of logarithmic penalties. -/
theorem future_bound (hiid : IsIIDSample q Xs P)
    (hl : 0 < l) (hu : 0 < u) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    ∀ᶠ x in inProbability P, ∀ m ≥ x.1, ∀ β ∈ Icc l u,
      |B.relativeEnergy β Xs (m, x.2) - B.penalty x.1| ≤ a x.1 * ((m:ℝ)/x.1) := by
  refine eventually_inProbability.mpr fun ε hε => ?_
  obtain ⟨M, hm, hh⟩ := B.future_residual hiid hl hu hε
  let K := |B.lam| + |(B.m : ℝ) - 1|
  have hk : 0 ≤ K := by unfold K; positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hh, ha.eventually_ge_atTop (K + M), hn.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hn).eventually_ge_atTop 1] with n h he hn hl'
  refine le_trans ?_ h
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [B.ae_valid hiid] with ω hv he' hw
  apply he'
  intro m hmn β hβ
  have hh := B.penalty_step hn hl' (Nat.sub_le m n)
  rw [Nat.add_sub_of_le hmn] at hh
  rw [(hv m).relativeEnergy_eq, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add hh (hw m hmn β hβ)).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right he (by positivity))


variable (C : Basin q)

/-- Log posterior odds in favor of C when B pays d extra units of
tempered loss on each observation. Pairwise odds are independent
of all other competing basins. -/
def streamOdds (β : ℝ) (Xs : ℕ → Ω → X) (d : ℝ) (x : ℕ × Ω) :=
  B.energy β Xs x - C.energy β Xs x + x.1 * d

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [MeasurableSpace Ω] in
theorem streamOdds_eq {I : Type*} [Fintype I] [Nonempty I] (D : I → Basin q)
    (i j : I) (β : ℝ) (Xs : ℕ → Ω → X) (v : I → ℝ) (x : ℕ × Ω) :
    log (posterior (fun k => (D k).energy β Xs x + x.1 * β * v k) j /
      posterior (fun k => (D k).energy β Xs x + x.1 * β * v k) i) =
      (D i).streamOdds (D j) β Xs (β * (v i - v j)) x := by
  rw [log_odds, streamOdds]
  ring

/-- Amount of evidence, in log units, that C has yet to make up at n,
before taking the stochastic residual into account. -/
def deficit (d : ℝ) (n : ℕ) := C.penalty n - B.penalty n - n * d

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
/-- Equal reference densities on the data support suffice. Neither
realizability nor integrability of the common log density is needed. -/
theorem stream_identity (hiid : IsIIDSample q Xs P) (hr : B.reference =ᵐ[q] C.reference) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (β d : ℝ), B.streamOdds C β Xs d (n, ω) =
      B.relativeEnergy β Xs (n, ω) - C.relativeEnergy β Xs (n, ω) + n * d := by
  filter_upwards [Coexistence.Window.fit_agrees hiid hr, B.ae_valid hiid, C.ae_valid hiid]
    with ω hw hb hc n β d
  rw [streamOdds, B.energy_eq, C.energy_eq, hw n, (hb n).relativeEnergy_eq,
    (hc n).relativeEnergy_eq]
  dsimp
  ring

private theorem linear_margin {x h k d r z a : ℝ}
    (hx : 0 < x) (hh : h ≤ x) (hk : h ≤ k) (ha : 0 < a)
    (ha' : 4 * a ≤ x * d) (hz : 4 * a < h * d - z - r) :
    r + 2*a*((x+k)/x) < k*d-z := by
  have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*a)
  have h₂ := mul_le_mul_of_nonneg_left
    (show 2*a ≤ x * d by linarith) (sub_nonneg.mpr hk)
  rw [← mul_div_assoc, ← lt_sub_iff_add_lt', div_lt_iff₀ hx]
  linarith only [mul_lt_mul_of_pos_left hz hx, h₁, h₂]

/-- A one-sided transition test with a guarantee of no subsequent
return. The excess evidence at the end of the proposed block and the
drift accumulated by its start must both diverge. The loss gap is
held fixed from n onward on each data stream. -/
theorem no_return (hiid : IsIIDSample q Xs P) (hr : B.reference =ᵐ[q] C.reference)
    (hl : 0 < l) (hu : 0 < u) {H : ℕ → ℕ} {d : ℕ → ℝ}
    (hn : ∀ᶠ n in atTop, H n ≤ n)
    (hd : Tendsto (fun n => n * d n) atTop atTop)
    (hw : Tendsto (fun n => H n * d n - B.deficit C (d n) n) atTop atTop) (r : ℝ) :
    ∀ᶠ x in inProbability P, ∀ k ≥ H x.1, ∀ β ∈ Icc l u,
      r < B.streamOdds C β Xs (d x.1) (x.1+k, x.2) := by
  let a (n : ℕ) := min (n * d n) (H n * d n - B.deficit C (d n) n - r) / 8
  have ht : Tendsto a atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hd.eventually_ge_atTop (8*b), hw.eventually_ge_atTop (8*b+r)] with n h h'
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr (le_min (by linarith) (by linarith))
  have he : ∀ᶠ x in inProbability P, ∀ (n : ℕ) (β t : ℝ),
      B.streamOdds C β Xs t (n, x.2) =
      B.relativeEnergy β Xs (n, x.2) - C.relativeEnergy β Xs (n, x.2) + n * t :=
    eventually_of_ae (.of_forall fun _ => B.stream_identity C hiid hr)
  filter_upwards [B.future_bound hiid hl hu ht, C.future_bound hiid hl hu ht,
    horizon.eventually (ht.eventually_gt_atTop 0), horizon.eventually hn,
    horizon.eventually (eventually_gt_atTop 0), he] with x hb hc ha hn hx he k hk β hβ
  obtain ⟨n, ω⟩ := x
  dsimp only at *
  have hl' : 4 * a n ≤ n * d n ∧ 4 * a n < H n * d n - B.deficit C (d n) n - r := by
    have h : 8 * a n ≤ min (n * d n) (H n * d n - B.deficit C (d n) n - r) := by
      unfold a
      exact le_of_eq (mul_div_cancel₀ _ (by norm_num))
    rw [le_min_iff] at h
    constructor <;> linarith only [ha, h.1, h.2]
  have h := linear_margin (by exact_mod_cast hx : 0 < (n:ℝ)) (by exact_mod_cast hn :
    (H n:ℝ) ≤ n) (by exact_mod_cast hk : (H n:ℝ) ≤ k) ha hl'.1 hl'.2
  have h₁ := (abs_le.mp (hb _ (Nat.le_add_right n k) _ hβ)).1
  have h₂ := (abs_le.mp (hc _ (Nat.le_add_right n k) _ hβ)).2
  rw [he]
  unfold deficit at h
  push_cast at h₁ h₂ ⊢
  linarith only [h, h₁, h₂]


/-- With a fixed positive charge, eventual selection is almost sure.
The full-probability set works for all positive charges and powers at
once, even when the reference log density has no finite first moment. -/
theorem stream_diverges (hiid : IsIIDSample q Xs P) (hr : B.reference =ᵐ[q] C.reference) :
    ∀ᵐ ω ∂P, ∀ β > (0 : ℝ), ∀ d > (0 : ℝ),
      Tendsto (fun n => B.streamOdds C β Xs d (n, ω)) atTop atTop := by
  let fee (j : ℕ) := 1 / ((j:ℝ) + 1)
  have hp (j) : 0 < fee j := by unfold fee; positivity
  have he (j : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ β ∈ Icc (fee j) (j+1:ℝ),
      (j:ℝ) < B.streamOdds C β Xs (fee j) (m, ω) := by
    have hn := tendsto_natCast_atTop_atTop (R := ℝ)
    have hd := hn.atTop_mul_const (hp j)
    have ht : Tendsto (fun n : ℕ => (0:ℕ) * fee j - B.deficit C (fee j) n) atTop atTop := by
      refine Profile.gap_of_linear hn ?_ (hp j)
      have h₁ : Tendsto (fun n => B.penalty n / n) atTop (𝓝 0) := Profile.penalty_div ..
      have h₂ : Tendsto (fun n => C.penalty n / n) atTop (𝓝 0) := Profile.penalty_div ..
      have h := (tendsto_const_nhds (x := fee j)).sub (h₂.sub h₁)
      rw [sub_zero, sub_zero] at h
      refine h.congr' ?_
      filter_upwards [hn.eventually_gt_atTop 0] with n hn'
      unfold deficit
      push_cast
      field_simp
      ring
    have hh := B.no_return C hiid hr (hp j) (show 0 < (j+1:ℝ) by positivity)
      (H := fun _ => 0) (d := fun _ => fee j) (.of_forall fun _ => Nat.zero_le _) hd ht (j:ℝ)
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
    obtain ⟨n, h⟩ := (eventually_inProbability.mp hh _ hε).exists
    rw [zero_add]
    refine (measureReal_mono ?_).trans h
    intro ω hω hw
    apply hω
    filter_upwards [eventually_ge_atTop n] with m hm β hβ
    simpa only [Nat.add_sub_of_le hm] using hw (m-n) (Nat.zero_le _) β hβ
  filter_upwards [ae_all_iff.mpr he] with ω hw β hβ d hd
  refine tendsto_atTop.mpr fun a => ?_
  have hf : Tendsto fee atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨j, h₁, h₂, h₃, h₄⟩ := ((hn.eventually_ge_atTop a).and
    ((hn.eventually_ge_atTop β).and ((hf.eventually_lt_const hβ).and
      (hf.eventually_lt_const hd)))).exists
  filter_upwards [hw j] with n h
  refine h₁.trans ((h β ⟨h₃.le, h₂.trans (le_add_of_nonneg_right zero_le_one)⟩).le.trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₄.le (Nat.cast_nonneg n))

end Rati.SLT.Phase.Basin
