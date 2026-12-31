/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PositiveTurnover
import RatiSLT.Analytic.SquareLaw

/-!
# Absolute continuity of the limit of cumulative KL

A statistic which is exactly stationary over short relative time
windows, with high probability, has a useful regularity property.
If it has a square-root scaling limit, this law is close to its small
dilations in total variation. Away from zero this implies absolute
continuity by Fubini. A coupled subsequence proves the variation
bound for arbitrary Borel tests.

The regret of an empirical leader has such pauses. Two distinct
scores typically stay strictly ordered across the whole window by
the CLT and a maximal inequality. Duplicates incur no cost. Apply the
zero-atom criterion to get absolute continuity on the entire line.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Sequential Learning

variable {Ω E X : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure E} [IsProbabilityMeasure Q]
  {q : Measure X} [IsProbabilityMeasure q] {Xs : ℕ → Ω → X}
  {hiid : IsIIDSample q Xs P}

namespace Dilation

variable {S Y : ℕ → Ω → ℝ} {Z : E → ℝ} {A : Set ℝ}

/-- Exact agreement on a short relative interval with high probability. -/
def Pauses (P : Measure Ω) [IsProbabilityMeasure P] (S : ℕ → Ω → ℝ) :=
  ∀ r t : ℕ → ℕ, Tendsto r atTop atTop →
    Tendsto (fun n => (t n : ℝ) / r n) atTop (𝓝 0) →
    ∀ᶠ x in inProbability P, S (r x.1) x.2 = S (r x.1 + t x.1) x.2

theorem Pauses.uniform (h : Pauses P S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ δ*n →
      P.real {ω | S n ω ≠ S (n+k) ω} ≤ ε := by
  by_contra! hf
  have hu (j : ℕ) : ∃ n ≥ j, ∃ k : ℕ, (k : ℝ) ≤ 1/(j+1 : ℝ)*n ∧
      ε < P.real {ω | S n ω ≠ S (n+k) ω} :=
    ((hf (1/(j+1 : ℝ)) (by positivity)).and_eventually (eventually_ge_atTop j)).exists.imp
      fun _ he => he.symm
  choose r hr t ht hh using hu
  have ha : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  have hb : Tendsto (fun n => (t n : ℝ) / r n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ha.eventually_gt_atTop 0] with j hj
    exact (div_le_iff₀ (by positivity)).mpr (ht j)
  obtain ⟨j,hj⟩ := (eventually_inProbability.mp (h r t ha hb) _ hε).exists
  exact (hh j).not_ge hj

/-- A null set misses almost all dilations of almost every nonzero
value, and therefore almost every dilation of any given such law. -/
theorem avoid (hz : Measurable Z) (hA : MeasurableSet A) (hv : volume A = 0)
    (h0 : ∀ᵐ z ∂Q, Z z ≠ 0) :
    ∀ᵐ t : ℝ, ∀ᵐ z ∂Q, t * Z z ∉ A := by
  refine (Measure.ae_ae_comm (p := fun z t => t * Z z ∉ A)
    ((measurable_snd.mul (hz.comp measurable_fst)) hA).compl).mp ?_
  filter_upwards [h0] with z he
  rw [ae_iff]
  simpa only [not_not,preimage, hv, mul_zero] using Real.volume_preimage_mul_right he A

/-- Jointly extract a pair of limit copies from two dates. -/
theorem couple (hs : Second P Y)
    (ht : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∃ (ρ : ProbabilityMeasure (ℝ × ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoInDistribution (fun n ω => (Y (φ n) ω, Y (m (φ n)) ω)) atTop id
        (fun _ => P) (ρ : Measure (ℝ × ℝ)) ∧
      (ρ : Measure (ℝ × ℝ)).map Prod.fst = Q.map Z ∧
      (ρ : Measure (ℝ × ℝ)).map Prod.snd = Q.map Z := by
  let F n ω := (Y n ω,Y (m n) ω)
  have ha (n) : AEMeasurable (F n) P :=
    (ht.forall_aemeasurable n).prodMk (ht.forall_aemeasurable (m n))
  obtain ⟨C,hC⟩ := hs
  let U n ω := 2 + Y n ω ^ 2 + Y (m n) ω ^ 2
  have hu (n) : Integrable (U n) P := ((integrable_const _).add
    (hC n).1.integrable_sq).add (hC (m n)).1.integrable_sq
  have hg (n ω) : ‖F n ω‖ ≤ U n ω := by
    simp only [F,U,Prod.norm_def,Real.norm_eq_abs]
    have he (x : ℝ) : |x| ≤ 1 + x^2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩
    exact max_le (by nlinarith [he (Y n ω)]) (by nlinarith [he (Y (m n) ω)])
  have hi (n) : Integrable (fun ω => ‖F n ω‖) P :=
    ((hu n).mono' (ha n).aestronglyMeasurable (.of_forall (hg n))).norm
  have hb (n) : ∫ ω, ‖F n ω‖ ∂P ≤ 2+C+C := by
    refine (integral_mono (hi n) (hu n) (hg n)).trans ?_
    unfold U
    have hu' : Integrable (fun ω => 2 + Y n ω ^ 2) P :=
      (integrable_const _).add (hC n).1.integrable_sq
    rw [integral_add hu'
      (hC (m n)).1.integrable_sq,integral_add (integrable_const _) (hC n).1.integrable_sq,
      integral_const,probReal_univ,one_smul]
    exact add_le_add (add_le_add le_rfl (hC n).2) (hC (m n)).2
  obtain ⟨ρ,_,φ,hφ,hρ⟩ := (Grid.compact ha hi hb).tendsto_subseq
    (x := fun n => Grid.push (ha n)) (fun n => subset_closure (mem_range_self n))
  have hf := (Grid.weak_id (fun n => ha (φ n)) ρ).mpr hρ
  exact ⟨ρ,φ,hφ,hf,tendstoInDistribution_unique _ (hf.continuous_comp continuous_fst)
    (Blocks.along ht hφ.tendsto_atTop),tendstoInDistribution_unique _
    (hf.continuous_comp continuous_snd) (Blocks.along ht (hm.comp hφ.tendsto_atTop))⟩

/-- Weak convergence of a pair transfers a bound on the probability
of disagreement even when the scale varies with the sample size. -/
theorem disagreement {F : ℕ → Ω → ℝ × ℝ} {ρ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ρ] {c : ℕ → ℝ} {t ε : ℝ}
    (ht : TendstoInDistribution F atTop id (fun _ => P) ρ)
    (hc : Tendsto c atTop (𝓝 t)) (hε : 0 ≤ ε)
    (hb : ∀ᶠ n in atTop, P.real {ω | (F n ω).1 ≠ c n * (F n ω).2} ≤ ε) :
    ρ {z | z.1 ≠ t * z.2} ≤ ENNReal.ofReal ε := by
  have hu : TendstoInMeasure P (fun n _ => c n) atTop (fun _ => t) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => hc)
  let g (z : (ℝ × ℝ) × ℝ) := (z.1.1,z.2 * z.1.2)
  have hg : Continuous g := by unfold g; fun_prop
  have hw := ht.continuous_comp_prodMk_of_tendstoInMeasure_const hg hu
    (fun _ => aemeasurable_const)
  let U := {z : ℝ × ℝ | z.1 ≠ z.2}
  have ho : IsOpen U := isOpen_ne_fun continuous_fst continuous_snd
  have he := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw.tendsto ho
  change ρ.map (fun z => g (id z,t)) U ≤
    liminf (fun n => P.map (fun ω => g (F n ω,c n)) U) atTop at he
  rw [Measure.map_apply_of_aemeasurable hw.aemeasurable_limit ho.measurableSet] at he
  refine he.trans (liminf_le_of_frequently_le ?_)
  apply Eventually.frequently
  filter_upwards [hb] with n hn
  rw [Measure.map_apply_of_aemeasurable (hw.forall_aemeasurable n) ho.measurableSet]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε).mpr hn

/-- Variation estimate. A quiet stretch spanning a fraction δ of
the initial horizon compares the limit to all dilations from 1 to
the square root of 1 + δ. -/
theorem Pauses.variation (h : Pauses P S)
    (hs : Second P (fun n ω => S n ω / √n))
    (ht : TendstoInDistribution (fun n ω => S n ω / √n) atTop Z (fun _ => P) Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (1 : ℝ), ∀ t ∈ Ioo 1 δ, ∃ ρ : ProbabilityMeasure (ℝ × ℝ),
      (ρ : Measure (ℝ × ℝ)).map Prod.fst = Q.map Z ∧
      (ρ : Measure (ℝ × ℝ)).map Prod.snd = Q.map Z ∧
      (ρ : Measure (ℝ × ℝ)) {z | z.1 ≠ t * z.2} ≤ ENNReal.ofReal ε := by
  obtain ⟨u,hu,hU⟩ := h.uniform hε
  refine ⟨√(1+u),(lt_sqrt zero_le_one).mpr (by linarith),?_⟩
  rintro t ⟨ht₁,ht₂⟩
  have hp : 0 < t := by linarith
  have ht₃ : t^2 ≤ 1+u := (lt_sqrt hp.le).mp ht₂ |>.le
  let m (n : ℕ) := ⌊t^2 * n⌋₊
  have h₀ (n : ℕ) : n ≤ m n := Nat.le_floor
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ ht₁.le))
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono h₀ tendsto_id
  let c n := √(m n) / √n
  have hc : Tendsto c atTop (𝓝 t) := by
    have hh := ((tendsto_nat_floor_mul_div_atTop (sq_nonneg t)).comp
      tendsto_natCast_atTop_atTop).sqrt
    rw [sqrt_sq hp.le] at hh
    exact hh.congr fun n => Real.sqrt_div (Nat.cast_nonneg _) _
  obtain ⟨ρ,φ,hφ,hρ,ha,hb⟩ := couple hs ht hm
  refine ⟨ρ,ha,hb,disagreement hρ (hc.comp hφ.tendsto_atTop) hε.le ?_⟩
  refine hφ.tendsto_atTop.eventually (p := fun n => P.real
    {ω | S n ω / √n ≠ c n * (S (m n) ω / √(m n))} ≤ ε) ?_
  filter_upwards [hU,eventually_gt_atTop 0] with n hn hn'
  have hu' : (↑(m n - n) : ℝ) ≤ u * n := by
    rw [Nat.cast_sub (h₀ n)]
    have hmn : (m n : ℝ) ≤ t^2 * n := Nat.floor_le (by positivity)
    linarith [mul_le_mul_of_nonneg_right ht₃ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have he := hn _ hu'
  rw [Nat.add_sub_of_le (h₀ n)] at he
  refine (measureReal_mono ?_).trans he
  have hm' : 0 < m n := hn'.trans_le (h₀ n)
  intro ω hω he
  apply hω
  change S n ω / √n = √(m n) / √n * (S (m n) ω / √(m n))
  rw [show S n ω = S (m n) ω from he]
  field_simp

/-- A statistic with such pauses and a nonzero scaling limit has an
absolutely continuous limiting law. -/
theorem Pauses.density (h : Pauses P S)
    (hs : Second P (fun n ω => S n ω / √n))
    (ht : TendstoInDistribution (fun n ω => S n ω / √n) atTop Z (fun _ => P) Q)
    (hz : Measurable Z) (h0 : ∀ᵐ z ∂Q, Z z ≠ 0) : Q.map Z ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hv => ?_
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  obtain ⟨δ,hδ,hu⟩ := h.variation hs ht hε
  obtain ⟨t,ht',ha⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hδ)).ne'
    (ae_restrict_of_ae (avoid hz hA hv h0))
  obtain ⟨ρ,h₁,h₂,hb⟩ := hu t ht'
  let F := (fun x => t * x) ⁻¹' A
  have hm : MeasurableSet F := (measurable_const.mul measurable_id) hA
  have hF : (ρ : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' F) = 0 := by
    rw [← Measure.map_apply measurable_snd hm,h₂,Measure.map_apply hz hm]
    simpa only [F,preimage,mem_ofPred_eq,not_not] using ae_iff.mp ha
  rw [zero_add,measureReal_def,← ENNReal.le_ofReal_iff_toReal_le
    (measure_ne_top _ _) hε.le,← h₁,Measure.map_apply measurable_fst hA]
  refine le_trans (measure_mono (t := {z : ℝ × ℝ | z.1 ≠ t * z.2} ∪ Prod.snd ⁻¹' F) ?_)
    ((measure_union_le _ _).trans ?_)
  · rintro z hz'
    rcases ne_or_eq z.1 (t * z.2) with he|he
    · exact Or.inl he
    exact Or.inr (show t * z.2 ∈ A from he ▸ (show z.1 ∈ A from hz'))
  rw [hF,add_zero]
  exact hb

end Dilation

section Windows

open Stream.LIL Grid

variable {f : X → ℝ} {r t : ℕ → ℕ}
  {I : Type*} [Fintype I] [Nonempty I] {G : X → I → ℝ}

/-- Largest absolute change from date r through date r+t. -/
def swing (f : X → ℝ) (Xs : ℕ → Ω → X) (r t : ℕ) (ω : Ω) :=
  (Finset.range (t+1)).sup' (by simp) fun j =>
    |total f j (Blocks.data Xs r ω)|

theorem swing_small (hf : Score q f) (hiid : IsIIDSample q Xs P)
    (hr : Tendsto r atTop atTop)
    (ht : Tendsto (fun n => (t n : ℝ) / r n) atTop (𝓝 0)) :
    Tendsto (fun x => swing f Xs (r x.1) (t x.1) x.2 / √(r x.1))
      (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_inProbability.mpr fun δ hδ => ?_
  let a n := ε/4 * √(r n)
  have hl : Tendsto (fun n => (t n : ℝ) * cross q f f / (a n)^2) atTop (𝓝 0) := by
    have hu := (ht.mul_const (cross q f f)).div_const ((ε/4)^2)
    rw [zero_mul,zero_div] at hu
    refine hu.congr fun n => ?_
    unfold a
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    ring
  filter_upwards [hl.eventually_le_const (half_pos hδ),
    hl.eventually_le_const (by norm_num : (0:ℝ) < 1 / 2),
    hr.eventually_gt_atTop 0] with n hn hk hp
  have ha : 0 < a n := by unfold a; positivity
  have hc := hf.maximal ha hk
  let A := {z : ℕ → X | ¬ ∀ j ≤ t n, |total f j z| ≤ 2 * a n}
  have hm : MeasurableSet A := by
    change MeasurableSet {z | ∀ j ≤ t n, |total f j z| ≤ 2 * a n}ᶜ
    apply MeasurableSet.compl
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_total hf.measurable j).abs measurable_const
  have hw := (Blocks.preserves hiid (r n)).measureReal_preimage hm.nullMeasurableSet
  refine le_trans (measureReal_mono ?_) (hw.trans_le (hc.trans (by linarith)))
  intro ω hω hgood
  apply hω
  have hsp : 0 ≤ swing f Xs (r n) (t n) ω :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |total f j (Blocks.data Xs (r n) ω)|)
      (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hsp (sqrt_nonneg _)),
    div_lt_iff₀ (by positivity)]
  have hb : swing f Xs (r n) (t n) ω ≤ 2*a n :=
    Finset.sup'_le _ _ fun j hj => hgood j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  exact hb.trans_lt (by unfold a; nlinarith [show 0 < ε * √(r n) by positivity])

omit [Fintype I] [Nonempty I] in
theorem Grid.FairScores.stable (hf : FairScores q G) (hiid : IsIIDSample q Xs P)
    (hr : Tendsto r atTop atTop)
    (ht : Tendsto (fun n => (t n : ℝ) / r n) atTop (𝓝 0)) (i j : I) :
    ∀ᶠ x in inProbability P, ∀ k ≤ t x.1,
      (scores G Xs (r x.1 + k) x.2 i ≤ scores G Xs (r x.1 + k) x.2 j ↔
       scores G Xs (r x.1) x.2 i ≤ scores G Xs (r x.1) x.2 j) := by
  by_cases he : (fun x => G x i) =ᵐ[q] fun x => G x j
  · have hh : ∀ᵐ ω ∂P, ∀ k, G (Xs k ω) i = G (Xs k ω) j :=
      ae_all_iff.mpr fun k => (hiid.measurePreserving k).quasiMeasurePreserving.ae he
    refine eventually_of_ae (.of_forall fun n => hh.mono fun ω hw k _ => ?_)
    simp only [scores,Finset.sum_apply,hw,le_refl]
  let f x := G x i - G x j
  have hu : Score q f := by
    obtain ⟨hm,h₂,h₀⟩ := hf.diff i j
    exact ⟨hm,h₂,h₀⟩
  have hl := hf.separated hiid i j he hr _ (swing_small hu hiid hr ht)
  filter_upwards [hl,horizon.eventually (hr.eventually_gt_atTop 0)] with ⟨n,ω⟩ hh hn k hk
  change swing f Xs (r n) (t n) ω / √(r n) <
    |(scores G Xs (r n) ω i - scores G Xs (r n) ω j) / √(r n)| at hh
  change 0 < r n at hn
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_lt_div_iff_of_pos_right (by positivity)] at hh
  have hx : |total f k (Blocks.data Xs (r n) ω)| <
      |scores G Xs (r n) ω i - scores G Xs (r n) ω j| :=
    lt_of_le_of_lt (Finset.le_sup' (fun k => |total f k (Blocks.data Xs (r n) ω)|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) hh
  have hs : scores G Xs (r n + k) ω i - scores G Xs (r n + k) ω j =
      scores G Xs (r n) ω i - scores G Xs (r n) ω j + total f k (Blocks.data Xs (r n) ω) := by
    simp only [scores,Finset.sum_apply,Finset.sum_range_add,total,Blocks.data,f,
      Finset.sum_sub_distrib]
    ring
  simp only
  have h₀ := abs_nonneg (total f k (Blocks.data Xs (r n) ω))
  rcases le_total (scores G Xs (r n) ω j) (scores G Xs (r n) ω i) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hx
    constructor <;> intro hy <;> linarith [neg_le_abs (total f k (Blocks.data Xs (r n) ω))]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hx
    constructor <;> intro hy <;> linarith [le_abs_self (total f k (Blocks.data Xs (r n) ω))]

end Windows

open Grid

variable {I : Type*} [Fintype I] [Nonempty I] {D : I → Basin q} {a : I}
  {b : ℕ → Ω → ProbDist I ℝ} {β : ℝ} {ν : ProbabilityMeasure (State I)}

omit [Nonempty I] in
/-- Every sufficiently short deterministic interval has, with high
probability, no change in the ordering of cumulative optimal scores.
Every leader allocation then has zero regret increment throughout. -/
theorem Follows.pauses (h : Follows D a hiid b)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    Dilation.Pauses P (switchingCost D a Xs b) := by
  intro r t hr ht
  have hs := (fair_optimal D a hi h₂).stable hiid hr ht
  have h₁ : ∀ᶠ x in inProbability P, ∀ n j, b n x.2 j ≠ 0 →
      j ∈ tied D a ∧ fitLog D Xs n x.2 j = bestLog D a Xs n x.2 :=
    eventually_of_ae (.of_forall fun _ => h.support)
  have hv := eventually_all.mpr fun i => eventually_all.mpr fun j => hs i j
  filter_upwards [h₁,hv] with ⟨n,ω⟩ hw hu
  have hc (k : ℕ) (hk : k < t n) :
      switchingCost D a Xs b (r n + k + 1) ω = switchingCost D a Xs b (r n + k) ω := by
    let l := r n + k
    have he : ∑ i, b l ω i * (D i).reference (Xs l ω) =
        bestLog D a Xs (l+1) ω - bestLog D a Xs l ω := by
      refine (Finset.sum_congr (s₂ := Finset.univ) rfl (g := fun i => b l ω i *
        (bestLog D a Xs (l+1) ω - bestLog D a Xs l ω)) (fun i _ => ?_)).trans ?_
      · by_cases hb : b l ω i = 0
        · simp [hb]
        obtain ⟨hit,hg⟩ := hw l i hb
        have he' : bestLog D a Xs (l+1) ω = fitLog D Xs (l+1) ω i := by
          apply le_antisymm _ (Finset.le_sup' _ hit)
          refine Finset.sup'_le _ _ fun j hj => ?_
          have hu' := (hu j i (k+1) hk).trans (hu j i k hk.le).symm
          simp only [optimal_sum,hj,hit,↓reduceIte,sub_le_sub_iff_right] at hu'
          exact hu'.mpr ((Finset.le_sup' (fitLog D Xs l ω) hj).trans_eq hg.symm)
        rw [he',← hg,fitLog,fitLog,Finset.sum_range_succ,add_sub_cancel_left]
      · rw [← Finset.sum_mul,(b l ω).sum_eq_one,one_mul]
    simp only [switchingCost,Finset.sum_range_succ]
    rw [he]
    ring
  change switchingCost D a Xs b (r n) ω = switchingCost D a Xs b (r n + t n) ω
  suffices ∀ j ≤ t n, switchingCost D a Xs b (r n) ω =
      switchingCost D a Xs b (r n + j) ω from this _ le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (hc j hj).symm

/-- Under a genuine conflict of optimal references, the limiting
posterior KL law has a Lebesgue density in any dimension. -/
theorem turnover_density (hν : Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hconf : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    (ν : Measure (State I)).map shortfall ≪ volume := by
  have h := follows_leaders D a hiid
  exact (h.pauses hi h₂).density (h.budget hi h₂).1 (h.regret_limit hν hi h₂)
    continuous_shortfall.measurable ((shortfall_positive hν hiid hi h₂ hconf).mono
      fun _ hz => hz.ne')

end Rati.SLT.Phase.Basin.Ensemble
