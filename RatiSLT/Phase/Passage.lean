/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Pathwise

/-!
# Repeated crossings on a single iid stream

A vanishing probability at each fixed date does not exclude visits
at arbitrarily late random dates. We force the reference contrast
through an entire window, while keeping *all* standardized counts
bounded throughout the crossing. Thus free-energy remainders can be
kept bounded even on these selected subsequences.

Adjacent independent blocks have a positive limiting probability
of a large swing. A maximal estimate keeps the budget on the
whole interval. Hewitt–Savage makes the joint event recur almost
surely. Dependence between different block lengths is unrestricted.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory ProbabilityTheory Set Real Topology SingularLearningTheory
open scoped NNReal ENNReal ProbabilityTheory

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X}

namespace Stream

/-- A positive *inner* probability along arbitrarily late dates
suffices. No measurability or independence in the date index is needed.
The events may involve whole blocks of future dates. -/
theorem recurrent (A : ℕ → Set (ℕ → X))
    (hi : ∀ e k, FixesTail e k → ∀ ω, ∀ᶠ n in atTop, ω ∘ e ∈ A n ↔ ω ∈ A n)
    {δ : ℝ} (hd : δ < 1) (hp : ∃ᶠ n in atTop, (law q).real (A n)ᶜ ≤ δ) :
    ∀ᵐ ω ∂law q, ∃ᶠ n in atTop, ω ∈ A n := by
  let S (k : ℕ) := {ω | ∀ n ≥ k, ω ∉ A n}
  have hm : Monotone S :=
    fun _ _ h _ hw n hn => hw n (h.trans hn)
  have hδ := measureReal_nonneg.trans hp.exists.choose_spec
  rw [ae_iff]
  simp only [not_frequently]
  refine (zero_one q _ ?_).resolve_right ?_
  · intro e k he ω hω
    change ∀ᶠ n in atTop, ω ∘ e ∉ A n
    filter_upwards [hi e k he ω, hω] with n hn hn' using mt hn.mp hn'
  intro he
  have hs : {ω | ∀ᶠ n in atTop, ω ∉ A n} ⊆ ⋃ k, S k :=
    fun _ h => mem_iUnion.mpr (eventually_atTop.mp h)
  have hu := measure_mono (μ := law q) hs
  rw [he, hm.measure_iUnion] at hu
  refine (not_le.mpr (show ENNReal.ofReal δ < 1 by
    exact ENNReal.ofReal_lt_one.mpr hd)) (hu.trans (iSup_le fun k => ?_))
  obtain ⟨n, hn, hk⟩ := (hp.and_eventually (eventually_ge_atTop k)).exists
  rw [← ofReal_measureReal, ENNReal.ofReal_le_ofReal_iff hδ]
  exact (measureReal_mono (show S k ⊆ (A n)ᶜ from fun _ h => h n hk)).trans hn

theorem Symmetric.recurrent {V : Type*} {Y : ℕ × (ℕ → X) → V} (h : Symmetric Y)
    (p : ℕ → V → Prop) {δ : ℝ} (hd : δ < 1)
    (hp : ∃ᶠ n in atTop, (law q).real {ω | ¬ p n (Y (n, ω))} ≤ δ) :
    ∀ᵐ ω ∂law q, ∃ᶠ n in atTop, p n (Y (n, ω)) := by
  refine Stream.recurrent (fun n => {ω | p n (Y (n, ω))}) ?_ hd hp
  intro e k he ω
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [h n e (fun i hi => he i (hn.trans hi)) (ω ∘ e) ω
    (fun _ _ => rfl)]

end Stream

namespace Walk

/-- The contrast walk before division by sample size. -/
def sum (f : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, f (Xs i ω)

def scaled (f : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) := (√n)⁻¹ * sum f Xs n ω

variable {f : X → ℝ}

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable (hf : Measurable f) (hiid : IsIIDSample q Xs P) (n : ℕ) :
    Measurable (scaled f Xs n) := by
  unfold scaled sum
  exact (Finset.measurable_fun_sum _ (fun i _ =>
    hf.comp (hiid.measurePreserving i).measurable)).const_mul _

omit [IsProbabilityMeasure q] in
theorem gaussian (hf : Measurable f) (h₂ : MemLp f 2 q) (h₀ : ∫ x, f x ∂q = 0)
    (hiid : IsIIDSample q Xs P) :
    TendstoInDistribution (scaled f Xs) atTop id (fun _ => P)
      (gaussianReal 0 Var[f; q].toNNReal) := by
  have h := centered_clt hf h₂ hiid
  simp only [h₀, mul_zero, sub_zero] at h
  exact h

omit [IsProbabilityMeasure q] in
/-- A nonempty open interval has positive limiting probability. -/
theorem window (hf : Measurable f) (h₂ : MemLp f 2 q) (h₀ : ∫ x, f x ∂q = 0)
    (hv : 0 < Var[f; q]) (hiid : IsIIDSample q Xs P)
    {a b : ℝ} (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ P.real (scaled f Xs n ⁻¹' Ioo a b) := by
  let v := Var[f; q].toNNReal
  have hv' : v ≠ 0 := (toNNReal_pos.mpr hv).ne'
  let μ := gaussianReal 0 v
  have h := gaussian hf h₂ h₀ hiid
  have he : (μ.map id) (frontier (Ioo a b)) = 0 := by
    rw [Measure.map_id, frontier_Ioo hab]
    exact gaussianReal_absolutelyContinuous _ hv'
      (((Set.finite_singleton b).insert a).measure_zero volume)
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.tendsto (E := Ioo a b) he
  change Tendsto (fun n => (P.map (scaled f Xs n)) (Ioo a b)) atTop
    (𝓝 ((μ.map id) (Ioo a b))) at ht
  rw [Measure.map_id] at ht
  have hp : 0 < (μ (Ioo a b)).toReal := by
    refine ENNReal.toReal_pos (fun hz => ?_) (measure_ne_top _ _)
    have h₁ := gaussianReal_absolutelyContinuous' 0 hv' hz
    rw [Real.volume_Ioo] at h₁
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h₁
  refine ⟨_, half_pos hp, ?_⟩
  have hh := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  filter_upwards [hh.eventually (lt_mem_nhds (half_lt_self hp))] with n hn
  simpa only [Function.comp_apply, Measure.map_apply (measurable hf hiid n) measurableSet_Ioo,
    measureReal_def] using hn.le


omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
/-- Adjacent sums use disjoint blocks. -/
theorem split (hf : Measurable f) (hiid : IsIIDSample q Xs P) (n : ℕ) :
    IndepFun (scaled f Xs n) (scaled f (fun i => Xs (n + i)) n) P := by
  let S := Finset.range n
  let T := Finset.Ico n (n + n)
  have hd : Disjoint S T := Finset.disjoint_left.mpr
    fun _ hi hj => (Finset.mem_range.mp hi).not_ge (Finset.mem_Ico.mp hj).1
  let F (s : Finset ℕ) (z : s → X) := (√n)⁻¹ * ∑ i, f (z i)
  have hm (s) : Measurable (F s) := by unfold F; fun_prop
  have h := (hiid.indep.indepFun_finset S T hd
    (fun i => (hiid.measurePreserving i).measurable)).comp (hm S) (hm T)
  have hs (s : Finset ℕ) : F s ∘ (fun ω i => Xs i ω) =
      fun ω => (√n)⁻¹ * ∑ i ∈ s, f (Xs i ω) := by
    funext ω
    simp only [F, Function.comp_apply, Finset.sum_coe_sort s (fun i => f (Xs i ω))]
  have ht : (fun ω => (√n)⁻¹ * ∑ i ∈ T, f (Xs i ω)) = scaled f (fun i => Xs (n + i)) n := by
    funext ω
    rw [Finset.sum_Ico_eq_sub _ (Nat.le_add_right n n), Finset.sum_range_add, add_sub_cancel_left]
    rfl
  rw [hs, hs, ht] at h
  exact h

/-- A swing larger than the square-root scale, with positive inner
probability uniformly at all sufficiently late block sizes. -/
theorem swing (hf : Measurable f) (h₂ : MemLp f 2 q) (h₀ : ∫ x, f x ∂q = 0)
    (hv : 0 < Var[f; q]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (Stream.law q).real
      {ω | ¬ (sum f Stream.obs n ω < -√n ∧ √(2 * n : ℕ) < sum f Stream.obs (2 * n) ω)} ≤ 1 - δ := by
  let μ := Stream.law q
  have h := Stream.iid q
  obtain ⟨a, ha, hA⟩ := window hf h₂ h₀ hv h (show (-2:ℝ) < -1 by norm_num)
  obtain ⟨b, hb, hB⟩ := window hf h₂ h₀ hv h (show (4:ℝ) < 5 by norm_num)
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  filter_upwards [hA, hB, eventually_gt_atTop 0] with n hn hn' hN
  let shift (ω : ℕ → X) (i : ℕ) := ω (n + i)
  have hi : IsIIDSample q (fun i => Stream.obs (n + i)) μ :=
    ⟨fun i => h.measurePreserving _, h.indep.precomp (g := fun i => n + i) (add_right_injective _)⟩
  have hm : MeasurePreserving shift μ μ := Stream.preserving hi
  let A := scaled f Stream.obs n ⁻¹' Ioo (-2) (-1)
  let B := scaled f Stream.obs n ⁻¹' Ioo 4 5
  have hAm : MeasurableSet A := (measurable hf h n) measurableSet_Ioo
  have hBm : MeasurableSet B := (measurable hf h n) measurableSet_Ioo
  have hs : μ.real (A ∩ shift ⁻¹' B) = μ.real A * μ.real B := by
    rw [← hm.measureReal_preimage hBm.nullMeasurableSet]
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal ((split hf h n).measure_inter_preimage_eq_mul _ _
      measurableSet_Ioo measurableSet_Ioo)
  refine (measureReal_mono (s₂ := (A ∩ shift ⁻¹' B)ᶜ) ?_).trans ?_
  · intro ω hω hx
    have hp : 0 < √(n:ℝ) := by positivity
    have h₁ : (√n)⁻¹ * sum f Stream.obs n ω ∈ Ioo (-2:ℝ) (-1) := hx.1
    have h₂' : (√n)⁻¹ * sum f Stream.obs n (shift ω) ∈ Ioo (4:ℝ) 5 := hx.2
    rw [inv_mul_eq_div, mem_Ioo, lt_div_iff₀ hp, div_lt_iff₀ hp] at h₁ h₂'
    refine hω ⟨by linarith [h₁.2], ?_⟩
    have he : sum f Stream.obs (2 * n) ω =
        sum f Stream.obs n ω + sum f Stream.obs n (shift ω) := by
      unfold sum
      rw [two_mul, Finset.sum_range_add]
      rfl
    have hl : √(↑(2 * n) : ℝ) ≤ 2 * √n := by
      push_cast
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right (by norm_num) hp.le
    linarith [h₁.1, h₂'.1]
  · rw [measureReal_compl (hAm.inter (hm.measurable hBm)), probReal_univ, hs]
    exact sub_le_sub_left (mul_le_mul hn hn' hb.le measureReal_nonneg) _


/-- Infinitely many crossings of the whole window from −√n to √n
with a single bound on the auxiliary statistic throughout the block. -/
def Crossings (S D : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ᶠ n in atTop, (S n < -√n ∧ √(2 * n : ℕ) < S (2 * n)) ∧
    ∀ k ∈ Icc n (2 * n), D k ≤ C

theorem controlled (hf : Measurable f) (h₂ : MemLp f 2 q) (h₀ : ∫ x, f x ∂q = 0)
    (hv : 0 < Var[f; q]) (D : ℕ → (ℕ → X) → ℝ)
    (hs : Stream.Symmetric fun x => D x.1 x.2)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop,
      (Stream.law q).real {ω | ∃ k ∈ Icc n (2 * n), C ≤ D k ω} ≤ ε) :
    ∃ C : ℝ, ∀ᵐ ω ∂Stream.law q,
      Crossings (fun n => sum f Stream.obs n ω) (fun n => D n ω) C := by
  obtain ⟨δ, hd, hp⟩ := swing hf h₂ h₀ hv
  obtain ⟨C, hc⟩ := ht _ (half_pos hd)
  let T (n : ℕ) (ω : ℕ → X) :=
    sum f Stream.obs n ω < -√n ∧ √(2 * n : ℕ) < sum f Stream.obs (2 * n) ω
  refine ⟨C, Stream.recurrent
    (fun n => {ω | T n ω ∧ ∀ k ∈ Icc n (2 * n), D k ω ≤ C}) ?_
    (show 1 - δ / 2 < 1 by linarith) ?_⟩
  · intro e m hm ω
    have h (n : ℕ) (hn : m ≤ n) : sum f Stream.obs n (ω ∘ e) = sum f Stream.obs n ω :=
      Stream.sum_symmetric f n e (fun i hi => hm i (hn.trans hi)) _ _ (fun _ _ => rfl)
    have g (n : ℕ) (hn : m ≤ n) : D n (ω ∘ e) = D n ω :=
      hs n e (fun i hi => hm i (hn.trans hi)) _ _ (fun _ _ => rfl)
    filter_upwards [eventually_ge_atTop m] with n hn
    simp only [T, h n hn, h (2 * n) (by omega)]
    exact and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => by
      rw [g k (hn.trans hk.1)]
  · refine Eventually.frequently ?_
    filter_upwards [hp, hc] with n hn hn'
    refine (measureReal_mono (s₂ := {ω | ¬T n ω} ∪
      {ω | ∃ k ∈ Icc n (2 * n), C ≤ D k ω}) ?_).trans
        ((measureReal_union_le _ _).trans ((add_le_add hn hn').trans (by linarith)))
    intro ω hw
    by_cases h : T n ω
    · have he : ¬ ∀ k ∈ Icc n (2 * n), D k ω ≤ C := fun hh => hw ⟨h, hh⟩
      push Not at he
      obtain ⟨k, hk, hh⟩ := he
      exact .inr ⟨k, hk, hh.le⟩
    exact .inl h

omit [MeasurableSpace X] in
theorem finite_bound [Finite X] (f : X → ℝ) : ∃ b : ℝ, ∀ x, |f x| ≤ b := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun x => |f x|)).bddAbove
  exact ⟨b, fun x => hb (Set.mem_range_self x)⟩

theorem finite_lp [Finite X] [MeasurableSingletonClass X] (f : X → ℝ) (p : ℝ≥0∞) :
    MemLp f p q := by
  obtain ⟨b, hb⟩ := finite_bound f
  exact MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable b
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

omit [IsProbabilityMeasure P] in
/-- The auxiliary statistic can be the full vector of standardized
counts, so the eventual choice of basin family is immaterial. -/
theorem crossings [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
    (hiid : IsIIDSample q Xs P) (h₀ : ∫ x, f x ∂q = 0) (hv : 0 < Var[f; q]) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, Crossings (fun n => sum f Xs n ω)
      (fun n => Frequencies.countError q Xs n ω) C := by
  have hi := Stream.iid q
  have ht (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ n in atTop, (Stream.law q).real
      {ω | ∃ k ∈ Icc n (2 * n), C ≤ Frequencies.countError q Stream.obs k ω} ≤ ε := by
    have he : Tendsto (fun C : ℝ => 4 * Fintype.card X * exp (-C / 16)) atTop (𝓝 0) := by
      have hh := (tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0:ℝ) < 16))).const_mul
          (4 * (Fintype.card X : ℝ))
      simpa only [Function.comp_def, mul_zero] using hh
    obtain ⟨C, hc, hp⟩ := ((he.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
    refine ⟨C, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (maxSquare_block _ (fun x => hi.indep.comp (fun _ => Frequencies.centered q x)
      (fun _ => measurable_of_countable _)) (fun _ j =>
        (measurable_of_countable _).comp (hi.measurePreserving j).measurable)
      (Frequencies.subGaussian hi) hn hp).trans hc.le
  have hs : Stream.Symmetric (fun x => Frequencies.countError q Stream.obs x.1 x.2) := by
    intro n e he ω ω' h
    have hh (i) : sum (Frequencies.centered q i) Stream.obs n ω =
        sum (Frequencies.centered q i) Stream.obs n ω' :=
      Stream.sum_symmetric _ n e he ω ω' h
    unfold sum at hh
    simp only [Frequencies.countError, maxSquare, PartialSums.total, Function.comp_apply, hh]
  obtain ⟨C, hc⟩ := controlled (measurable_of_countable f) (finite_lp _ 2)
    h₀ hv _ hs ht
  exact ⟨C, (Stream.preserving hiid).quasiMeasurePreserving.ae hc⟩


/-- Slow enough for a walk with bounded increments to hit within
a constant. No monotonicity of the target is required. -/
structure Target (g : ℕ → ℝ) : Prop where
  small : Tendsto (fun n => g n / √n) atTop (𝓝 0)
  steps : ∃ K : ℝ, ∀ᶠ n in atTop, |g (n + 1) - g n| ≤ K

namespace Target

variable {g h : ℕ → ℝ}

theorem add (hg : Target g) (hh : Target h) : Target (fun n => g n + h n) := by
  obtain ⟨a, ha⟩ := hg.steps
  obtain ⟨b, hb⟩ := hh.steps
  refine ⟨by simpa only [add_div, zero_add] using hg.small.add hh.small, a + b, ?_⟩
  filter_upwards [ha, hb] with n hn hn'
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hn hn')

theorem scale (c : ℝ) (hg : Target g) : Target (fun n => c * g n) := by
  obtain ⟨a, ha⟩ := hg.steps
  refine ⟨by simpa only [mul_div_assoc, mul_zero] using hg.small.const_mul c, |c| * a, ?_⟩
  filter_upwards [ha] with n hn
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

private def Basic (g : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, g n ∈ Icc 0 (log n) ∧ g (n + 1) - g n ∈ Icc 0 (1 / n : ℝ)

private theorem increment {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    log b - log a ∈ Icc 0 ((b - a) / a) := by
  have hp := one_pos.trans_le ha
  refine ⟨sub_nonneg.mpr (log_le_log hp hb), ?_⟩
  rw [← log_div (hp.trans_le hb).ne' hp.ne', sub_div, div_self hp.ne']
  exact log_le_sub_one_of_pos (div_pos (hp.trans_le hb) hp)

private theorem basic_const : Basic (fun _ => 1) := by
  filter_upwards [Profile.log_top.eventually_ge_atTop 1] with n hn
  exact ⟨⟨one_pos.le, hn⟩, by simp⟩

private theorem basic_log : Basic (fun n => log n) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ⟨⟨log_natCast_nonneg _, le_rfl⟩, ?_⟩
  push_cast
  simpa using increment (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (le_add_of_nonneg_right one_pos.le)

private theorem basic_iterated : Basic (fun n => log (log n)) := by
  filter_upwards [basic_log, Profile.log_top.eventually_ge_atTop 1] with n hn ha
  have hp := one_pos.trans_le ha
  have hl := increment ha (sub_nonneg.mp hn.2.1)
  exact ⟨⟨log_nonneg ha, (log_le_sub_one_of_pos hp).trans (by linarith)⟩,
    hl.1, hl.2.trans ((div_le_self hn.2.1 ha).trans hn.2.2)⟩

private theorem product (hg : Basic g) (hh : Basic h) : Target (fun n => g n * h n) := by
  constructor
  · have he : Tendsto (fun n : ℕ => (log n)^2 / √n) atTop (𝓝 0) := by
      simp_rw [sq, sqrt_eq_rpow]
      simpa only [Function.comp_def, rpow_two, sq] using
        (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero' ?_ ?_ he
    · filter_upwards [hg, hh] with n hn hn'
      exact div_nonneg (mul_nonneg hn.1.1 hn'.1.1) (sqrt_nonneg _)
    filter_upwards [hg, hh] with n hn hn'
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul hn.1.2 hn'.1.2 hn'.1.1
      (log_natCast_nonneg _)) (sqrt_nonneg _)
  refine ⟨2, ?_⟩
  filter_upwards [hg, hh, (tendsto_add_atTop_nat 1).eventually hh,
    eventually_gt_atTop 0] with n hn hn' hu hn₀
  have hp : 0 < (n:ℝ) := by positivity
  have hg' := hn.1.2.trans ((log_le_sub_one_of_pos hp).trans (sub_le_self _ one_pos.le))
  have hh' : h (n + 1) ≤ n := by
    have hle := hu.1.2.trans (log_le_sub_one_of_pos (by positivity))
    push_cast at hle
    simpa using hle
  have ha := mul_le_mul hn.2.2 hh' hu.1.1 (by positivity)
  have hb := mul_le_mul hn'.2.2 hg' hn.1.1 (by positivity)
  rw [one_div, inv_mul_cancel₀ hp.ne'] at ha hb
  rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul (sub_nonneg.mp hn.2.1)
    (sub_nonneg.mp hn'.2.1) hn'.1.1 (hn.1.1.trans (sub_nonneg.mp hn.2.1))))]
  linarith

/-- Logarithmic and double-logarithmic windows, optionally multiplied
by another logarithm. This covers both fixed and WBIC temperatures. -/
theorem logs (z u v : ℝ) :
    Target (fun n => z * log n + u * log (log n) + v) ∧
    Target (fun n => (z * log n + u * log (log n) + v) * log n) := by
  have he {g : ℕ → ℝ} (hg : Basic g) := (((product basic_log hg).scale z).add
    ((product basic_iterated hg).scale u)).add ((product basic_const hg).scale v)
  exact ⟨by simpa using he basic_const,
    by simpa only [one_mul, add_mul, mul_assoc] using he basic_log⟩

/-- Even the iterated-log part moves by a vanishing amount per step. -/
theorem log_steps :
    Tendsto (fun n : ℕ => log (n + 1 : ℕ) - log n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => log (log (n + 1 : ℕ)) - log (log n)) atTop (𝓝 0) := by
  have h {g : ℕ → ℝ} (hg : Basic g) :
      Tendsto (fun n => g (n + 1) - g n) atTop (𝓝 0) :=
    squeeze_zero' (hg.mono fun _ hn => hn.2.1) (hg.mono fun _ hn => hn.2.2)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  exact ⟨h basic_log, h basic_iterated⟩

end Target


/-- The selected dates start intervals. Even for lengths increasing
with the date, the auxiliary statistic stays bounded and the tracking
error grows at most linearly with the length. -/
structure Passage (S D g : ℕ → ℝ) (C K : ℝ) (φ : ℕ → ℕ) : Prop where
  pos : 0 < K
  strict : StrictMono φ
  bound : ∀ n (r : ℕ), r * K ≤ √(φ n) / 4 →
    D (φ n + r) ≤ C ∧ |S (φ n + r) - g (φ n + r)| ≤ (r + 1 : ℝ) * K

theorem Passage.start {S D g : ℕ → ℝ} {C K : ℝ} {φ : ℕ → ℕ}
    (h : Passage S D g C K φ) (n : ℕ) :
    D (φ n) ≤ C ∧ |S (φ n) - g (φ n)| ≤ K := by
  simpa using h.bound n 0 (by simp only [Nat.cast_zero, zero_mul]; positivity)

private theorem interval {H : ℕ → ℝ} {K : ℝ} {n : ℕ}
    (hs : ∀ k ≥ n, |H (k + 1) - H k| ≤ K) {j : ℕ} (hj : n ≤ j) (r : ℕ) :
    |H (j + r) - H j| ≤ r * K := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← sub_add_sub_cancel (H (j + (r + 1))) (H (j + r)) (H j), Nat.cast_succ, add_mul,
      one_mul, add_comm (_ * K)]
    exact (abs_add_le _ _).trans (add_le_add (hs (j + r) (hj.trans (Nat.le_add_right j r))) ih)

/-- Crossing a slowly moving boundary at a controlled date.
All deterministic estimates apply equally to path-dependent targets
once the path has been fixed. -/
theorem Crossings.passage {S D g : ℕ → ℝ} {C : ℝ} (h : Crossings S D C)
    (hb : ∃ A : ℝ, ∀ᶠ n in atTop, |S (n + 1) - S n| ≤ A) (hg : Target g) :
    ∃ K φ, Passage S D g C K φ := by
  classical
  obtain ⟨A, ha⟩ := hb
  obtain ⟨B, he⟩ := hg.steps
  let K := max 1 (A + B)
  have hp : 0 < K := one_pos.trans_le (le_max_left _ _)
  let H (k : ℕ) := S k - g k
  have hh : ∀ᶠ n in atTop, |H (n + 1) - H n| ≤ K ∧
      |g n| < √n / 2 ∧ K ≤ √n / 4 := by
    filter_upwards [ha, he, hg.small.abs.eventually (gt_mem_nhds
      (show |(0:ℝ)| < 1/2 by norm_num)), eventually_gt_atTop 0,
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (4 * K)] with n hn he' hgn hn' hk
    refine ⟨?_, ?_, by simp only [Function.comp_def] at hk; linarith⟩
    · unfold H
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans ((add_le_add hn he').trans (le_max_right _ _))
    · have hpos : 0 < √(n:ℝ) := by positivity
      rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hgn
      linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  have hf : ∃ᶠ j : ℕ in atTop, ∀ r : ℕ, r * K ≤ √j / 4 →
      D (j + r) ≤ C ∧ |H (j + r)| ≤ (r + 1 : ℝ) * K := by
    refine frequently_atTop.mpr fun m => ?_
    obtain ⟨n, hn, ⟨hu,hv⟩,hd⟩ := frequently_atTop.mp h (max N m)
    have hs (k) (hk : n ≤ k) := (hN k (by omega)).1
    have hu' : H n < 0 := by
      unfold H
      linarith [(abs_lt.mp (hN n (by omega)).2.1).1, sqrt_nonneg (n:ℝ)]
    have hv' : √(2 * n : ℕ) / 2 < H (2 * n) := by
      unfold H
      linarith [(abs_lt.mp (hN (2 * n) (by omega)).2.1).2]
    have hx : ∃ j, n ≤ j ∧ 0 ≤ H j := ⟨2 * n, by omega,
      le_trans (by positivity) hv'.le⟩
    let j := Nat.find hx
    obtain ⟨hj, hvj⟩ := Nat.find_spec hx
    have hj' : n < j := hj.lt_of_ne (fun e => hu'.not_ge (e.symm ▸ hvj))
    have hj₂ : j ≤ 2 * n := Nat.find_min' hx
      ⟨by omega, le_trans (by positivity) hv'.le⟩
    have hprev : H (j - 1) < 0 :=
      lt_of_not_ge fun hle => Nat.find_min hx (m := j - 1) (by change j - 1 < j; omega)
        ⟨by omega, hle⟩
    have hsmall : |H j| ≤ K := by
      have hu := (abs_le.mp (hs (j - 1) (by omega))).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hu
      rw [abs_of_nonneg hvj]
      linarith
    have hbound (r : ℕ) : |H (j + r)| ≤ (r + 1 : ℝ) * K := by
      rw [add_mul, one_mul]
      have he := abs_add_le (H (j + r) - H j) (H j)
      rw [sub_add_cancel] at he
      exact he.trans (add_le_add (interval hs hj r) hsmall)
    refine ⟨j, by omega, fun r hr => ⟨hd _ ⟨by omega, ?_⟩, hbound r⟩⟩
    by_contra! hlt
    have he := hbound (2 * n - j)
    rw [Nat.add_sub_of_le hj₂] at he
    have ha := (le_abs_self _).trans he
    have hh := mul_le_mul_of_nonneg_right
      (show (↑(2 * n - j : ℕ) : ℝ) ≤ r by exact_mod_cast (by omega : 2 * n - j ≤ r)) hp.le
    have hle := sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hj₂)
    linarith [(hN j (by omega)).2.2]
  obtain ⟨φ, hφ, h'⟩ := extraction_of_frequently_atTop hf
  exact ⟨K, φ, hp, hφ, h'⟩

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem bounded_steps [Finite X] (f : X → ℝ) (Xs : ℕ → Ω → X) (ω : Ω) :
    ∃ A : ℝ, ∀ᶠ n in atTop, |sum f Xs (n + 1) ω - sum f Xs n ω| ≤ A := by
  obtain ⟨K, hk⟩ := finite_bound f
  refine ⟨K, Eventually.of_forall fun n => ?_⟩
  rw [sum, sum, Finset.sum_range_succ, add_sub_cancel_left]
  exact hk _

/-! ## Temperature-dependent crossings -/

/-- The walk traverses the logarithmic window. Its multiplier
vanishes and changes by a relative o(1/log n) per step. -/
structure FineScale (b : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < b n
  zero : Tendsto b atTop (𝓝 0)
  large : Tendsto (fun n => b n * √(n : ℝ) / log n) atTop atTop
  step : Tendsto (fun n => (b (n + 1) / b n - 1) * log n) atTop (𝓝 0)

private theorem upcrossing {H : ℕ → ℝ}
    (hl : ∃ᶠ n in atTop, H n < 0) (hu : ∃ᶠ n in atTop, 0 < H n) :
    ∃ᶠ n in atTop, H n ≤ 0 ∧ 0 < H (n + 1) := by
  by_contra! hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  obtain ⟨k, hk, he⟩ := frequently_atTop.mp hl N
  obtain ⟨m, hm, hh⟩ := frequently_atTop.mp hu k
  apply hh.not_ge
  clear hh
  induction m, hm using Nat.le_induction with
  | base => exact he.le
  | succ m hm ih => exact hN m (hk.trans hm) ih

/-- A discrete recurrence with vanishing forcing cannot overshoot
zero by a fixed amount at arbitrarily late upcrossings. -/
theorem returns_zero {H A : ℕ → ℝ} (ha : Tendsto A atTop (𝓝 1))
    (he : Tendsto (fun n => H (n + 1) - A n * H n) atTop (𝓝 0))
    (hl : ∃ᶠ n in atTop, H n < 0) (hu : ∃ᶠ n in atTop, 0 < H n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ,
      Tendsto (fun n => H (φ n + k)) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hh⟩ := extraction_of_frequently_atTop (upcrossing hl hu)
  let φ := fun n => ψ n + 1
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (hψ h) _
  refine ⟨φ,hφ, fun k => ?_⟩
  induction k with
  | zero =>
    refine squeeze_zero' (Eventually.of_forall fun n => (hh n).2.le) ?_
      (he.comp hψ.tendsto_atTop)
    filter_upwards [(ha.comp hψ.tendsto_atTop).eventually (lt_mem_nhds one_pos)] with n hn
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hn.le (hh n).1))
  | succ k ih =>
    have ht : Tendsto (fun n => φ n + k) atTop atTop :=
      (tendsto_add_atTop_nat k).comp hφ.tendsto_atTop
    simpa only [Function.comp_def, sub_add_cancel, mul_zero, add_zero, Nat.add_assoc]
      using (he.comp ht).add ((ha.comp ht).mul ih)

theorem FineScale.ratio {b : ℕ → ℝ} (h : FineScale b) :
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 1) := by
  have hh := (h.step.div_atTop Profile.log_top).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  rw [mul_div_cancel_right₀ _ hn.ne', sub_add_cancel]

/-- In energy units every moving log/log-log target can be hit
with vanishing error. The result allows multipliers chosen after
the entire walk has been seen. -/
theorem FineScale.visit_of_swings {b S : ℕ → ℝ} (h : FineScale b)
    (hlow : ∃ᶠ n in atTop, S n < -√n) (hhigh : ∃ᶠ n : ℕ in atTop, √n < S n)
    (hs : ∃ K : ℝ, ∀ᶠ n in atTop, |S (n + 1) - S n| ≤ K)
    {g : ℕ → ℝ} {z : ℝ} (hg : Tendsto (fun n => g n / log n) atTop (𝓝 z))
    (hd : Tendsto (fun n => g (n + 1) - g n) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ,
      Tendsto (fun n => b (φ n + k) * S (φ n + k) - g (φ n + k)) atTop (𝓝 0) := by
  obtain ⟨K, hk⟩ := hs
  let H (n : ℕ) := b n * S n - g n
  have he : Tendsto (fun n => b (n + 1) * (S (n + 1) - S n)) atTop (𝓝 0) := by
    have hh := (h.zero.comp (tendsto_add_atTop_nat 1)).abs.mul_const K
    rw [abs_zero, zero_mul] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hk] with n hn
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  have hm : Tendsto (fun n => H (n + 1) - b (n + 1) / b n * H n) atTop (𝓝 0) := by
    have ht := (he.add (h.step.mul hg)).sub hd
    rw [zero_mul, add_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [h.pos, Profile.log_top.eventually_gt_atTop 0] with n hn hn'
    unfold H
    field_simp
    ring
  have hl : ∀ᶠ n : ℕ in atTop, |g n| < b n * √(n : ℝ) := by
    filter_upwards [hg.abs.eventually_lt_const (lt_add_one |z|),
      h.large.eventually_gt_atTop (|z| + 1), Profile.log_top.eventually_gt_atTop 0]
      with n hn hn' hp
    rw [abs_div, abs_of_pos hp] at hn
    exact (div_lt_div_iff_of_pos_right hp).mp (hn.trans hn')
  refine returns_zero h.ratio hm ?_ ?_
  · refine (hlow.and_eventually (hl.and h.pos)).mono ?_
    rintro n ⟨hn, hg, hb⟩
    have hh := mul_lt_mul_of_pos_left hn hb
    rw [mul_neg] at hh
    exact sub_neg.mpr (hh.trans (abs_lt.mp hg).1)
  · exact (hhigh.and_eventually (hl.and h.pos)).mono fun _ hh =>
      sub_pos.mpr ((abs_lt.mp hh.2.1).2.trans (mul_lt_mul_of_pos_left hh.1 hh.2.2))

theorem FineScale.visit {b S D : ℕ → ℝ} {C : ℝ} (h : FineScale b)
    (hc : Crossings S D C) (hs : ∃ K : ℝ, ∀ᶠ n in atTop, |S (n + 1) - S n| ≤ K)
    {g : ℕ → ℝ} {z : ℝ} (hg : Tendsto (fun n => g n / log n) atTop (𝓝 z))
    (hd : Tendsto (fun n => g (n + 1) - g n) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ,
      Tendsto (fun n => b (φ n + k) * S (φ n + k) - g (φ n + k)) atTop (𝓝 0) := by
  apply h.visit_of_swings (hc.mono fun _ hn => hn.1.1) _ hs hg hd
  refine frequently_atTop.mpr fun n => ?_
  obtain ⟨k, hk, hk'⟩ := frequently_atTop.mp hc n
  exact ⟨2*k, by omega, hk'.1.2⟩

end Walk

end Rati.SLT.Phase
