/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Tempering

/-!
# Uniform fluctuation control within a block of fresh observations

Ottaviani's argument applies to any measurable family of bounds on
partial sums that can compare a prefix to the whole block and its
independent suffix. Here the bound is an essential supremum of the
centered log likelihood divided by the square root of the population
excess loss. At exact zeros the definition still requires exact
cancellation. The maximal estimate costs no logarithmic factor.

The fixed-time input comes from Watanabe's chart and tail processes.
Only second moments are needed. The observation space is arbitrary.
-/

noncomputable section
namespace Rati.SLT.Phase.Blocks

open MeasureTheory SingularLearningTheory Function Rati.SLT.Phase.Stream

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X}

def data (Xs : ℕ → Ω → X) (k : ℕ) (ω : Ω) (i : ℕ) := Xs (k+i) ω

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem preserves (hiid : IsIIDSample q Xs P) (k : ℕ) :
    MeasurePreserving (data Xs k) P (law q) :=
  preserving (Xs := fun i => Xs (k+i)) ⟨fun i => hiid.measurePreserving (k+i),
    hiid.indep.precomp (show Injective (k + ·) from fun _ _ h => Nat.add_left_cancel h)⟩

end Rati.SLT.Phase.Blocks

namespace Rati.SLT.Phase.Stream

open Filter MeasureTheory ProbabilityTheory Real Set SingularLearningTheory Function

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]

/-- Use zero when the predicate is never true. The high probability
conclusions below exclude that convention. -/
def hit (p : ℕ → Prop) := sInf {k | p k}

theorem measurable_hit {α : Type*} [MeasurableSpace α] {p : α → ℕ → Prop}
    (hm : ∀ k, MeasurableSet {x | p x k}) : Measurable (fun x => hit (p x)) := by
  classical
  let q (x : α) (k : ℕ) := p x k ∨ ¬ ∃ j, p x j
  have he (x) : ∃ k, q x k := by
    by_cases h : ∃ j, p x j
    · exact ⟨_, .inl h.choose_spec⟩
    exact ⟨0, .inr h⟩
  have hq (k) : MeasurableSet {x | q x k} := by
    convert (hm k).union (MeasurableSet.iUnion hm).compl using 1
    ext x
    simp [q]
  have eq : (fun x => hit (p x)) = fun x => Nat.find (he x) := by
    funext x
    by_cases h : ∃ j, p x j
    · exact le_antisymm (Nat.sInf_le ((Nat.find_spec (he x)).resolve_right (not_not.mpr h)))
        (Nat.find_min' (he x) (.inl (Nat.sInf_mem (s := {k | p x k}) h)))
    have h₀ : Nat.find (he x) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (he x) (.inr h))
    have h' : {k | p x k} = ∅ := Set.eq_empty_of_forall_notMem (not_exists.mp h)
    simp [hit, h', h₀]
  rw [eq]
  exact measurable_find he hq

/-- Sublevel sets of a statistic with the reverse triangle inequality
for the total and a suffix. The parameter r bounds the *sum*. -/
structure Gauge (X : Type*) [MeasurableSpace X] where
  good : ℕ → ℝ → Set (ℕ → X)
  measurable : ∀ n r, MeasurableSet (good n r)
  past : ∀ n r x y, (∀ j < n, x j = y j) → (x ∈ good n r ↔ y ∈ good n r)
  mono : ∀ n r s, r ≤ s → good n r ⊆ good n s
  reverse : ∀ n N, n ≤ N → ∀ r x, x ∈ good N r →
    Blocks.data obs n x ∈ good (N-n) r → x ∈ good n (2*r)

namespace Gauge

variable (G : Gauge X)

def first (r : ℝ) (n : ℕ) :=
  (G.good n (2*r))ᶜ ∩ ⋂ j, ⋂ (_ : j < n), G.good j (2*r)

theorem measurable_first (r : ℝ) (n : ℕ) : MeasurableSet (G.first r n) :=
  (G.measurable _ _).compl.inter (MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => G.measurable _ _)

theorem past_first (r : ℝ) (n : ℕ) {x y : ℕ → X} (h : ∀ j < n, x j = y j) :
    x ∈ G.first r n ↔ y ∈ G.first r n := by
  simp only [first, mem_inter_iff, mem_compl_iff, mem_iInter]
  rw [G.past n _ x y h]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj =>
    G.past j _ x y (fun i hi => h i (hi.trans hj))

private def fill (x₀ : X) (n : ℕ) (z : Finset.range n → X) (j : ℕ) : X :=
  if h : j < n then z ⟨j, Finset.mem_range.mpr h⟩ else x₀

private theorem fill_measurable (x₀ : X) (n : ℕ) : Measurable (fill x₀ n) := by
  refine Measurable.of_eval fun j => ?_
  unfold fill
  split
  · exact measurable_pi_apply _
  exact measurable_const

/-- Independence holds for an arbitrary measurable prefix event and
any event on a disjoint deterministic block. -/
theorem past_future {n k : ℕ} {S T : Set (ℕ → X)}
    (hs : MeasurableSet S) (ht : MeasurableSet T)
    (he : ∀ x y, (∀ j < n, x j = y j) → (x ∈ S ↔ y ∈ S))
    (hf : ∀ x y, (∀ j < k, x j = y j) → (x ∈ T ↔ y ∈ T)) :
    (law q).real (S ∩ Blocks.data obs n ⁻¹' T) = (law q).real S * (law q).real T := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure q
  let F (x : ℕ → X) (j : Finset.range n) := x j
  let H (x : ℕ → X) (j : Finset.range k) := x (n+j)
  have hi : IndepFun F H (law q) := by
    let J := Finset.Ico n (n+k)
    have hd : Disjoint (Finset.range n) J := Finset.disjoint_left.mpr fun j hj hj' =>
      (Finset.mem_range.mp hj).not_ge (Finset.mem_Ico.mp hj').1
    let proj (z : J → X) (j : Finset.range k) := z ⟨n+j, Finset.mem_Ico.mpr
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Finset.mem_range.mp j.2) n⟩⟩
    have hm : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply _
    exact ((iid q).indep.indepFun_finset _ _ hd
      (fun i => ((iid q).measurePreserving i).measurable)).comp measurable_id hm
  have hs' : S = F ⁻¹' (fill x₀ n ⁻¹' S) := by
    ext x
    exact he _ _ fun j hj => by simp [fill, F, hj]
  have ht' : Blocks.data obs n ⁻¹' T = H ⁻¹' (fill x₀ k ⁻¹' T) := by
    ext x
    exact hf _ _ fun j hj => by simp [fill, H, Blocks.data, obs, hj]
  rw [← (Blocks.preserves (iid q) n).measureReal_preimage ht.nullMeasurableSet, hs', ht',
    measureReal_def, hi.measure_inter_preimage_eq_mul _ _
      ((fill_measurable x₀ n) hs) ((fill_measurable x₀ k) ht), ENNReal.toReal_mul]
  rfl

theorem measurable_all (N : ℕ) (r : ℝ) :
    MeasurableSet {x | ∀ j ≤ N, x ∈ G.good j r} := by
  simp only [ofPred_forall, ofPred_mem_eq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => G.measurable _ _

theorem first_disjoint (r : ℝ) (S : Finset ℕ) :
    Set.PairwiseDisjoint (↑S) (G.first r) := by
  intro i _ j _ hij
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  simp only [first, mem_inter_iff, mem_compl_iff, mem_iInter] at hx hy
  rcases lt_or_gt_of_ne hij with h | h
  · exact hx.1 (hy.2 i h)
  exact hy.1 (hx.2 j h)

theorem first_exists {r : ℝ} {k : ℕ} {x : ℕ → X} (hk : x ∉ G.good k (2 * r)) :
    ∃ j ≤ k, x ∈ G.first r j := by
  classical
  have h : ∃ j, x ∉ G.good j (2*r) := ⟨_, hk⟩
  exact ⟨Nat.find h, Nat.find_min' h hk, Nat.find_spec h,
    Set.mem_iInter₂.mpr fun j hj => not_not.mp (Nat.find_min h hj)⟩

/-- Ottaviani's inequality. Whenever any suffix satisfies the
one-time bound with probability at least half, the failure
probability for *all* prefixes is at most twice the fixed-time one. -/
theorem maximal {N : ℕ} {r : ℝ}
    (hs : ∀ k ≤ N, (law q).real (G.good k r)ᶜ ≤ 1 / 2) :
    (law q).real {x | ¬ ∀ j ≤ N, x ∈ G.good j (2*r)} ≤ 2 * (law q).real (G.good N r)ᶜ := by
  classical
  let A := G.first r
  let B (j : ℕ) := Blocks.data obs j ⁻¹' G.good (N-j) r
  have hA (j) : MeasurableSet (A j) := G.measurable_first r j
  have hB (j) : MeasurableSet (B j) :=
    (Blocks.preserves (iid q) j).measurable (G.measurable _ _)
  have hd : Set.PairwiseDisjoint (↑(Finset.range (N+1))) A := G.first_disjoint _ _
  have hsub : {x | ¬ ∀ j ≤ N, x ∈ G.good j (2*r)} ⊆ ⋃ j ∈ Finset.range (N+1), A j := by
    intro x hx
    simp only [mem_ofPred_eq, not_forall] at hx
    obtain ⟨k, hk, hkx⟩ := hx
    obtain ⟨j, hj, hh⟩ := G.first_exists hkx
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (hj.trans hk)), hh⟩
  have hd' : Set.PairwiseDisjoint (↑(Finset.range (N+1))) (fun j => A j ∩ B j) :=
    fun _ hi _ hj hij => (hd hi hj hij).mono inter_subset_left inter_subset_left
  have hs' : (⋃ j ∈ Finset.range (N+1), A j ∩ B j) ⊆ (G.good N r)ᶜ := by
    intro x hx
    obtain ⟨j,hj,ha,hb⟩ := Set.mem_iUnion₂.mp hx
    exact fun h => ha.1 (G.reverse j N (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) r x h hb)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  rw [measureReal_biUnion_finset hd (fun i _ => hA i) (fun _ _ => measure_ne_top _ _)]
  have hlast := measureReal_mono (μ := law q) hs'
  rw [measureReal_biUnion_finset hd' (fun i _ => (hA i).inter (hB i))
    (fun _ _ => measure_ne_top _ _)] at hlast
  refine (Finset.sum_le_sum ?_).trans (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm)
    (mul_le_mul_of_nonneg_left hlast zero_le_two))
  intro i _
  have he : (law q).real (A i ∩ B i) = (law q).real (A i) * (law q).real (G.good (N-i) r) :=
    past_future (n := i) (k := N-i) (hA i) (G.measurable _ _)
      (fun _ _ => G.past_first r i) (G.past _ _)
  rw [he, mul_left_comm]
  have hh := hs (N-i) (Nat.sub_le _ _)
  rw [measureReal_compl (G.measurable _ _), probReal_univ] at hh
  exact le_mul_of_one_le_right measureReal_nonneg (by linarith)

/-- A square-root bound with explicit constants. -/
theorem block_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xs : ℕ → Ω → X} (hiid : IsIIDSample q Xs P) {ε C : ℝ} (he : ε ≤ 1 / 2) (hc : 0 ≤ C)
    (hh : ∀ n : ℕ, (law q).real (G.good n (C * √n))ᶜ ≤ ε) (n N : ℕ) :
    P.real {ω | ¬ ∀ j ≤ N, Blocks.data Xs n ω ∈ G.good j (2 * C * √N)} ≤ 2 * ε := by
  have ht := G.maximal (q := q) (N := N) (r := C * √N) fun k hk =>
    (measureReal_mono (compl_subset_compl.mpr (G.mono k _ _ (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (Nat.cast_le.mpr hk)) hc)))).trans ((hh k).trans he)
  have hm := (Blocks.preserves hiid n).measureReal_preimage
    (G.measurable_all N (2*C * √N)).compl.nullMeasurableSet
  rw [mul_assoc] at hm
  rw [mul_assoc]
  refine hm.trans_le (ht.trans ?_)
  exact mul_le_mul_of_nonneg_left (hh N) zero_le_two

/-- A one-time square-root bound gives the same scale for every
prefix, on a block starting at any deterministic index. -/
theorem block {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xs : ℕ → Ω → X} (hiid : IsIIDSample q Xs P)
    (hs : ∀ ε > 0, ∃ C ≥ (0 : ℝ), ∀ n : ℕ, (law q).real (G.good n (C * √n))ᶜ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ n N : ℕ, P.real {ω | ¬ ∀ j ≤ N,
      Blocks.data Xs n ω ∈ G.good j (C * √N)} ≤ ε := by
  obtain ⟨C, hc, hh⟩ := hs (min (ε/2) (1/2)) (lt_min (half_pos hε) (by norm_num))
  refine ⟨2*C, by positivity, fun n N => (G.block_at hiid (min_le_right _ _) hc hh n N).trans ?_⟩
  linarith [min_le_left (ε/2) (1/2)]

end Gauge

end Rati.SLT.Phase.Stream

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Set Real SingularLearningTheory Function
open Rati.SLT.Phase.Stream

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]

variable (B : Basin q)

/-- Excess log likelihood sum relative to its population mean. -/
def fluctuation (n : ℕ) (z : ℕ → X) (w : Fin B.d → ℝ) :=
  ∑ j ∈ Finset.range n, (logDensityRatio B.p B.w₀ (z j) w - excessLoss q B.p B.w₀ w)

omit [IsProbabilityMeasure q] in
theorem fluctuation_add {n N : ℕ} (hn : n ≤ N) (z : ℕ → X) (w : Fin B.d → ℝ) :
    B.fluctuation N z w =
      B.fluctuation n z w + B.fluctuation (N-n) (Blocks.data obs n z) w := by
  rw [fluctuation, ← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_Ico_eq_sum_range]
  rfl

omit [IsProbabilityMeasure q] in
theorem fluctuation_eq (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (w : Fin B.d → ℝ) :
    B.fluctuation n (fun i => Xs i ω) w =
      n * (empiricalExcessLoss B.p B.w₀ Xs n ω w - excessLoss q B.p B.w₀ w) := by
  by_cases hn : n = 0
  · simp [hn, fluctuation]
  rw [fluctuation, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    empiricalExcessLoss, mul_sub, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

/-- Essential uniform control on the full local parameter space.
In particular there is no division by zero at a singular fit. -/
def Controlled (n : ℕ) (r : ℝ) (z : ℕ → X) : Prop :=
  ∀ᵐ w ∂priorMeasure B.φ B.W, |B.fluctuation n z w| ≤ r * √(excessLoss q B.p B.w₀ w)

theorem measurable_controlled (n : ℕ) (r : ℝ) :
    MeasurableSet {z | B.Controlled n r z} := by
  let μ := priorMeasure B.φ B.W
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal B.prior_integrable.2
  let S := {p : (ℕ → X) × (Fin B.d → ℝ) |
    ¬ |B.fluctuation n p.1 p.2| ≤ r * √(excessLoss q B.p B.w₀ p.2)}
  have hm : Measurable (fun p : (ℕ → X) × (Fin B.d → ℝ) => B.fluctuation n p.1 p.2) := by
    refine Finset.measurable_fun_sum _ fun j _ => Measurable.sub ?_
      (B.excess_measurable.comp measurable_snd)
    have hj : Measurable (fun p : (ℕ → X) × (Fin B.d → ℝ) => (p.1 j, p.2)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    exact (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀).comp hj
  have hs : MeasurableSet S := (measurableSet_le hm.abs
    (measurable_const.mul (B.excess_measurable.comp measurable_snd).sqrt)).compl
  have he : {z | B.Controlled n r z} = (fun z => μ (Prod.mk z ⁻¹' S)) ⁻¹' {0} := by
    ext z
    exact ae_iff
  rw [he]
  exact measurable_measure_prodMk_left hs (measurableSet_singleton _)

/-- Subadditivity and measurability for the likelihood problem. -/
def gauge : Gauge X where
  good n r := {z | B.Controlled n r z}
  measurable := B.measurable_controlled
  past n r x y he := by
    have hh : B.fluctuation n x = B.fluctuation n y := by
      funext w
      exact Finset.sum_congr rfl fun j hj => by rw [he j (Finset.mem_range.mp hj)]
    simp only [mem_ofPred_eq, Controlled, hh]
  mono n r s hrs z h := by
    change B.Controlled n r z at h
    change B.Controlled n s z
    filter_upwards [h] with w hw
    exact hw.trans (mul_le_mul_of_nonneg_right hrs (sqrt_nonneg _))
  reverse n N hn r z hh ht := by
    change B.Controlled N r z at hh
    change B.Controlled (N-n) r (Blocks.data obs n z) at ht
    change B.Controlled n (2*r) z
    filter_upwards [hh, ht] with w hw hw'
    rw [B.fluctuation_add hn] at hw
    exact (abs_le.mpr ⟨by linarith [(abs_le.mp hw).1, (abs_le.mp hw').2],
      by linarith [(abs_le.mp hw).2, (abs_le.mp hw').1]⟩)

omit [IsProbabilityMeasure q] in
/-- The resolved deviation bound rewritten with the original prior
and as a bound on partial sums. -/
theorem controlled_of_deviation {Xs : ℕ → Ω → X} {n : ℕ} {ω : Ω} {D C : ℝ}
    (hd : B.Deviation Xs (n, ω) D) (hc : D ≤ C) (hp : 0 ≤ C) :
    B.Controlled n (√C * √n) (fun j => Xs j ω) := by
  refine (ae_withDensity_iff' B.prior_integrable.aemeasurable.ennreal_ofReal).mpr ?_
  filter_upwards [hd, ae_restrict_mem B.standing.compact.measurableSet] with w hw hw' hφ
  have hk := B.standing.rfv.excessLoss_nonneg w hw'
  have h₁ := (hw (fun h => hφ (by simp [h]))).trans (mul_le_mul_of_nonneg_right hc hk)
  rw [B.fluctuation_eq]
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs, mul_pow, mul_pow, mul_pow, sq_sqrt hp, sq_sqrt hk,
    sq_sqrt (Nat.cast_nonneg _)]
  convert mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n) using 1 <;> ring

section
variable {m : ℕ} {Xs : ℕ → Ω → X} {ω : Ω} {C D : ℝ}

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

end

theorem fluctuation_tail :
    ∃ L > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ n : ℕ,
      (Stream.law q).real (B.gauge.good n (√(L/ε) * √n))ᶜ ≤ ε := by
  obtain ⟨D, _, _, hu, hd⟩ := B.deviation_uniform (Stream.iid q)
  obtain ⟨K, hk, hK⟩ := Uniform.bounded hu
  refine ⟨K+1, by positivity, fun ε hε n => ?_⟩
  let C := (K+1)/ε
  have hc : 0 < C := by unfold C; positivity
  change (Stream.law q).real (B.gauge.good n (√C * √n))ᶜ ≤ ε
  by_cases hn : n = 0
  · have he : B.gauge.good n (√C * √n) = univ := by
      ext z
      change B.Controlled n (√C * √n) z ↔ z ∈ univ
      simp [hn, Controlled, fluctuation]
    simp [he, hε.le]
  have hh : (Stream.law q).real {ω | C ≤ |D (n, ω)|} ≤ ε := by
    refine le_of_mul_le_mul_left ?_ hc
    rw [show C * ε = K+1 from div_mul_cancel₀ _ hε.ne']
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun ω => abs_nonneg (D (n,ω))))
      (Uniform.integrable hu n).abs C).trans ((hK n).trans (le_add_of_nonneg_right zero_le_one))
  refine le_trans ?_ hh
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hd] with z hz he
  change ¬ B.Controlled n (√C * √n) z at he
  by_contra! h
  exact he (B.controlled_of_deviation (Xs := obs) (ω := z) (D := D (n,z))
    (hz n (Nat.pos_of_ne_zero hn)) ((le_abs_self _).trans h.le) hc.le)

theorem fluctuation_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, (Stream.law q).real (B.gauge.good n (C * √n))ᶜ ≤ ε := by
  obtain ⟨_, _, h⟩ := B.fluctuation_tail
  exact ⟨_, sqrt_nonneg _, h ε hε⟩

/-- A square-root bound simultaneously at all sample sizes
in a fresh block, for any deterministic start and length. -/
theorem maximal_fluctuation [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xs : ℕ → Ω → X} (hiid : IsIIDSample q Xs P) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ n N : ℕ, P.real {ω | ¬ ∀ j ≤ N,
      B.Controlled j (C * √N) (Blocks.data Xs n ω)} ≤ ε :=
  B.gauge.block hiid B.fluctuation_bound hε

end Rati.SLT.Phase.Basin
