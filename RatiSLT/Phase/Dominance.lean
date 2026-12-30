/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Recurrence

/-!
# Winning whole blocks at a vertex

Take a vertex of the minimum-loss log likelihoods. The standardized
contrast sums can give this reference an arbitrarily large simultaneous
lead with positive probability, including for degenerate joint Gaussian
limits. A maximal inequality on independent future data then protects
a square-root lead through a block of any fixed multiplicative length.

An exchangeability argument allows arbitrary nonnegative weights on
these blocks. Whenever the full weight is infinite, almost surely the
blocks won throughout by this vertex also have infinite total weight.
There is no independence assumption between overlapping blocks.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter MeasureTheory Real Set ProbabilityTheory SingularLearningTheory
open scoped ENNReal Topology

variable {I X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {Xs : ℕ → Ω → X}

namespace Stream

/-- Mark an arbitrary collection of blocks. Neither disjointness
nor a measurability assumption on the events is needed. -/
structure FrequentBlocks (q : Measure X) (A : ℕ → Set (ℕ → X)) : Prop where
  perm : ∀ e k, FixesTail e k → ∀ ω, ∀ᶠ n in atTop, ω ∘ e ∈ A n ↔ ω ∈ A n
  chance : ∃ δ ∈ Ico (0 : ℝ) 1, ∀ᶠ n in atTop, (law q).real (A n)ᶜ ≤ δ

open scoped Classical in
def mark (A : ℕ → Set (ℕ → X)) (ω : ℕ → X) (n : ℕ) : ℝ :=
  if ω ∈ A n then 1 else 0

omit [MeasurableSpace X] in
theorem mark_nonneg (A : ℕ → Set (ℕ → X)) (ω : ℕ → X) (n : ℕ) : 0 ≤ mark A ω n := by
  unfold mark
  split <;> norm_num

variable {A : ℕ → Set (ℕ → X)}

/-- Nonsummability survives restriction to the marked subsequence. -/
theorem FrequentBlocks.infinite (h : FrequentBlocks q A) {w : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hs : ¬Summable w) :
    ∀ᵐ ω ∂law q, ¬Summable (fun n => mark A ω n * w n) := by
  obtain ⟨δ, ⟨hd, hd'⟩, hp⟩ := h.chance
  let Y (n : ℕ) (ω : ℕ → X) := mark A ω n * w n
  have hl : (law q).real {ω | Summable (fun n => Y n ω)} < 1 := by
    refine lt_of_le_of_lt (summable_prob_le (Y := Y) hd (Eventually.of_forall hw) hs ?_) hd'
    filter_upwards [hp] with n hn
    refine le_trans (measureReal_mono ?_) hn
    intro ω he hm
    simp [Y, mark, show ω ∈ A n from hm] at he
  rw [ae_iff]
  simp only [not_not]
  refine (zero_one q _ ?_).resolve_right ?_
  · intro e k hk ω hw
    refine (summable_congr_atTop (f₁ := fun n => Y n (ω ∘ e))
      (g₁ := fun n => Y n ω) ?_).mpr hw
    filter_upwards [h.perm e k hk ω] with n hn
    by_cases hg : ω ∈ A n
    · simp [Y, mark, hg, hn.mpr hg]
    simp [Y, mark, hg, mt hn.mp hg]
  intro he
  change law q {ω | Summable (fun n => Y n ω)} = 1 at he
  rw [measureReal_def, he, ENNReal.toReal_one] at hl
  exact lt_irrefl _ hl

theorem FrequentBlocks.recur (h : FrequentBlocks q A) :
    ∀ᵐ ω ∂law q, ∃ᶠ n in atTop, ω ∈ A n := by
  obtain ⟨_, hd, he⟩ := h.chance
  exact recurrent A h.perm hd.2 he.frequently

theorem cylinder_measurable [Countable X] [MeasurableSingletonClass X]
    {S : Finset ℕ} {A : Set (ℕ → X)}
    (ha : ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → ω ∈ A → ω' ∈ A) : MeasurableSet A := by
  let p (ω : ℕ → X) := fun i : S => ω i
  have he : p ⁻¹' (p '' A) = A := by
    ext ω
    refine ⟨?_, fun hω => ⟨ω, hω, rfl⟩⟩
    rintro ⟨ω', hω, he⟩
    exact ha ω' ω (fun i hi => congrFun he ⟨i, hi⟩) hω
  rw [← he]
  have hm : Measurable p := Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  exact hm (Set.to_countable _).measurableSet

/-- Independence for arbitrary events determined by disjoint
finite collections of observations on a countable alphabet. -/
theorem cylinder_independent [Countable X] [MeasurableSingletonClass X]
    (q : Measure X) [IsProbabilityMeasure q] {S T : Finset ℕ} (hd : Disjoint S T)
    {A B : Set (ℕ → X)}
    (ha : ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → ω ∈ A → ω' ∈ A)
    (hb : ∀ ω ω', (∀ i ∈ T, ω i = ω' i) → ω ∈ B → ω' ∈ B) :
    (law q).real (A ∩ B) = (law q).real A * (law q).real B := by
  let project (s : Finset ℕ) (ω : ℕ → X) := fun i : s => ω i
  have he (s : Finset ℕ) (E : Set (ℕ → X))
      (h : ∀ ω ω', (∀ i ∈ s, ω i = ω' i) → ω ∈ E → ω' ∈ E) :
      (project s) ⁻¹' (project s '' E) = E := by
    ext ω
    refine ⟨?_, fun hω => ⟨ω, hω, rfl⟩⟩
    rintro ⟨ω', hω, he⟩
    exact h ω' ω (fun i hi => congrFun he ⟨i, hi⟩) hω
  have hi : IndepFun (project S) (project T) (law q) :=
    (iid q).indep.indepFun_finset S T hd (fun i => ((iid q).measurePreserving i).measurable)
  have hu := hi.measure_inter_preimage_eq_mul (project S '' A) (project T '' B)
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  rw [he S A ha, he T B hb] at hu
  simp only [measureReal_def, hu, ENNReal.toReal_mul]

/-- A prefix event through index `a-1` and a following event on
the next `b` observations. Both are expressed on unshifted data. -/
theorem consecutive [Countable X] [MeasurableSingletonClass X]
    (q : Measure X) [IsProbabilityMeasure q] {a b : ℕ} {A B : Set (ℕ → X)}
    (ha : ∀ ω ω', (∀ i ∈ Finset.range a, ω i = ω' i) → ω ∈ A → ω' ∈ A)
    (hb : ∀ ω ω', (∀ i ∈ Finset.range b, ω i = ω' i) → ω ∈ B → ω' ∈ B) :
    (law q).real (A ∩ (fun (ω : ℕ → X) j => ω (a+j)) ⁻¹' B)ᶜ =
      1 - (law q).real A * (law q).real B := by
  let shift := fun (ω : ℕ → X) (j : ℕ) => ω (a + j)
  have hiid : IsIIDSample q (fun j => obs (a+j)) (law q) :=
    ⟨fun _ => (iid q).measurePreserving _, (iid q).indep.precomp (add_right_injective _)⟩
  have hμ : MeasurePreserving shift (law q) (law q) := preserving hiid
  have hs (ω ω') (hw : ∀ k ∈ Finset.Ico a (a+b), ω k = ω' k)
      (hω : ω ∈ shift ⁻¹' B) : ω' ∈ shift ⁻¹' B :=
    hb _ _ (fun l hl => hw (a+l) (Finset.mem_Ico.mpr
      ⟨Nat.le_add_right .., Nat.add_lt_add_left (Finset.mem_range.mp hl) a⟩)) hω
  have hab : Disjoint (Finset.range a) (Finset.Ico a (a+b)) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (Finset.mem_range.mp h₁).not_ge (Finset.mem_Ico.mp h₂).1
  have hm := cylinder_measurable hb
  change (law q).real (A ∩ shift ⁻¹' B)ᶜ = _
  rw [measureReal_compl ((cylinder_measurable ha).inter (hμ.measurable hm)), probReal_univ,
    cylinder_independent q hab ha hs, hμ.measureReal_preimage hm.nullMeasurableSet]

end Stream

namespace Basin

variable [Fintype I] {D : I → Basin q} {i : I} {Z : Ω' → I → ℝ} {β : ℝ}

/-- An absolute margin in standardized units. -/
def cone (D : I → Basin q) (i : I) (M : ℝ) : Set (I → ℝ) :=
  {z | ∀ j ∈ rivals D i, M < z i - z j}

omit [IsProbabilityMeasure q] in
theorem cone_open (D : I → Basin q) (i : I) (M : ℝ) : IsOpen (cone D i M) := by
  have he : cone D i M = ⋂ j ∈ rivals D i, {z : I → ℝ | M < z i - z j} := by
    ext
    simp only [cone, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isOpen_biInter_finset fun j _ =>
    isOpen_lt continuous_const ((continuous_apply _).sub (continuous_apply _))

omit [IsProbabilityMeasure q] in
theorem cone_convex (D : I → Basin q) (i : I) (M : ℝ) : Convex ℝ (cone D i M) := by
  intro x hx y hy a b ha hb he j hj
  change M < a * x i + b * y i - (a * x j + b * y j)
  have hx' := sub_pos.mpr (hx j hj)
  have hy' := sub_pos.mpr (hy j hj)
  have hh := mul_nonneg ha hx'.le
  rcases hb.eq_or_lt with h|h
  · subst b
    simp only [add_zero] at he
    simpa [he] using hx j hj
  linarith [mul_pos h hy', congrArg (· * M) he]

theorem Joint.cone_pos (h : Joint D i β Xs P Z Q) (hi : Vertex D i)
    (hint : ∀ j, Integrable (D j).reference q)
    (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q) (M : ℝ) :
    Q.map Z (cone D i M) ≠ 0 := by
  have := h.isGaussian
  have hc (j : I) : ∫ z, z j ∂Q.map Z = 0 := by
    rw [integral_map h.limit.aemeasurable_limit (measurable_pi_apply j).aestronglyMeasurable]
    exact h.centered j
  have hp : Q.map Z (region D i) ≠ 0 := by
    rw [Measure.map_apply_of_aemeasurable h.limit.aemeasurable_limit
      (region_open D i).measurableSet]
    exact fun hz => ((h.chance_pos_iff hint h₂ i).mpr hi).ne'
      (by rw [chance, measureReal_def, hz, ENNReal.toReal_zero])
  refine Gaussian.positive_of_scaling hc hp (cone_open ..) (cone_convex ..) ?_
  intro z hz
  have hu (j : ↥(rivals D i)) : ∀ᶠ c : ℝ in atTop, M < c * (z i - z j) :=
    (tendsto_id.atTop_mul_const (sub_pos.mpr (hz j j.property))).eventually_gt_atTop _
  obtain ⟨c, he⟩ := (eventually_all.mpr hu).exists
  exact ⟨c, fun j hj => by simpa [mul_sub] using he ⟨j, hj⟩⟩

/-- The same limit governs the raw data contrasts, before any prior
or complexity penalty. -/
def contrasts (D : I → Basin q) (i : I) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (j : I) :=
  (√n)⁻¹ * (Walk.sum ((D j).contrast (D i)) Xs n ω - n * ((D i).loss - (D j).loss))

omit [IsProbabilityMeasure q] in
theorem Joint.contrast_limit (h : Joint D i β Xs P Z Q) (hiid : IsIIDSample q Xs P)
    (hβ : 0 < β) (hr : ∀ j, Tight P ((D j).residual β Xs)) :
    TendstoInDistribution (contrasts D i Xs) atTop Z (fun _ => P) Q := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h.limit ?_ ?_
  · let Y (x : ℕ × Ω) := contrasts D i Xs x.1 x.2 - field D i β Xs x.1 x.2
    refine (tendsto_inProbability_iff (f := Y) (a := 0)).mp (tendsto_pi_nhds.mpr fun j => ?_)
    have ht := ((D j).deviation_error (D i) hβ (hr j) (hr i) (r := 0) (by simp)).neg
    simp only [neg_zero, neg_sub] at ht
    exact ht
  intro n
  refine AEMeasurable.of_eval fun j => Measurable.aemeasurable ?_
  have hm : Measurable ((D j).contrast (D i)) :=
    (D j).measurable_reference.sub (D i).measurable_reference
  have hs : Measurable (Walk.sum ((D j).contrast (D i)) Xs n) :=
    Finset.measurable_fun_sum (Finset.range n)
      (f := fun k ω => (D j).contrast (D i) (Xs k ω)) fun k _ =>
        hm.comp (hiid.measurePreserving k).measurable
  exact (hs.sub_const ((n : ℝ) * ((D i).loss - (D j).loss))).const_mul (√n)⁻¹

/-- All margins are simultaneous. Multiplying pairwise CLT
probabilities would lose the dependence between rivals. -/
theorem Joint.advantage (h : Joint D i β Xs P Z Q) (hiid : IsIIDSample q Xs P)
    (hβ : 0 < β) (hi : Vertex D i)
    (hint : ∀ j, Integrable (D j).reference q)
    (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q)
    (hr : ∀ j, Tight P ((D j).residual β Xs)) (M : ℝ) :
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      δ ≤ P.real {ω | ∀ j ∈ rivals D i, M * √n < Walk.sum ((D i).contrast (D j)) Xs n ω} := by
  have ht := h.contrast_limit hiid hβ hr
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht.tendsto (cone_open D i M)
  change Q.map Z (cone D i M) ≤
    liminf (fun n => P.map (contrasts D i Xs n) (cone D i M)) atTop at hl
  obtain ⟨δ, hd, hp⟩ := exists_between (pos_iff_ne_zero.mpr (h.cone_pos hi hint h₂ M))
  refine ⟨δ.toReal, ENNReal.toReal_pos hd.ne' (hp.trans_le le_top).ne,
    ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf
    (u := fun n => P.map (contrasts D i Xs n) (cone D i M)) (hp.trans_le hl), eventually_gt_atTop 0]
    with n hn hN
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n)
    (cone_open D i M).measurableSet] at hn
  refine ENNReal.toReal_mono (measure_ne_top _ _) (hn.le.trans (measure_mono ?_))
  intro ω hw j hj
  have hj' := ((mem_rivals i j).mp hj).1
  have he : contrasts D i Xs n ω i - contrasts D i Xs n ω j =
      (√n)⁻¹ * Walk.sum ((D i).contrast (D j)) Xs n ω := by
    simp only [contrasts, hj', Walk.sum, contrast, Pi.sub_apply, Finset.sum_sub_distrib,
      sub_self, Finset.sum_const_zero, mul_zero, sub_zero]
    ring
  have hh := hw j hj
  rw [he, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at hh
  exact hh

end Basin

namespace Walk

open Frequencies

variable [Finite X] [Nonempty X] [MeasurableSingletonClass X]

/-- Uniform over every date up to N and any fixed finite family of
centered contrasts. This estimate costs no factor growing with N. -/
theorem controlled_prefix (hiid : IsIIDSample q Xs P) (f : I → X → ℝ)
    (J : Finset I) (h₀ : ∀ j ∈ J, ∫ x, f j x ∂q = 0) :
    ∃ K > (0 : ℝ), ∀ N : ℕ, 0 < N →
      1 / 2 ≤ P.real {ω | ∀ n ≤ N, ∀ j ∈ J, |sum (f j) Xs n ω| ≤ K * √N} := by
  let := Fintype.ofFinite X
  have hn := peak_bound hiid
  obtain ⟨C, _, hc⟩ := hn.tail
  have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at ht
  obtain ⟨t, hp, hu⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2))).exists
  let E (j : I) := ∫ x, (f j x)^2 ∂q
  have he (j) : 0 ≤ E j := integral_nonneg fun _ => sq_nonneg _
  let L := ∑ j ∈ J, E j
  have hl : 0 ≤ L := Finset.sum_nonneg fun j _ => he j
  have hw := weight_nonneg q
  refine ⟨1 + L / 2 + weight q * t, by positivity, fun N hN => ?_⟩
  let A := {ω | 2 * t ≤ peakError q Xs N ω}
  have hm : MeasurableSet A := measurableSet_le measurable_const (hn.measurable N)
  have hh : P.real A ≤ 1 / 2 := (hc N (2*t) (by positivity)).trans
    (by rw [show -(2*t)/2 = -t by ring]; exact hu.le)
  refine le_trans (b := P.real Aᶜ) (by rw [measureReal_compl hm, probReal_univ]; linarith)
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [regular hiid] with ω hw' hω n hle j hj
  have hω' : peakError q Xs N ω < 2 * t := lt_of_not_ge hω
  rcases Nat.eq_zero_or_pos n with rfl|hp'
  · simp only [sum, Finset.range_zero, Finset.sum_empty, abs_zero]
    positivity
  have ha : 0 < (n : ℝ) := by positivity
  have hb : 0 < √(N : ℝ) := by positivity
  have hd := hw'.bound n hp' (f j) (n / √N) (by positivity)
  rw [h₀ j hj, mul_zero, sub_zero, show (n : ℝ) / (2 * (n / √N)) = √N / 2 by field_simp] at hd
  have hu' := peak_dominates (Y := fun x i => centered q x ∘ Xs i)
    hp' hle (le_of_eq (div_mul_cancel₀ (N : ℝ) ha.ne').symm) ω
  have hv : countError q Xs n ω ≤ 4 * (N / (n : ℝ)) * (2 * t) :=
    hu'.trans (mul_le_mul_of_nonneg_left hω'.le (by positivity))
  have hs : E j ≤ L := Finset.single_le_sum (fun a _ => he a) hj
  refine hd.trans ((add_le_add (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ √N / 2))
    (mul_le_mul_of_nonneg_left hv (by positivity))).trans ?_)
  rw [show (n : ℝ) / √N * weight q / 8 * (4 * (N / n) * (2 * t)) =
      √N * (weight q * t) by field_simp; rw [sq_sqrt (Nat.cast_nonneg _)]; ring]
  linarith

end Walk

namespace Basin

open Rati.SLT.Phase.Stream

variable [Fintype I] {D : I → Basin q} {i : I} {Z : Ω' → I → ℝ} {β : ℝ}

/-- A square-root lead on every date of a prescribed interval. -/
def lead (D : I → Basin q) (i : I) (s t : ℕ) : Set (ℕ → X) :=
  {ω | ∀ n ∈ Icc s t, ∀ j ∈ rivals D i,
    √(n : ℝ) ≤ Walk.sum ((D i).contrast (D j)) obs n ω}

omit [IsProbabilityMeasure q] in
theorem lead_perm (D : I → Basin q) (i : I) (s t : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (e : Equiv.Perm ℕ) (k : ℕ) (hk : FixesTail e k) (ω : ℕ → X) :
    ∀ᶠ n in atTop, ω ∘ e ∈ lead D i (s n) (t n) ↔ ω ∈ lead D i (s n) (t n) := by
  filter_upwards [hs.eventually_ge_atTop k] with n hn
  have he (l : ℕ) (hl : l ∈ Icc (s n) (t n)) (j : I) :
      Walk.sum ((D i).contrast (D j)) obs l (ω ∘ e) =
        Walk.sum ((D i).contrast (D j)) obs l ω :=
    sum_symmetric _ l e (fun a ha => hk a (hn.trans (hl.1.trans ha))) _ _ (fun _ _ => rfl)
  exact ⟨fun h l hl j hj => (h l hl j hj).trans_eq (he l hl j),
    fun h l hl j hj => (h l hl j hj).trans_eq (he l hl j).symm⟩

variable [Finite X] [Nonempty X] [MeasurableSingletonClass X]

/-- Reserve enough lead at s to pay for fluctuations through t.
Only the ratio t/s, not the number of intervening dates, affects
the resulting lower probability. -/
theorem Joint.frequentBlocks (h : Joint D i β obs (law q) Z Q) (hβ : 0 < β)
    (hi : Vertex D i) (hr : ∀ j, Tight (law q) ((D j).residual β obs))
    (s t : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    {C : ℝ} (hc : 0 < C) (ht : ∀ᶠ n in atTop, s n ≤ t n ∧ (t n : ℝ) ≤ C * s n) :
    FrequentBlocks q (fun n => lead D i (s n) (t n)) := by
  let f := fun j => (D i).contrast (D j)
  have hc₀ (j) (hj : j ∈ rivals D i) : ∫ x, f j x ∂q = 0 := by
    unfold f
    rw [contrast_mean _ _ Integrable.of_finite Integrable.of_finite,
      ((mem_rivals i j).mp hj).1, sub_self]
  obtain ⟨K, hk, hu⟩ := Walk.controlled_prefix (iid q) f (rivals D i) hc₀
  let M := (K + 1) * √C
  obtain ⟨δ, hd, he⟩ := h.advantage (iid q) hβ hi (fun _ => Integrable.of_finite)
    (fun _ => Walk.finite_lp _ _) hr M
  have hd' := le_trans he.exists.choose_spec (measureReal_le_one (μ := law q))
  refine ⟨lead_perm D i s t hs, 1 - δ/2, ⟨by linarith, by linarith⟩, ?_⟩
  filter_upwards [hs.eventually he, hs.eventually_gt_atTop 0, ht] with n hn hp hn'
  let a := s n
  let b := t n
  let shift := fun (ω : ℕ → X) (j : ℕ) => ω (a + j)
  let A := {ω | ∀ j ∈ rivals D i, M * √(a:ℝ) < Walk.sum (f j) obs a ω}
  let B := {ω | ∀ k ≤ b, ∀ j ∈ rivals D i, |Walk.sum (f j) obs k ω| ≤ K * √b}
  have ha (ω ω') (hw : ∀ k ∈ Finset.range a, ω k = ω' k) (hω : ω ∈ A) : ω' ∈ A := by
    intro j hj
    refine (hω j hj).trans_eq ?_
    exact Finset.sum_congr rfl fun k hk => congrArg (f j) (hw k hk)
  have hb (ω ω') (hω : ∀ k ∈ Finset.range b, ω k = ω' k) (hw : ω ∈ B) : ω' ∈ B := by
    intro k hle j hj
    have hh : Walk.sum (f j) obs k ω' = Walk.sum (f j) obs k ω :=
      Finset.sum_congr rfl fun l hl =>
        congrArg (f j) (hω l (Finset.range_mono hle hl)).symm
    rw [hh]
    exact hw k hle j hj
  refine (measureReal_mono (s₂ := (A ∩ shift ⁻¹' B)ᶜ) ?_).trans ?_
  · intro ω hw hω
    apply hw
    intro m hm j hj
    obtain ⟨k, he⟩ := Nat.exists_eq_add_of_le hm.1
    have hs : Walk.sum (f j) obs m ω =
        Walk.sum (f j) obs a ω + Walk.sum (f j) obs k (shift ω) := by
      rw [he, Walk.sum, Finset.sum_range_add]
      rfl
    have h₀ : √(m : ℝ) ≤ √(b : ℝ) := sqrt_le_sqrt (Nat.cast_le.mpr hm.2)
    have h₁ : √(b : ℝ) ≤ √C * √(a : ℝ) := by
      rw [← sqrt_mul hc.le]
      exact sqrt_le_sqrt hn'.2
    have h₂ := hω.1 j hj
    have h₃ := (abs_le.mp (hω.2 k (le_trans (he ▸ Nat.le_add_left k (s n) : k ≤ m)
      hm.2) j hj)).1
    change √(m : ℝ) ≤ Walk.sum (f j) obs m ω
    rw [hs]
    unfold M at h₂
    linarith [mul_le_mul_of_nonneg_left h₁ hk.le]
  rw [consecutive q ha hb]
  refine sub_le_sub_left ?_ _
  rw [div_eq_mul_one_div]
  exact mul_le_mul hn (hu b (hp.trans_le hn'.1)) (by norm_num) measureReal_nonneg

omit [IsProbabilityMeasure q] [Nonempty X] [MeasurableSingletonClass X] in
/-- One strict empirical win on supported data forces the vertex
condition. A competing convex combination rules it out pointwise. -/
theorem vertex_of_lead {ω : ℕ → X} (hw : ∀ n, q {ω n} ≠ 0)
    {s t : ℕ} (hs : 0 < s) (ht : s ≤ t) (he : ω ∈ lead D i s t) : Vertex D i := by
  rw [vertex_iff]
  rintro ⟨w, hn, hsum, hu⟩
  have he' : ∑ j, w j * Walk.sum ((D i).contrast (D j)) obs s ω = 0 := by
    simp only [Walk.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => ae_iff_of_countable.mp hu (ω k) (hw k)
  have hp := mul_pos hsum (by positivity : 0 < √(s : ℝ))
  rw [Finset.sum_mul] at hp
  exact hp.not_ge (le_trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (he s ⟨le_rfl, ht⟩ j j.property) (hn j)) he'.le)

/-- A vertex is precisely a reference that wins whole late intervals
of bounded relative duration, with a square-root margin, infinitely
often almost surely. Endpoints may overlap or leave arbitrarily long gaps. -/
theorem Joint.vertex_iff_blocks (h : Joint D i β obs (law q) Z Q) (hβ : 0 < β)
    (hr : ∀ j, Tight (law q) ((D j).residual β obs))
    (s t : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    {C : ℝ} (hc : 0 < C) (ht : ∀ᶠ n in atTop, s n ≤ t n ∧ (t n : ℝ) ≤ C * s n) :
    Vertex D i ↔ ∀ᵐ ω ∂law q, ∃ᶠ n in atTop, ω ∈ lead D i (s n) (t n) := by
  refine ⟨fun hi => (h.frequentBlocks hβ hi hr s t hs hc ht).recur, ?_⟩
  intro he
  let := Fintype.ofFinite X
  obtain ⟨ω, hw, ha⟩ := ((Frequencies.regular (iid q)).and he).exists
  obtain ⟨_, hl, hh, ht'⟩ := (ha.and_eventually ((hs.eventually_gt_atTop 0).and ht)).exists
  exact vertex_of_lead hw.support hh ht'.1 hl

end Basin

namespace Basin.OnLine

omit [IsProbabilityMeasure q]

variable [Fintype I] {D : I → Basin q} {a : I → ℝ} {f : X → ℝ} {i j : I}

omit [Fintype I] in
private theorem faithful (h : OnLine D a f) (b : ℝ)
    (he : ∀ᵐ x ∂q, b * f x = 0) : b = 0 := by
  by_contra hb
  have hf : f =ᵐ[q] 0 := he.mono fun x hx => (mul_eq_zero.mp hx).resolve_left hb
  exact h.variance.ne' ((variance_congr hf).trans (variance_zero q))

omit [Fintype I] in
theorem reference_iff (h : OnLine D a f) (hi : ∀ k, (D i).loss ≤ (D k).loss)
    (hj : (D j).loss = (D i).loss) :
    (D i).reference =ᵐ[q] (D j).reference ↔ a i = a j := by
  constructor
  · intro he
    apply Eq.symm
    apply sub_eq_zero.mp
    apply h.faithful
    filter_upwards [h.parallel i j hi hj, he] with x hx hx'
    rw [← hx, contrast, Pi.sub_apply, hx', sub_self]
  intro he
  filter_upwards [h.parallel i j hi hj] with x hx
  simp only [contrast, Pi.sub_apply, he, sub_self, zero_mul] at hx
  exact (sub_eq_zero.mp hx).symm

/-- For an affine family of tied references the vertices are exactly
the extreme slopes. Slopes may be repeated, and higher-loss references
place no constraint on the interval. -/
theorem vertex_iff_extreme (h : OnLine D a f) (hi : ∀ k, (D i).loss ≤ (D k).loss) :
    Vertex D i ↔ (∀ j, (D j).loss = (D i).loss → a i ≤ a j) ∨
      (∀ j, (D j).loss = (D i).loss → a j ≤ a i) := by
  constructor
  · intro hv
    by_contra! hno
    obtain ⟨⟨j, hj, hji⟩, ⟨k, hk, hik⟩⟩ := hno
    have hj' := (mem_rivals i j).mpr ⟨hj, mt (h.reference_iff hi hj).mp hji.ne'⟩
    have hk' := (mem_rivals i k).mpr ⟨hk, mt (h.reference_iff hi hk).mp hik.ne⟩
    have hp := sub_pos.mpr (hji.trans hik)
    have ht : (a k - a i) / (a k - a j) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hik.le) hp.le, (div_le_one hp).mpr (by linarith)⟩
    refine not_vertex_of_segment hj' hk' ht ?_ hv
    filter_upwards [h.parallel i j hi hj, h.parallel i k hi hk] with x hx hy
    simp only [contrast, Pi.sub_apply] at hx hy
    rw [sub_eq_iff_eq_add.mp hx, sub_eq_iff_eq_add.mp hy]
    field_simp
    ring
  intro ht
  rw [vertex_iff]
  rintro ⟨w, hw, hs, he⟩
  have hsum : (∑ j, w j * (a i - a j)) = 0 := by
    apply h.faithful
    have hh (j : ↥(rivals D i)) :=
      h.parallel i j hi ((mem_rivals i j).mp j.property).1
    filter_upwards [he, ae_all_iff.mpr hh] with x hx hy
    rw [Finset.sum_mul, ← hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hu := hy j
    simp only [contrast, Pi.sub_apply] at hu ⊢
    rw [mul_assoc, ← neg_sub (a j), neg_mul, ← hu, neg_sub]
  have hne (j : ↥(rivals D i)) : a i ≠ a j := by
    obtain ⟨hj, hj'⟩ := (mem_rivals i j).mp j.property
    exact mt (h.reference_iff hi hj).mpr hj'
  have hp' : ∃ j, 0 < w j := by
    by_contra! hno
    exact hs.not_ge (Finset.sum_nonpos fun j _ => hno j)
  obtain ⟨j, hp⟩ := hp'
  have hj := Finset.mem_univ j
  rcases ht with ht | ht
  · have hm (k : ↥(rivals D i)) := (ht k ((mem_rivals i k).mp k.property).1).lt_of_ne (hne k)
    exact hsum.not_lt (Finset.sum_neg' (fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw _) (sub_nonpos.mpr (hm k).le))
      ⟨j, hj, mul_neg_of_pos_of_neg hp (sub_neg.mpr (hm j))⟩)
  have hm (k : ↥(rivals D i)) :=
    (ht k ((mem_rivals i k).mp k.property).1).lt_of_ne (hne k).symm
  exact hsum.not_gt (Finset.sum_pos' (fun k _ =>
    mul_nonneg (hw _) (sub_nonneg.mpr (hm k).le))
    ⟨j, hj, mul_pos hp (sub_pos.mpr (hm j))⟩)

end Basin.OnLine
end Rati.SLT.Phase
