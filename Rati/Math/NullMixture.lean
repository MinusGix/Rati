/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.NullLearner
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Prod

/-!
# What the two demands settle for a learner

* `exchangeable_eq_mix`: de Finetti's theorem for a finite alphabet. The mixing law is a limit of
  the laws of the observed frequencies.
* `learner_beliefs`: take a learner and a region that finite changes never affect. The beliefs that
  keep the odds and give the region probability one are exactly the mixtures of coins that give the
  region probability one. The odds between those coins are left open.
* `learns_mix`: a mixture of coins learns, unless two draws from the prior always agree. So the
  hypotheses hold in the intended case.

See `docs/threads/PROBABILITY_ZERO.md`, Claim C.
-/

-- The new `Convexity.StdSimplex` does not yet have the topology and compactness used here.
set_option linter.deprecated false

namespace Rati.Math.NullBelief

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal BigOperators

variable {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]

/-! ### Coins and mixtures of coins -/

/-- The law on letters given by a point of the simplex. -/
noncomputable def letter (p : stdSimplex ℝ α) : Measure α :=
  ∑ a, ENNReal.ofReal (p.1 a) • Measure.dirac a

theorem letter_singleton (p : stdSimplex ℝ α) (a : α) : letter p {a} = ENNReal.ofReal (p.1 a) := by
  classical
  simp [letter, Measure.finsetSum_apply, indicator, Finset.sum_ite_eq']

instance (p : stdSimplex ℝ α) : IsProbabilityMeasure (letter p) := ⟨by
  simp only [letter, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => p.2.1 a, p.2.2, ENNReal.ofReal_one]⟩

/-- Independent observations with letter probabilities `p`. -/
noncomputable def coin (p : stdSimplex ℝ α) : Measure (ℕ → α) := Measure.infinitePi fun _ => letter p

instance (p : stdSimplex ℝ α) : IsProbabilityMeasure (coin p) := by unfold coin; infer_instance

theorem coin_cell (p : stdSimplex ℝ α) {n : ℕ} (u : Fin n → α) :
    coin p (cell u) = ENNReal.ofReal (∏ i, p.1 (u i)) := by
  rw [coin, infinitePi_cell, ENNReal.ofReal_prod_of_nonneg fun i _ => p.2.1 _]
  simp [letter_singleton]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem continuous_prod {n : ℕ} (u : Fin n → α) :
    Continuous fun p : stdSimplex ℝ α => ∏ i, p.1 (u i) :=
  continuous_finsetProd _ fun i _ => (continuous_apply (u i)).comp continuous_subtype_val

theorem measurable_coin : Measurable (coin : stdSimplex ℝ α → Measure (ℕ → α)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_cells
    isPiSystem_cells ?_
  rintro _ (rfl | ⟨n, u, rfl⟩)
  · simp
  · simp only [coin_cell]
    exact (continuous_prod u).measurable.ennreal_ofReal

/-- Draw a coin from `Q`, then toss it forever. -/
noncomputable def mix (Q : Measure (stdSimplex ℝ α)) : Measure (ℕ → α) := Q.bind coin

theorem mix_apply (Q : Measure (stdSimplex ℝ α)) {Z : Set (ℕ → α)} (hZ : MeasurableSet Z) :
    mix Q Z = ∫⁻ p, coin p Z ∂Q :=
  Measure.bind_apply hZ measurable_coin.aemeasurable

instance (Q : Measure (stdSimplex ℝ α)) [IsProbabilityMeasure Q] : IsProbabilityMeasure (mix Q) :=
  ⟨by rw [mix_apply _ MeasurableSet.univ]; simp⟩

theorem integrable_prod (Q : Measure (stdSimplex ℝ α)) [IsFiniteMeasure Q] {n : ℕ}
    (u : Fin n → α) : Integrable (fun p : stdSimplex ℝ α => ∏ i, p.1 (u i)) Q := by
  refine Integrable.of_bound (continuous_prod u).measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => p.2.1 _)]
  exact Finset.prod_le_one₀ (fun i _ => p.2.1 _) fun i _ =>
    (Finset.single_le_sum (fun a _ => p.2.1 a) (Finset.mem_univ (u i))).trans p.2.2.le

theorem mix_cell (Q : Measure (stdSimplex ℝ α)) [IsFiniteMeasure Q] {n : ℕ} (u : Fin n → α) :
    mix Q (cell u) = ENNReal.ofReal (∫ p, ∏ i, p.1 (u i) ∂Q) := by
  rw [mix_apply _ (measurableSet_cell u), ofReal_integral_eq_lintegral_ofReal (integrable_prod Q u)
    (Eventually.of_forall fun p => Finset.prod_nonneg fun i _ => p.2.1 _)]
  simp [coin_cell]

theorem exchangeable_mix (Q : Measure (stdSimplex ℝ α)) [IsFiniteMeasure Q] :
    Exchangeable (mix Q) := by
  intro n u π
  rw [mix_cell, mix_cell]
  congr 2
  funext p
  exact Equiv.prod_comp π fun i => p.1 (u i)

/-! ### De Finetti's theorem -/

/-- Averaging over the first `N` observations gives the probability of the cell up to repeated
choices of the same observation, which become rare. -/
theorem tendsto_integral_freq {ν : Measure (ℕ → α)} [IsProbabilityMeasure ν] (h : Exchangeable ν)
    {n : ℕ} (u : Fin n → α) :
    Tendsto (fun N : ℕ => ∫ x, ∏ j, freq (u j) N x ∂ν) atTop (𝓝 (ν.real (cell u))) := by
  classical
  let R : ℕ → ℝ := fun N => (N.descFactorial n : ℝ) / (N : ℝ) ^ n
  have hR : Tendsto R atTop (𝓝 1) := by
    have : ∀ k : ℕ, Tendsto (fun N : ℕ => (N.descFactorial k : ℝ) / (N : ℝ) ^ k) atTop (𝓝 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : Tendsto (fun N : ℕ => 1 - (k : ℝ) / N) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
        have := h1.mul ih
        rw [sub_zero, one_mul] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop k] with N hN
        have : (N : ℝ) ≠ 0 := by
          have : 0 < N := by omega
          positivity
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hN.le, pow_succ]
        field_simp
    exact this n
  have bound : ∀ N : ℕ, 0 < N →
      |∫ x, ∏ j, freq (u j) N x ∂ν - ν.real (cell u)| ≤ 1 - R N := by
    intro N hN
    have hN0 : (0 : ℝ) < (N : ℝ) ^ n := by positivity
    let E : (Fin n → Fin N) → Set (ℕ → α) := fun s => {x | ∀ j, x (s j) = u j}
    have hE : ∀ s, MeasurableSet (E s) := by
      intro s
      rw [show E s = ⋂ j : Fin n, (fun x : ℕ → α => x (s j)) ⁻¹' {u j} by ext; simp [E]]
      exact MeasurableSet.iInter fun j => measurable_pi_apply _ (measurableSet_singleton _)
    have hprod : ∀ x, ∏ j, freq (u j) N x =
        (∑ s : Fin n → Fin N, indicator (E s) (1 : (ℕ → α) → ℝ) x) / (N : ℝ) ^ n := by
      intro x
      unfold freq
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [Finset.sum_range]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hx : x ∈ E s
      · have hx' : ∀ j, x (s j) = u j := hx
        simp [hit, hx, hx']
      · obtain ⟨j, hj⟩ := not_forall.mp hx
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hit, hj])]
        simp [hx]
    have hi : ∀ s, Integrable (indicator (E s) (1 : (ℕ → α) → ℝ)) ν :=
      fun s => (integrable_const (1 : ℝ)).indicator (hE s)
    have e1 : ∫ x, ∏ j, freq (u j) N x ∂ν = (∑ s, ν.real (E s)) / (N : ℝ) ^ n := by
      simp only [hprod]
      rw [integral_div, integral_finsetSum _ fun s _ => hi s]
      simp only [integral_indicator_one (hE _)]
    have hinj : ∀ s : Fin n → Fin N, Function.Injective s → ν.real (E s) = ν.real (cell u) := by
      intro s hs
      rw [measureReal_def, measureReal_def]
      congr 1
      exact h.read u (σ := fun j => (s j : ℕ)) (Fin.val_injective.comp hs)
    have hcard : ((Finset.univ.filter fun s : Fin n → Fin N => Function.Injective s).card : ℝ) =
        N.descFactorial n := by
      rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
        Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have e2 : ∫ x, ∏ j, freq (u j) N x ∂ν - ν.real (cell u) =
        (∑ s, (ν.real (E s) - ν.real (cell u))) / (N : ℝ) ^ n := by
      rw [e1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    rw [e2, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    calc |∑ s, (ν.real (E s) - ν.real (cell u))|
        ≤ ∑ s, |ν.real (E s) - ν.real (cell u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin n → Fin N, (1 - if Function.Injective s then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs : Function.Injective s
          · simp [hinj s hs, hs]
          · rw [if_neg hs, sub_zero, abs_le]
            constructor <;> linarith [measureReal_nonneg (μ := ν) (s := E s),
              measureReal_nonneg (μ := ν) (s := cell u), measureReal_le_one (μ := ν) (s := E s),
              measureReal_le_one (μ := ν) (s := cell u)]
      _ = (1 - R N) * (N : ℝ) ^ n := by
          rw [Finset.sum_sub_distrib, Finset.sum_boole, hcard]
          simp [R]
          field_simp
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun N => 1 - R N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hR
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.dist_eq]
  exact bound N hN

/-- The observed frequencies after `N + 1` observations, as a point of the simplex. -/
noncomputable def observed (N : ℕ) (x : ℕ → α) : stdSimplex ℝ α :=
  ⟨fun a => freq a (N + 1) x, fun a =>
    div_nonneg (Finset.sum_nonneg fun i _ => (hit_mem a i x).1) (Nat.cast_nonneg _), by
    classical
    have : (((N + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
    unfold freq
    rw [← Finset.sum_div, Finset.sum_comm, div_eq_one_iff_eq this]
    have : ∀ i, ∑ a, hit a i x = 1 := fun i => by
      simp [hit, indicator, Finset.sum_ite_eq]
    simp [this]⟩

theorem measurable_observed (N : ℕ) : Measurable (observed (α := α) N) :=
  Measurable.subtype_mk <| measurable_pi_iff.mpr fun a =>
    (Finset.measurable_fun_sum _ fun i _ => measurable_hit a i).div_const _

/-- **De Finetti's theorem**, for a finite alphabet. If the order of observations does not matter,
the law draws a coin and tosses it forever. -/
theorem exchangeable_eq_mix {ν : Measure (ℕ → α)} [IsProbabilityMeasure ν] (h : Exchangeable ν) :
    ∃ Q : Measure (stdSimplex ℝ α), IsProbabilityMeasure Q ∧ ν = mix Q := by
  haveI : CompactSpace (stdSimplex ℝ α) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ α)
  let b : ℕ → ProbabilityMeasure (stdSimplex ℝ α) := fun N =>
    ⟨ν.map (observed N), ⟨by
      rw [Measure.map_apply (measurable_observed N) MeasurableSet.univ]; simp⟩⟩
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨Q, -, hQ⟩ := (isCompact_univ (X := ProbabilityMeasure (stdSimplex ℝ α))).ultrafilter_le_nhds
    (F.map b) (by simp)
  have hQ : Tendsto b F (𝓝 Q) := hQ
  refine ⟨Q, inferInstance, ext_cell fun n u => ?_⟩
  let g : BoundedContinuousFunction (stdSimplex ℝ α) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, continuous_prod u⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) g
  have h2 : Tendsto (fun N => ∫ p, g p ∂(b N : Measure (stdSimplex ℝ α))) F
      (𝓝 (ν.real (cell u))) := by
    have := ((tendsto_integral_freq h u).comp (tendsto_add_atTop_nat 1)).mono_left
      (Ultrafilter.of_le (atTop : Filter ℕ))
    refine this.congr fun N => ?_
    change _ = ∫ p, g p ∂(ν.map (observed N))
    rw [integral_map (measurable_observed N).aemeasurable
      g.continuous.measurable.aestronglyMeasurable]
    rfl
  have h3 := tendsto_nhds_unique h2 h1
  rw [mix_cell, ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def, h3]
  rfl

/-! ### Claim C -/

/-- **What the two demands settle.** Take a learner and a measurable region that finite changes
never affect. The beliefs that keep the odds and give the region probability one are exactly the
mixtures of coins that give the region probability one. -/
theorem learner_beliefs {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Exchangeable μ) (hpos : ∀ {n : ℕ} (u : Fin n → α), μ (cell u) ≠ 0) (hl : Learns μ)
    {Z : Set (ℕ → α)} (hZ : MeasurableSet Z)
    (htail : ∀ {n : ℕ} (u : Fin n → α), tails Z u = Z) :
    (KeepsOdds μ Z ν ∧ ∀ᵐ x ∂ν, x ∈ Z) ↔
      ∃ Q : Measure (stdSimplex ℝ α), IsProbabilityMeasure Q ∧ ν = mix Q ∧
        ∀ᵐ p ∂Q, ∀ᵐ x ∂coin p, x ∈ Z := by
  have key : ∀ Q : Measure (stdSimplex ℝ α),
      (∀ᵐ x ∂mix Q, x ∈ Z) ↔ ∀ᵐ p ∂Q, ∀ᵐ x ∂coin p, x ∈ Z := by
    intro Q
    have : (∀ᵐ x ∂mix Q, x ∈ Z) ↔ mix Q Zᶜ = 0 := Iff.rfl
    rw [this, mix_apply _ hZ.compl,
      lintegral_eq_zero_iff (f := fun p => coin p Zᶜ)
        ((Measure.measurable_coe hZ.compl).comp measurable_coin)]
    rfl
  constructor
  · rintro ⟨h, hν⟩
    obtain ⟨Q, hQ, rfl⟩ := exchangeable_eq_mix
      (h.exchangeable hμ hpos fun u v => by rw [htail, htail])
    exact ⟨Q, hQ, rfl, (key Q).mp hν⟩
  · rintro ⟨Q, hQ, rfl, h⟩
    have hν := (key Q).mpr h
    refine ⟨⟨fun u hu => ?_, fun u v hf _ => ?_⟩, hν⟩
    · obtain ⟨x, hx⟩ := hν.exists
      rw [htail] at hu
      exact absurd hx (by simp [hu])
    · obtain ⟨π, rfl⟩ := hl u v hf
      rw [hμ u π, exchangeable_mix Q u π]

/-! ### A mixture of coins learns -/

/-- The number of heads. -/
def heads {n : ℕ} (u : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => u i = true).card

theorem prod_heads (p : stdSimplex ℝ Bool) {n : ℕ} (u : Fin n → Bool) :
    ∏ i, p.1 (u i) = p.1 true ^ heads u * (1 - p.1 true) ^ (n - heads u) := by
  have hf : p.1 false = 1 - p.1 true := by
    have := p.2.2
    rw [Fintype.sum_bool] at this
    linarith
  have hc : (Finset.univ.filter fun i => ¬ u i = true).card = n - heads u := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => u i = true)
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold heads
    omega
  rw [← Finset.prod_filter_mul_prod_filter_not _ fun i => u i = true]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => p.1 true) fun i hi => by
      rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
    rfl
  · rw [Finset.prod_congr rfl (g := fun _ => 1 - p.1 true) fun i hi => by
      rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2, hf], Finset.prod_const, hc]

theorem exists_perm_of_heads {n : ℕ} {u v : Fin n → Bool} (h : heads u = heads v) :
    ∃ π : Equiv.Perm (Fin n), v = u ∘ π := by
  have e : ∀ c : Bool, Nonempty ({i // v i = c} ≃ {i // u i = c}) := by
    have ht : Fintype.card {i // v i = true} = Fintype.card {i // u i = true} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]; exact h.symm
    have hn : Fintype.card {i // ¬ v i = true} = Fintype.card {i // ¬ u i = true} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, ht]
    intro c
    cases c
    · simp only [Bool.not_eq_true] at hn
      exact ⟨Fintype.equivOfCardEq hn⟩
    · exact ⟨Fintype.equivOfCardEq ht⟩
  exact ⟨Equiv.ofFiberEquiv fun c => (e c).some, funext fun i =>
    (Equiv.ofFiberEquiv_map (fun c => (e c).some) i).symm⟩

theorem shift_first {n : ℕ} (u : Fin n → Bool) :
    cell u ∩ {x | (fun i => x (i + n)) ∈ {y : ℕ → Bool | y 0 = true}} =
      cell (Fin.append u fun _ : Fin 1 => true) := by
  rw [cell_append]
  congr 1
  ext x
  simp [cell, funext_iff]

/-- After more heads, the chance of another head is strictly larger. So the order of the
observations is the only thing two histories with the same future can differ in. -/
theorem heads_le_of_sameFuture (Q : Measure (stdSimplex ℝ Bool)) [IsProbabilityMeasure Q]
    (hin : ∀ᵐ p ∂Q, 0 < p.1 true ∧ p.1 true < 1)
    (hun : ¬ ∀ᵐ z ∂Q.prod Q, z.1.1 true = z.2.1 true) {n : ℕ} {u v : Fin n → Bool}
    (h : SameFuture (mix Q) u v) : heads u ≤ heads v := by
  by_contra hlt
  push Not at hlt
  let A : stdSimplex ℝ Bool → ℝ := fun p => ∏ i, p.1 (u i)
  let B : stdSimplex ℝ Bool → ℝ := fun p => ∏ i, p.1 (v i)
  let A' : stdSimplex ℝ Bool → ℝ := fun p => ∏ i, p.1 (Fin.append u (fun _ : Fin 1 => true) i)
  let B' : stdSimplex ℝ Bool → ℝ := fun p => ∏ i, p.1 (Fin.append v (fun _ : Fin 1 => true) i)
  have hA' : ∀ p, A' p = A p * p.1 true := fun p => by simp [A, A', Fin.prod_univ_add]
  have hB' : ∀ p, B' p = B p * p.1 true := fun p => by simp [B, B', Fin.prod_univ_add]
  have nn : ∀ {m : ℕ} (w : Fin m → Bool), 0 ≤ ∫ p, ∏ i, p.1 (w i) ∂Q := fun w =>
    integral_nonneg fun p => Finset.prod_nonneg fun i _ => p.2.1 _
  have iA := integrable_prod Q u
  have iB := integrable_prod Q v
  have iA' := integrable_prod Q (Fin.append u fun _ : Fin 1 => true)
  have iB' := integrable_prod Q (Fin.append v fun _ : Fin 1 => true)
  have hT := h {y : ℕ → Bool | y 0 = true} 
    (show MeasurableSet ((fun y : ℕ → Bool => y 0) ⁻¹' {true}) from
      measurable_pi_apply 0 (measurableSet_singleton true))
  rw [shift_first, shift_first, mix_cell, mix_cell, mix_cell, mix_cell,
    ← ENNReal.ofReal_mul (nn _), ← ENNReal.ofReal_mul (nn _),
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (nn _) (nn _)) (mul_nonneg (nn _) (nn _))] at hT
  let G : stdSimplex ℝ Bool × stdSimplex ℝ Bool → ℝ := fun z =>
    A' z.1 * B z.2 - B' z.1 * A z.2 - (A z.1 * B' z.2 - B z.1 * A' z.2)
  have i1 := iA'.mul_prod iB
  have i2 := iB'.mul_prod iA
  have i3 := iA.mul_prod iB'
  have i4 := iB.mul_prod iA'
  have hG : ∫ z, G z ∂Q.prod Q = 0 := by
    have : ∫ z, G z ∂Q.prod Q = (∫ p, A' p ∂Q) * (∫ p, B p ∂Q) - (∫ p, B' p ∂Q) * (∫ p, A p ∂Q) -
        ((∫ p, A p ∂Q) * (∫ p, B' p ∂Q) - (∫ p, B p ∂Q) * ∫ p, A' p ∂Q) := by
      rw [← integral_prod_mul, ← integral_prod_mul, ← integral_prod_mul, ← integral_prod_mul,
        ← integral_sub i1 i2, ← integral_sub i3 i4]
      exact integral_sub (i1.sub i2) (i3.sub i4)
    rw [this]
    have hT' : (∫ p, A' p ∂Q) * (∫ p, B p ∂Q) = (∫ p, B' p ∂Q) * ∫ p, A p ∂Q := hT
    linarith
  have hin' : ∀ᵐ z ∂Q.prod Q, (0 < z.1.1 true ∧ z.1.1 true < 1) ∧
      (0 < z.2.1 true ∧ z.2.1 true < 1) :=
    (Measure.quasiMeasurePreserving_fst.ae hin).and (Measure.quasiMeasurePreserving_snd.ae hin)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  have hun' : heads u ≤ n := (Finset.card_le_univ _).trans (by simp)
  have form : ∀ z, G z = (z.1.1 true * z.2.1 true) ^ heads v *
      ((1 - z.1.1 true) * (1 - z.2.1 true)) ^ (n - heads u) *
      ((z.1.1 true - z.2.1 true) * ((z.1.1 true * (1 - z.2.1 true)) ^ (d + 1) -
        (z.2.1 true * (1 - z.1.1 true)) ^ (d + 1))) := by
    intro z
    have e1 : heads u = heads v + (d + 1) := by omega
    have e2 : n - heads v = n - heads u + (d + 1) := by omega
    simp only [G, hA', hB']
    simp only [A, B, prod_heads, e2]
    simp only [e1, pow_add (z.1.1 true) (heads v), pow_add (z.2.1 true) (heads v),
      pow_add _ _ (d + 1), mul_pow]
    ring
  have sign : ∀ x y : ℝ, 0 < x ∧ x < 1 → 0 < y ∧ y < 1 →
      0 ≤ (x - y) * ((x * (1 - y)) ^ (d + 1) - (y * (1 - x)) ^ (d + 1)) ∧
      ((x - y) * ((x * (1 - y)) ^ (d + 1) - (y * (1 - x)) ^ (d + 1)) = 0 → x = y) := by
    intro x y hx hy
    have px : 0 ≤ x * (1 - y) := mul_nonneg hx.1.le (by linarith)
    have py : 0 ≤ y * (1 - x) := mul_nonneg hy.1.le (by linarith)
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have := pow_lt_pow_left₀ (by nlinarith : x * (1 - y) < y * (1 - x)) px (Nat.succ_ne_zero d)
      have := mul_pos_of_neg_of_neg (sub_neg.mpr hxy) (sub_neg.mpr this)
      exact ⟨this.le, fun h => absurd h this.ne'⟩
    · subst hxy; simp
    · have := pow_lt_pow_left₀ (by nlinarith : y * (1 - x) < x * (1 - y)) py (Nat.succ_ne_zero d)
      have := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr this)
      exact ⟨this.le, fun h => absurd h this.ne'⟩
  have pos : ∀ z : stdSimplex ℝ Bool × stdSimplex ℝ Bool,
      (0 < z.1.1 true ∧ z.1.1 true < 1) ∧ (0 < z.2.1 true ∧ z.2.1 true < 1) →
      0 < (z.1.1 true * z.2.1 true) ^ heads v *
        ((1 - z.1.1 true) * (1 - z.2.1 true)) ^ (n - heads u) := fun z hz =>
    mul_pos (pow_pos (mul_pos hz.1.1 hz.2.1) _)
      (pow_pos (mul_pos (sub_pos.mpr hz.1.2) (sub_pos.mpr hz.2.2)) _)
  have hG0 : 0 ≤ᵐ[Q.prod Q] G := by
    filter_upwards [hin'] with z hz
    rw [form]
    exact mul_nonneg (pos z hz).le (sign _ _ hz.1 hz.2).1
  have := (integral_eq_zero_iff_of_nonneg_ae hG0 ((i1.sub i2).sub (i3.sub i4))).mp hG
  refine hun ?_
  filter_upwards [this, hin'] with z hz hz'
  have hz : G z = 0 := hz
  rw [form] at hz
  exact (sign _ _ hz'.1 hz'.2).2 ((mul_eq_zero.mp hz).resolve_left (pos z hz').ne')

/-- **A mixture of coins learns**, unless two draws from the prior always give the same bias. -/
theorem learns_mix (Q : Measure (stdSimplex ℝ Bool)) [IsProbabilityMeasure Q]
    (hin : ∀ᵐ p ∂Q, 0 < p.1 true ∧ p.1 true < 1)
    (hun : ¬ ∀ᵐ z ∂Q.prod Q, z.1.1 true = z.2.1 true) : Learns (mix Q) := fun _ _ h =>
  exists_perm_of_heads <| (heads_le_of_sameFuture Q hin hun h).antisymm
    (heads_le_of_sameFuture Q hin hun fun T hT => (h T hT).symm)

theorem mix_cell_ne_zero (Q : Measure (stdSimplex ℝ Bool)) [IsProbabilityMeasure Q]
    (hin : ∀ᵐ p ∂Q, 0 < p.1 true ∧ p.1 true < 1) {n : ℕ} (u : Fin n → Bool) :
    mix Q (cell u) ≠ 0 := by
  rw [mix_apply _ (measurableSet_cell u), Ne, lintegral_eq_zero_iff (f := fun p => coin p (cell u))
    ((Measure.measurable_coe (measurableSet_cell u)).comp measurable_coin)]
  intro h
  obtain ⟨p, hp, hp'⟩ := (h.and hin).exists
  have hp : coin p (cell u) = 0 := hp
  rw [coin_cell, ENNReal.ofReal_eq_zero, prod_heads] at hp
  exact absurd hp (not_le.mpr (mul_pos (pow_pos hp'.1 _) (pow_pos (sub_pos.mpr hp'.2) _)))

/-- **Claim C, for coins.** The prior draws a bias strictly between zero and one, and is not sure
of it. For every measurable region untouched by finite changes, the beliefs that meet both demands
are exactly the mixtures of coins that give the region probability one. -/
theorem coin_learner_beliefs (Q : Measure (stdSimplex ℝ Bool)) [IsProbabilityMeasure Q]
    (hin : ∀ᵐ p ∂Q, 0 < p.1 true ∧ p.1 true < 1)
    (hun : ¬ ∀ᵐ z ∂Q.prod Q, z.1.1 true = z.2.1 true) {ν : Measure (ℕ → Bool)}
    [IsProbabilityMeasure ν] {Z : Set (ℕ → Bool)} (hZ : MeasurableSet Z)
    (htail : ∀ {n : ℕ} (u : Fin n → Bool), tails Z u = Z) :
    (KeepsOdds (mix Q) Z ν ∧ ∀ᵐ x ∂ν, x ∈ Z) ↔
      ∃ R : Measure (stdSimplex ℝ Bool), IsProbabilityMeasure R ∧ ν = mix R ∧
        ∀ᵐ p ∂R, ∀ᵐ x ∂coin p, x ∈ Z :=
  learner_beliefs (exchangeable_mix Q) (mix_cell_ne_zero Q hin) (learns_mix Q hin hun) hZ htail

end Rati.Math.NullBelief
