/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.NullBelief
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# A learner who is told a long-run frequency

* `independent_infinitePi`: product laws have independent observations.
* `eq_coin_of_exchangeable`: if the order of observations does not matter, and the long-run
  frequencies are certain, the law is the product law with those frequencies.
* `learner_forced`: keep the odds and give the learned region probability one. For a learner this
  has exactly one solution, although the region may have had probability zero.

See `docs/threads/PROBABILITY_ZERO.md`.
-/

namespace Rati.Math.NullBelief

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal BigOperators

variable {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]

/-! ### The same future can be checked on cells -/

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] in
theorem cell_append {n m : ℕ} (u : Fin n → α) (t : Fin m → α) :
    cell (Fin.append u t) = cell u ∩ {x | (fun i => x (i + n)) ∈ cell t} := by
  ext x
  simp only [cell, mem_ofPred_eq, mem_inter_iff, funext_iff]
  rw [Fin.forall_fin_add]
  simp [add_comm]

omit [Fintype α] [MeasurableSingletonClass α] in
theorem measurable_shift (n : ℕ) : Measurable fun (x : ℕ → α) i => x (i + n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i + n)

theorem sameFuture_of_cells {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] {n : ℕ} {u v : Fin n → α}
    (h : ∀ {m : ℕ} (t : Fin m → α), μ (cell (Fin.append u t)) * μ (cell v) =
      μ (cell (Fin.append v t)) * μ (cell u)) : SameFuture μ u v := by
  have key : ∀ (a b : Fin n → α) (T : Set (ℕ → α)), MeasurableSet T →
      (μ (cell b) • (μ.restrict (cell a)).map fun x i => x (i + n)) T =
        μ (cell a ∩ {x | (fun i => x (i + n)) ∈ T}) * μ (cell b) := by
    intro a b T hT
    rw [Measure.smul_apply, Measure.map_apply (measurable_shift n) hT,
      Measure.restrict_apply (measurable_shift n hT), smul_eq_mul, mul_comm, inter_comm]
    rfl
  have : IsFiniteMeasure (μ (cell v) • (μ.restrict (cell u)).map fun x i => x (i + n)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  have e : (μ (cell v) • (μ.restrict (cell u)).map fun x i => x (i + n)) =
      μ (cell u) • (μ.restrict (cell v)).map fun x i => x (i + n) := by
    refine ext_cell fun m t => ?_
    rw [key u v _ (measurableSet_cell t), key v u _ (measurableSet_cell t), ← cell_append,
      ← cell_append]
    exact h t
  intro T hT
  rw [← key u v T hT, ← key v u T hT, e]

theorem infinitePi_cell (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (u : Fin n → α) :
    Measure.infinitePi (fun _ : ℕ => P) (cell u) = ∏ i, P {u i} := by
  classical
  have : cell u = Set.pi (Finset.range n) fun i => if h : i < n then {u ⟨i, h⟩} else univ := by
    ext x
    simp only [cell, mem_ofPred_eq, funext_iff, Set.mem_pi, Finset.coe_range, mem_Iio]
    constructor
    · intro h i hi; simpa [hi] using h ⟨i, hi⟩
    · intro h i; simpa using h i i.2
  rw [this, Measure.infinitePi_pi _ fun i _ => by split_ifs <;> measurability,
    Finset.prod_range]
  simp

/-- Product laws have independent observations, so the theorems about them are not vacuous. -/
theorem independent_infinitePi (P : Measure α) [IsProbabilityMeasure P] :
    Independent (Measure.infinitePi fun _ : ℕ => P) := by
  intro n u v
  refine sameFuture_of_cells fun {m} t => ?_
  simp only [infinitePi_cell, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

/-! ### When the order does not matter -/

/-- Reordering the first observations does not change their probability. -/
def Exchangeable (ν : Measure (ℕ → α)) : Prop :=
  ∀ {n : ℕ} (u : Fin n → α) (π : Equiv.Perm (Fin n)), ν (cell (u ∘ π)) = ν (cell u)

open Classical in
theorem measure_read (ν : Measure (ℕ → α)) {M : ℕ} (A : (Fin M → α) → Prop) :
    ν {x | A fun i => x i} = ∑ w with A w, ν (cell w) := by
  have : {x : ℕ → α | A fun i => x i} = ⋃ w ∈ Finset.univ.filter A, cell w := by
    ext x; simp [cell]
  rw [this, measure_biUnion_finset _ fun w _ => measurableSet_cell w]
  intro u _ v _ huv
  exact Set.disjoint_left.mpr fun x hx hy => huv ((show _ = u from hx).symm.trans hy)

/-- An exchangeable law gives the same answer wherever we look. -/
theorem Exchangeable.read {ν : Measure (ℕ → α)} (h : Exchangeable ν) {n : ℕ} (u : Fin n → α)
    {σ : Fin n → ℕ} (hσ : Function.Injective σ) : ν {x | ∀ j, x (σ j) = u j} = ν (cell u) := by
  classical
  obtain ⟨M, hnM, hM⟩ : ∃ M, n ≤ M ∧ ∀ j, σ j < M :=
    ⟨n + (Finset.univ.sup σ + 1), by omega, fun j => by
      have := Finset.le_sup (f := σ) (Finset.mem_univ j); omega⟩
  let f : Fin M → Fin M := fun i => if h : (i : ℕ) < n then ⟨σ ⟨i, h⟩, hM _⟩ else i
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (α := Fin M) (t := Finset.univ)
    (by simp) (s := {i : Fin M | (i : ℕ) < n}) (f := f) (fun _ _ => by simp) (by
      intro a ha b hb hab
      simp only [mem_ofPred_eq] at ha hb
      simp only [f, ha, hb, dif_pos, Fin.mk.injEq] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hσ hab)))
  let π : Equiv.Perm (Fin M) := g.trans (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _)
  have hπ : ∀ j : Fin n, π (Fin.castLE hnM j) = ⟨σ j, hM j⟩ := by
    intro j
    have := hg (Fin.castLE hnM j) (by simp)
    simpa [π, f] using this
  have e₁ := measure_read ν fun w : Fin M → α => ∀ j, w ⟨σ j, hM j⟩ = u j
  have e₂ := measure_read ν fun w : Fin M → α => ∀ j, w (Fin.castLE hnM j) = u j
  have e₃ : cell u = {x : ℕ → α | ∀ j : Fin n, x (Fin.castLE hnM j : Fin M) = u j} := by
    ext x; simp [cell, funext_iff]
  rw [e₃]
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  refine Finset.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl α)) ?_ ?_
  · intro w; simp [← hπ]
  · intro w _
    exact (h w π).symm

/-- One if observation `i` is `a`, and zero otherwise. -/
noncomputable def hit (a : α) (i : ℕ) : (ℕ → α) → ℝ := indicator {x | x i = a} 1

/-- The share of `a` among the first `N` observations. -/
noncomputable def freq (a : α) (N : ℕ) (x : ℕ → α) : ℝ := (∑ i ∈ Finset.range N, hit a i x) / N

/-- The share of `a` in block `j` when the stream is cut into blocks of length `N`. -/
noncomputable def block (a : α) (N j : ℕ) (x : ℕ → α) : ℝ :=
  (∑ i : Fin N, hit a (j * N + i) x) / N

omit [Fintype α] in
theorem measurable_hit (a : α) (i : ℕ) : Measurable (hit a i) :=
  measurable_one.indicator
    (show MeasurableSet ((fun x : ℕ → α => x i) ⁻¹' {a}) from
      measurable_pi_apply i (measurableSet_singleton a))

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] in
theorem hit_mem (a : α) (i : ℕ) (x : ℕ → α) : 0 ≤ hit a i x ∧ hit a i x ≤ 1 := by
  by_cases h : x i = a <;> simp [hit, h]

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] in
theorem block_mem (a : α) (N j : ℕ) (x : ℕ → α) : 0 ≤ block a N j x ∧ block a N j x ≤ 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hit_mem a _ x).1) N.cast_nonneg, ?_⟩
  refine div_le_one_of_le₀ ?_ N.cast_nonneg
  calc _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hit_mem a _ x).2
    _ = N := by simp

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] in
theorem tendsto_block {a : α} {x : ℕ → α} {p : ℝ}
    (h : Tendsto (fun N => freq a N x) atTop (𝓝 p)) (j : ℕ) :
    Tendsto (fun N => block a N j x) atTop (𝓝 p) := by
  have h₁ : Tendsto (fun N => ((j + 1 : ℕ) : ℝ) * freq a ((j + 1) * N) x) atTop
      (𝓝 (((j + 1 : ℕ) : ℝ) * p)) :=
    (h.comp (tendsto_id.const_mul_atTop' (Nat.succ_pos j))).const_mul _
  have h₂ : Tendsto (fun N => (j : ℝ) * freq a (j * N) x) atTop (𝓝 ((j : ℝ) * p)) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact (h.comp (tendsto_id.const_mul_atTop' hj)).const_mul _
  have h₃ := h₁.sub h₂
  rw [show ((j + 1 : ℕ) : ℝ) * p - j * p = p by push_cast; ring] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hs : ∑ i ∈ Finset.range ((j + 1) * N), hit a i x =
      ∑ i ∈ Finset.range (j * N), hit a i x + ∑ i : Fin N, hit a (j * N + i) x := by
    rw [add_mul, one_mul, Finset.sum_range_add, Finset.sum_range]
    simp [Finset.sum_range]
  unfold freq block
  rw [hs]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have : (j : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Averages over disjoint blocks have exactly the probability of the cell as their mean. -/
theorem integral_prod_block {ν : Measure (ℕ → α)} [IsProbabilityMeasure ν] (h : Exchangeable ν)
    {n : ℕ} (u : Fin n → α) {N : ℕ} (hN : 0 < N) :
    ∫ x, ∏ j : Fin n, block (u j) N j x ∂ν = ν.real (cell u) := by
  classical
  have hprod : ∀ x, ∏ j : Fin n, block (u j) N j x =
      (∑ s : Fin n → Fin N, indicator {x | ∀ j : Fin n, x (j * N + s j) = u j} (1 : (ℕ → α) → ℝ) x) /
        (N : ℝ) ^ n := by
    intro x
    unfold block
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_univ_sum, Fintype.piFinset_univ]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hx : ∀ j : Fin n, x (j * N + s j) = u j
    · simp [hit, hx]
    · obtain ⟨j, hj⟩ := not_forall.mp hx
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hit, hj])]
      simp [hx]
  have hm : ∀ s : Fin n → Fin N, MeasurableSet {x : ℕ → α | ∀ j : Fin n, x (j * N + s j) = u j} := by
    intro s
    rw [show {x : ℕ → α | ∀ j : Fin n, x (j * N + s j) = u j} =
      ⋂ j : Fin n, (fun x : ℕ → α => x (j * N + s j)) ⁻¹' {u j} by ext; simp]
    exact MeasurableSet.iInter fun j => measurable_pi_apply _ (measurableSet_singleton _)
  simp only [hprod]
  have hi : ∀ s : Fin n → Fin N, Integrable
      (indicator {x | ∀ j : Fin n, x (j * N + s j) = u j} (1 : (ℕ → α) → ℝ)) ν :=
    fun s => (integrable_const (1 : ℝ)).indicator (hm s)
  rw [integral_div, integral_finsetSum _ fun s _ => hi s]
  have hr : ∀ s : Fin n → Fin N,
      ∫ x, indicator {x | ∀ j : Fin n, x (j * N + s j) = u j} (1 : (ℕ → α) → ℝ) x ∂ν =
        ν.real (cell u) := by
    intro s
    rw [integral_indicator_one (hm s), measureReal_def, measureReal_def,
      h.read u (σ := fun j => j * N + s j)]
    intro i j hij
    have hi := congrArg (· / N) hij
    simp only [mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt (s _).2, add_zero] at hi
    exact Fin.ext hi
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  have : (N : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Certain frequencies leave one law.** If the order of observations does not matter and each
letter `a` has long-run frequency `p a` with probability one, then every cell has its product
probability. The proof does not use de Finetti's theorem. -/
theorem cell_of_exchangeable {ν : Measure (ℕ → α)} [IsProbabilityMeasure ν] (h : Exchangeable ν)
    {p : α → ℝ} (hp : ∀ᵐ x ∂ν, ∀ a, Tendsto (fun N => freq a N x) atTop (𝓝 (p a)))
    {n : ℕ} (u : Fin n → α) : ν.real (cell u) = ∏ i, p (u i) := by
  have hlim : Tendsto (fun N => ∫ x, ∏ j : Fin n, block (u j) N j x ∂ν) atTop
      (𝓝 (∫ _x, ∏ i, p (u i) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const 1) ?_ ?_
    · intro N
      refine (Finset.measurable_fun_prod _ fun j _ => ?_).aestronglyMeasurable
      exact (Finset.measurable_fun_sum _ fun i _ => measurable_hit _ _).div_const _
    · refine fun N => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => (block_mem _ _ _ x).1)]
      exact Finset.prod_le_one₀ (fun j _ => (block_mem _ _ _ x).1) fun j _ => (block_mem _ _ _ x).2
    · filter_upwards [hp] with x hx
      exact tendsto_finsetProd _ fun j _ => tendsto_block (hx (u j)) j
  rw [integral_const, probReal_univ, one_smul] at hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (integral_prod_block h u hN).symm

theorem eq_coin_of_exchangeable {ν : Measure (ℕ → α)} [IsProbabilityMeasure ν]
    (h : Exchangeable ν) (P : Measure α) [IsProbabilityMeasure P]
    (hp : ∀ᵐ x ∂ν, ∀ a, Tendsto (fun N => freq a N x) atTop (𝓝 (P.real {a}))) :
    ν = Measure.infinitePi fun _ => P := by
  refine ext_cell fun n u => ?_
  have := cell_of_exchangeable h hp u
  rw [infinitePi_cell, ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def, this,
    ENNReal.ofReal_prod_of_nonneg fun i _ => measureReal_nonneg]
  simp [measureReal_def]

/-! ### The learner -/

theorem Exchangeable.sameFuture {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] (h : Exchangeable μ)
    {n : ℕ} (u : Fin n → α) (π : Equiv.Perm (Fin n)) : SameFuture μ (u ∘ π) u := by
  refine sameFuture_of_cells fun {m} t => ?_
  have : Fin.append (u ∘ π) t =
      Fin.append u t ∘ finSumFinEquiv.permCongr (Equiv.sumCongr π (Equiv.refl (Fin m))) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Equiv.permCongr_apply]
  rw [this, h, h]

/-- Inside a region untouched by finite changes, keeping the odds of a learner means that the order
of observations still does not matter. -/
theorem KeepsOdds.exchangeable {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ] {Z : Set (ℕ → α)}
    (hμ : Exchangeable μ) (hpos : ∀ {n : ℕ} (u : Fin n → α), μ (cell u) ≠ 0)
    (htail : ∀ {n : ℕ} (u v : Fin n → α), tails Z u = tails Z v) (h : KeepsOdds μ Z ν) :
    Exchangeable ν := by
  intro n u π
  have := h.odds _ _ (hμ.sameFuture u π) (htail _ _)
  rw [hμ u π] at this
  exact (ENNReal.mul_left_inj (hpos u) (measure_ne_top _ _)).mp this

/-- The streams in which every letter has the long-run frequency given by `P`. -/
def freqRegion (P : Measure α) : Set (ℕ → α) :=
  {x | ∀ a, Tendsto (fun N => freq a N x) atTop (𝓝 (P.real {a}))}

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] in
theorem tendsto_freq_glue {n : ℕ} (u : Fin n → α) (t : ℕ → α) (a : α) (p : ℝ) :
    Tendsto (fun N => freq a N (glue u t)) atTop (𝓝 p) ↔
      Tendsto (fun N => freq a N t) atTop (𝓝 p) := by
  have hd : Tendsto (fun N => freq a (N + n) (glue u t) - freq a N t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ))
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : ∑ i ∈ Finset.range (N + n), hit a i (glue u t) =
        ∑ i ∈ Finset.range n, hit a i (glue u t) + ∑ i ∈ Finset.range N, hit a i t := by
      rw [add_comm N n, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hg : glue u t (n + i) = t i := by simp [glue]
      have hm : glue u t ∈ {x : ℕ → α | x (n + i) = a} ↔ t ∈ {x : ℕ → α | x i = a} := by
        change glue u t (n + i) = a ↔ t i = a
        rw [hg]
      unfold hit
      by_cases ht : t ∈ {x : ℕ → α | x i = a}
      · rw [indicator_of_mem ht, indicator_of_mem (hm.mpr ht)]; rfl
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt hm.mp ht)]
    have bound : ∀ (M : ℕ) (y : ℕ → α), 0 ≤ ∑ i ∈ Finset.range M, hit a i y ∧
        ∑ i ∈ Finset.range M, hit a i y ≤ M := fun M y =>
      ⟨Finset.sum_nonneg fun i _ => (hit_mem a i y).1, by
        calc _ ≤ ∑ _i ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hit_mem a i y).2
          _ = M := by simp⟩
    obtain ⟨c0, c1⟩ := bound n (glue u t)
    obtain ⟨s0, s1⟩ := bound N t
    unfold freq
    rw [hs]
    set c := ∑ i ∈ Finset.range n, hit a i (glue u t)
    set S := ∑ i ∈ Finset.range N, hit a i t
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have e : (c + S) / ((N + n : ℕ) : ℝ) - S / N = (c * N - n * S) / (N * (N + n)) := by
      push_cast; field_simp; ring
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N * (N + n)),
      div_le_div_iff₀ (by positivity) hN']
    have : |c * N - n * S| ≤ n * N := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith [mul_nonneg (mul_nonneg hn hN'.le) hn]
  rw [← tendsto_add_atTop_iff_nat (f := fun N => freq a N (glue u t)) n]
  constructor
  · intro h; simpa using h.sub hd
  · intro h; simpa using h.add hd

omit [Fintype α] [MeasurableSingletonClass α] in
theorem tails_freqRegion (P : Measure α) {n : ℕ} (u : Fin n → α) :
    tails (freqRegion P) u = freqRegion P := by
  ext t
  exact forall_congr' fun a => tendsto_freq_glue u t a _

/-- The strong law: a coin has its own frequencies. -/
theorem ae_freqRegion (P : Measure α) [IsProbabilityMeasure P] :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), x ∈ freqRegion P := by
  refine ae_all_iff.mpr fun a => ?_
  let f : α → ℝ := indicator {a} 1
  have hf : Measurable f := measurable_one.indicator (measurableSet_singleton a)
  have hfi : ∀ i, Measurable fun x : ℕ → α => f (x i) := fun i =>
    hf.comp (measurable_pi_apply i)
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => f) fun _ => hf
  have hid : ∀ i, IdentDistrib (fun x : ℕ → α => f (x i)) (fun x : ℕ → α => f (x 0))
      (Measure.infinitePi fun _ => P) (Measure.infinitePi fun _ => P) := fun i =>
    ⟨(hfi i).aemeasurable, (hfi 0).aemeasurable, by
      rw [← Function.comp_def f (fun x : ℕ → α => x i), ← Function.comp_def f (fun x : ℕ → α => x 0),
        ← Measure.map_map hf (measurable_pi_apply i), ← Measure.map_map hf (measurable_pi_apply 0),
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hb : ∀ y, ‖f y‖ ≤ 1 := fun y => by by_cases h : y = a <;> simp [f, h]
  have hint : Integrable (fun x : ℕ → α => f (x 0)) (Measure.infinitePi fun _ => P) :=
    Integrable.of_bound (hfi 0).aestronglyMeasurable 1 (Eventually.of_forall fun x => hb _)
  have := strong_law_ae_real (fun i (x : ℕ → α) => f (x i)) hint
    (fun i j hij => hind.indepFun hij) hid
  have hmean : ∫ x : ℕ → α, f (x 0) ∂(Measure.infinitePi fun _ => P) = P.real {a} := by
    rw [← integral_map (φ := fun x : ℕ → α => x 0) (measurable_pi_apply 0).aemeasurable
      hf.aestronglyMeasurable, Measure.infinitePi_map_eval, integral_indicator_one
      (measurableSet_singleton a)]
  rw [hmean] at this
  filter_upwards [this] with x hx
  refine hx.congr fun N => ?_
  unfold freq
  congr 1

/-- The agent still learns from what it sees: two histories predict the same future only if one is
a reordering of the other. -/
def Learns (μ : Measure (ℕ → α)) : Prop :=
  ∀ {n : ℕ} (u v : Fin n → α), SameFuture μ u v → ∃ π : Equiv.Perm (Fin n), v = u ∘ π

/-- **A learner told the long-run frequencies has exactly one belief.** It keeps the odds, and it
gives what was learned probability one, exactly when it is the coin (or die) with those
frequencies. The region may have probability zero under `μ`. -/
theorem learner_forced {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Exchangeable μ) (hpos : ∀ {n : ℕ} (u : Fin n → α), μ (cell u) ≠ 0) (hl : Learns μ)
    (P : Measure α) [IsProbabilityMeasure P] :
    (KeepsOdds μ (freqRegion P) ν ∧ ∀ᵐ x ∂ν, x ∈ freqRegion P) ↔
      ν = Measure.infinitePi fun _ => P := by
  have htail : ∀ {n : ℕ} (u v : Fin n → α), tails (freqRegion P) u = tails (freqRegion P) v :=
    fun u v => by rw [tails_freqRegion, tails_freqRegion]
  constructor
  · rintro ⟨h, hZ⟩
    exact eq_coin_of_exchangeable (h.exchangeable hμ hpos htail) P hZ
  · rintro rfl
    refine ⟨⟨fun u hu => ?_, fun u v hf _ => ?_⟩, ae_freqRegion P⟩
    · obtain ⟨x, hx⟩ := (ae_freqRegion P).exists
      rw [tails_freqRegion] at hu
      exact absurd hx (by simp [hu])
    · obtain ⟨π, rfl⟩ := hl u v hf
      rw [hμ u π, infinitePi_cell, infinitePi_cell]
      congr 1
      exact (Equiv.prod_comp π fun i => P {u i}).symm

end Rati.Math.NullBelief
