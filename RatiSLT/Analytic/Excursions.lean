/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.StreamControl

/-!
# Repeated exits and the cost of overshoots

For independent observations, cut the path at the first exit from a
radius and start afresh. If an exit within T steps has probability at
most 1/4, the chance of k successive exits within s T steps is at most
4^s / 2^k. The proof conditions only on deterministic prefix and suffix
events. No strong Markov theorem for a function-valued process is needed.

For subadditive bounds each excursion costs its radius and a final
jump. Paying for those jumps with the sum of their squares lets us
work at the second moment endpoint. We do not truncate large data or
assume sub-Gaussian likelihood ratios.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.Gauge

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (G : Gauge X) {r : ℝ} {k T N : ℕ}

/-- There are at least k successive exits beyond twice r by date N.
An exit restarts the process with fresh observations. -/
def exits (r : ℝ) : ℕ → ℕ → Set (ℕ → X)
  | 0, _ => univ
  | k+1, N => ⋃ j ∈ Finset.range (N+1),
      G.first r j ∩ Blocks.data obs j ⁻¹' exits r k (N-j)

theorem measurable_exits (r : ℝ) (k N : ℕ) : MeasurableSet (G.exits r k N) := by
  induction k generalizing N with
  | zero => simp [exits]
  | succ k ih =>
    rw [exits]
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
    have hm : Measurable (Blocks.data (obs (X := X)) j) :=
      Measurable.of_eval fun i => measurable_pi_apply (j+i)
    exact (G.measurable_first r j).inter (hm (ih _))

theorem past_exits (r : ℝ) (k N : ℕ) (x y : ℕ → X) (he : ∀ j < N, x j = y j) :
    x ∈ G.exits r k N ↔ y ∈ G.exits r k N := by
  induction k generalizing N x y with
  | zero => simp [exits]
  | succ k ih =>
    simp only [exits, mem_iUnion, Finset.mem_range, mem_inter_iff, mem_preimage]
    refine exists_congr fun j => exists_congr fun hj =>
      and_congr (G.past_first _ _ (fun i hi => he i (by omega))) (ih _ _ _ ?_)
    exact fun i hi => he (j+i) (by omega)

theorem exit_sum (q : Measure X) [IsProbabilityMeasure q] (r : ℝ) (k N : ℕ) :
    (law q).real (G.exits r (k+1) N) =
      ∑ i ∈ Finset.range (N+1), (law q).real (G.first r i) *
        (law q).real (G.exits r k (N-i)) := by
  let A i := G.first r i ∩ Blocks.data obs i ⁻¹' G.exits r k (N-i)
  have hd : Set.PairwiseDisjoint (↑(Finset.range (N+1))) A :=
    fun _ hi _ hj hij => (G.first_disjoint r (Finset.range (N+1)) hi hj hij).mono
      inter_subset_left inter_subset_left
  have hm (i : ℕ) : MeasurableSet (A i) :=
    (G.measurable_first r i).inter
      ((Blocks.preserves (iid q) i).measurable (G.measurable_exits _ _ _))
  rw [exits, measureReal_biUnion_finset hd (fun i _ => hm i) (fun _ _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun i _ => past_future (n := i) (k := N-i)
    (G.measurable_first r i) (G.measurable_exits _ _ _) (fun _ _ => G.past_first r i)
      (G.past_exits r k (N-i))

theorem first_sum (q : Measure X) [IsProbabilityMeasure q] (r : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), (law q).real (G.first r i) =
      (law q).real {x | ¬ ∀ j ≤ N, x ∈ G.good j (2*r)} := by
  rw [← measureReal_biUnion_finset (G.first_disjoint _ _)
    (fun i _ => G.measurable_first r i) (fun _ _ => measure_ne_top _ _)]
  congr 1
  ext x
  simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_forall]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, by omega, hx.1⟩
  rintro ⟨j, hj, hx⟩
  obtain ⟨i, hi, hh⟩ := G.first_exists hx
  exact ⟨i, by omega, hh⟩


private theorem short_sum
    (h : (law q).real {x | ¬ ∀ j ≤ T, x ∈ G.good j (2 * r)} ≤ 1 / 4) (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), if i ≤ T then (law q).real (G.first r i) else 0) ≤ 1/4 := by
  rw [← Finset.sum_filter]
  refine le_trans ?_ ((G.first_sum q r T).trans_le h)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => measureReal_nonneg)
  intro i hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)

/-- A geometric exit-count estimate. Short excursions cost a
probability factor and long excursions spend a full time block. -/
theorem exit_bound
    (h : (law q).real {x | ¬ ∀ j ≤ T, x ∈ G.good j (2 * r)} ≤ 1 / 4)
    (k s N : ℕ) (hn : N ≤ s * T) :
    (law q).real (G.exits r k N) ≤ (1/2)^k * 4^s := by
  induction k generalizing s N with
  | zero =>
    rw [pow_zero, one_mul]
    exact measureReal_le_one.trans (one_le_pow₀ (by norm_num))
  | succ k ih =>
    let A := (1/2:ℝ)^k * 4^s
    have hp : 0 ≤ A := by unfold A; positivity
    let p (i : ℕ) := (law q).real (G.first r i)
    have hh (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
        p i * (law q).real (G.exits r k (N-i)) ≤
          p i * (A/4) + (if i ≤ T then p i else 0) * A := by
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hpi : 0 ≤ p i := measureReal_nonneg
      split
      · exact (mul_le_mul_of_nonneg_left (ih s _ ((Nat.sub_le _ i).trans hn)) hpi).trans
          (le_add_of_nonneg_left (by positivity))
      next hl =>
        rw [zero_mul, add_zero]
        apply mul_le_mul_of_nonneg_left _ hpi
        cases s with
        | zero => simp at hn; omega
        | succ s =>
          rw [Nat.succ_mul] at hn
          refine (ih s (N-i) (by omega)).trans_eq ?_
          unfold A
          rw [pow_succ]
          ring
    have he : (∑ i ∈ Finset.range (N+1), p i) ≤ 1 :=
      (G.first_sum q r N).trans_le measureReal_le_one
    rw [G.exit_sum]
    refine (Finset.sum_le_sum hh).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ A/4))
      (mul_le_mul_of_nonneg_right (G.short_sum h N) hp)).trans_eq ?_
    unfold A
    rw [pow_succ]
    ring


/-- The additional deterministic properties needed to turn the exit
count into a maximal bound. -/
structure Subadditive (G : Gauge X) : Prop where
  zero : ∀ r ≥ 0, ∀ x, x ∈ G.good 0 r
  append : ∀ {i n : ℕ} {a b : ℝ} {x}, i ≤ n →
    x ∈ G.good i a → Blocks.data obs i x ∈ G.good (n-i) b → x ∈ G.good n (a+b)

/-- Pay for an increment of size at most √L by r + L/r.
Only a first moment of the squared bound L will be used. -/
private theorem step_cost {L : ℝ} (hL : 0 ≤ L) (hr : 0 < r) : √L ≤ r + L/r := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hr]
  nlinarith [sq_nonneg (√L - r), sq_sqrt hL, mul_nonneg hr.le (sqrt_nonneg L)]

variable {G}
private theorem overshoot (hs : G.Subadditive) (hr : 0 < r)
    {x : ℕ → X} {U : ℕ → ℝ} (hu : ∀ i, 0 ≤ U i)
    (hb : ∀ i, Blocks.data obs i x ∈ G.good 1 (√(U i)))
    {j : ℕ} (hx : x ∈ G.first r j) :
    x ∈ G.good j (3*r + (∑ i ∈ Finset.range j, U i)/r) := by
  cases j with
  | zero => exact (hx.1 (hs.zero _ (by positivity) x)).elim
  | succ j =>
    have h₀ : x ∈ G.good j (2*r) := Set.mem_iInter₂.mp hx.2 j (Nat.lt_succ_self _)
    have h₁ := hs.append (Nat.le_succ j) h₀ (b := √(U j)) (by simpa using hb j)
    refine G.mono _ _ _ ?_ h₁
    have hh := Finset.single_le_sum (f := U) (fun i _ => hu i) (Finset.self_mem_range_succ j)
    linarith only [step_cost (hu j) hr, div_le_div_of_nonneg_right hh hr.le]

/-- On the complement of k successive exits, all prefix sums have a
single bound, depending on the data through the sum of squared step
bounds. No subtraction of a large-jump event is necessary. -/
theorem accumulated (hs : G.Subadditive) (hr : 0 < r)
    {x : ℕ → X} {U : ℕ → ℝ} (hu : ∀ i, 0 ≤ U i)
    (hb : ∀ i, Blocks.data obs i x ∈ G.good 1 (√(U i)))
    (hx : x ∉ G.exits r k N) :
    ∀ n ≤ N, x ∈ G.good n (3 * k * r + (∑ i ∈ Finset.range n, U i)/r) := by
  induction k generalizing N x U with
  | zero => exact (hx (by simp [exits])).elim
  | succ k ih =>
    intro n hn
    by_cases hh : x ∈ G.good n (2*r)
    · refine G.mono _ _ _ ?_ hh
      have h₀ := Finset.sum_nonneg (s := Finset.range n) fun i _ => hu i
      push_cast
      nlinarith [div_nonneg h₀ hr.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hr.le]
    obtain ⟨j, hj, h⟩ := G.first_exists hh
    have he : Blocks.data obs j x ∉ G.exits r k (N-j) := by
      intro h'
      apply hx
      rw [exits]
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (hj.trans hn)), h, h'⟩
    have h₁ := ih (U := fun i => U (j+i)) (fun i => hu _) (fun i => by
      rw [show Blocks.data obs i (Blocks.data obs j x) = Blocks.data obs (j+i) x by
        ext; simp [Blocks.data, obs, Nat.add_assoc]]
      exact hb (j+i)) he (n-j) (by omega)
    have h₂ := hs.append hj (overshoot hs hr hu hb h) h₁
    refine G.mono _ _ _ ?_ h₂
    have eq := Finset.sum_range_add U j (n-j)
    rw [Nat.add_sub_of_le hj] at eq
    rw [eq]
    push_cast
    exact le_of_eq (by ring)

end Rati.SLT.Phase.Stream.Gauge

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Rati.SLT.Phase.Stream

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (B : Basin q)

theorem subadditive : B.gauge.Subadditive where
  zero r hr x := by
    change B.Controlled 0 r x
    exact .of_forall fun w => by
      simp only [fluctuation, Finset.range_zero, Finset.sum_empty, abs_zero]
      exact mul_nonneg hr (sqrt_nonneg _)
  append {i n a b x} hi ha hb := by
    change B.Controlled i a x at ha
    change B.Controlled (n-i) b (Blocks.data obs i x) at hb
    change B.Controlled n (a+b) x
    filter_upwards [ha, hb] with w h₁ h₂
    rw [B.fluctuation_add hi, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)


/-- A single measurable function of an observation pays for its
squared jump. The process bound originally lives on the whole iid
stream. Taking the least sufficient integer removes any dependence
on unused observations. -/
theorem step_budget :
    ∃ u : X → ℝ, Measurable u ∧ (∀ x, 0 ≤ u x) ∧ Integrable u q ∧
      ∀ᵐ z ∂Stream.law q, z ∈ B.gauge.good 1 (√(u (z 0))) := by
  let p (x : X) (k : ℕ) := (fun _ : ℕ => x) ∈ B.gauge.good 1 (√k)
  have hp (k : ℕ) : MeasurableSet {x | p x k} :=
    (show Measurable (fun x : X => fun _ : ℕ => x) from
      Measurable.of_eval fun _ => measurable_id) (B.gauge.measurable _ _)
  let u (x : X) := (Stream.hit (p x) : ℝ)
  have hm : Measurable u := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
    (Stream.measurable_hit hp)
  have hu (x : X) : 0 ≤ u x := Nat.cast_nonneg _
  obtain ⟨D, _, hd, hD, he⟩ := B.deviation_uniform (Stream.iid q)
  have hc : ∀ᵐ z ∂Stream.law q, u (z 0) ≤ D (1, z) + 1 ∧
      z ∈ B.gauge.good 1 (√(u (z 0))) := by
    filter_upwards [he] with z hz
    have eq (s : ℝ) : z ∈ B.gauge.good 1 s ↔ (fun _ : ℕ => z 0) ∈ B.gauge.good 1 s :=
      B.gauge.past _ _ _ _ fun j hj => by rw [Nat.eq_zero_of_le_zero (by omega : j ≤ 0)]
    have hv : p (z 0) ⌈D (1,z)⌉₊ := by
      apply (eq _).mp
      have h := B.controlled_of_deviation (Xs := obs) (n := 1) (ω := z)
        (hz 1 one_pos) (Nat.le_ceil (D (1,z))) (Nat.cast_nonneg _)
      rw [Nat.cast_one, sqrt_one, mul_one] at h
      exact h
    exact ⟨(Nat.cast_le.mpr (Nat.sInf_le (s := {k | p (z 0) k}) hv)).trans
      (Nat.ceil_lt_add_one (hd _)).le, (eq _).mpr
        (Nat.sInf_mem (s := {k | p (z 0) k}) ⟨_, hv⟩)⟩
  have h₀ := (Stream.iid q).measurePreserving 0
  refine ⟨u, hm, hu, (h₀.integrable_comp hm.aestronglyMeasurable).mp ?_, hc.mono fun _ h => h.2⟩
  refine ((Uniform.integrable hD 1).add (integrable_const (1:ℝ))).mono'
    (hm.comp h₀.measurable).aestronglyMeasurable ?_
  filter_upwards [hc] with z hz
  rw [Real.norm_eq_abs, comp_apply, abs_of_nonneg (hu _)]
  exact hz.1

/-- The total overshoot budget is eventually at most linear along
almost every stream, by the ordinary scalar strong law. -/
theorem step_sum :
    ∃ M > (0:ℝ), ∀ᵐ z ∂Stream.law q, ∃ U : ℕ → ℝ, (∀ j, 0 ≤ U j) ∧
      (∀ j, Blocks.data obs j z ∈ B.gauge.good 1 (√(U j))) ∧
      ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, U i) ≤ M * n := by
  obtain ⟨u, hm, hu, hi, hh⟩ := B.step_budget
  let Ys (j : ℕ) := u ∘ (obs (X := X) j)
  have h₀ := (Stream.iid q).measurePreserving 0
  have hd (j : ℕ) : IdentDistrib (Ys j) (Ys 0) (Stream.law q) (Stream.law q) :=
    (show IdentDistrib (obs j) (obs 0) (Stream.law q) (Stream.law q) from
      ⟨((Stream.iid q).measurePreserving j).measurable.aemeasurable,
        h₀.measurable.aemeasurable,
        ((Stream.iid q).measurePreserving j).map_eq.trans h₀.map_eq.symm⟩).comp hm
  have ht := strong_law_ae_real Ys (h₀.integrable_comp_of_integrable hi)
    (fun _ _ h => ((Stream.iid q).indep.indepFun h).comp hm hm) hd
  let a := ∫ z, Ys 0 z ∂Stream.law q
  refine ⟨|a|+1, by positivity, ?_⟩
  filter_upwards [ht, ae_all_iff.mpr fun j =>
    (Blocks.preserves (Stream.iid q) j).quasiMeasurePreserving.ae hh] with z hz h
  refine ⟨fun j => Ys j z, fun _ => hu _, fun j => ?_, ?_⟩
  · simpa only [Blocks.data, obs, Nat.add_zero, Ys, comp_apply] using h j
  filter_upwards [hz.eventually_lt_const ((le_abs_self a).trans_lt (lt_add_one _)),
    eventually_gt_atTop 0] with n hn hp
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hn).le

end Rati.SLT.Phase.Basin
