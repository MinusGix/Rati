/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.ExcursionCover
import RatiSLT.Analytic.JointRecurrence

/-!
# Exclusion starting at five constrained scores

The summable side of the critical excursion test. A path near or
beyond the radial endpoint cannot keep four orthogonal deviations
bounded by any constant times one plus the absolute radial excess,
when all these displacements are measured in the short scale.

Conversely in dimension at most four, even a prescribed large excess
can occur repeatedly with the other displacements bounded. The two
statements apply to the same triangular regions and the same iid,
finite-third-moment class.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Joint

variable {X I : Type*} {F : I → X → ℝ} {i : I} {n m : ℕ} {K M C : ℝ} {z : ℕ → X}

def budgetTerm (l : ℕ) :=
  1 / (log (↑(2^l:ℕ) : ℝ) * height (2^l) ^ 3)

theorem dyadic_infinite : Tendsto (fun j : ℕ => 2^j : ℕ → ℕ) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

private theorem condensed_height :
    ∀ᶠ l : ℕ in atTop, √(log 2) * √l ≤ height (2^(2^l:ℕ)) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have he := tendsto_natCast_atTop_atTop.atTop_mul_const hp
  filter_upwards [he.eventually_ge_atTop (-2 * log (log 2))] with l hl
  change -2 * log (log 2) ≤ (l:ℝ) * log 2 at hl
  unfold height time
  rw [← sqrt_mul hp.le]
  apply sqrt_le_sqrt
  push_cast
  rw [log_pow,log_mul (by positivity) hp.ne', Nat.cast_pow, Nat.cast_ofNat,log_pow]
  linarith only [hl]

private theorem root_sum : Summable fun l : ℕ => 1 / (√(l:ℝ)) ^ 3 := by
  have hs := Real.summable_one_div_nat_rpow.mpr
    (show (1:ℝ) < 1/2 * (3:ℕ) by norm_num)
  refine hs.congr fun l => ?_
  rw [rpow_mul_natCast (Nat.cast_nonneg _) _ 3,sqrt_eq_rpow]

/-- Condensing the dyadic block costs produces a convergent 3/2
power series. This is where the fifth coordinate matters. -/
theorem budget_sum : Summable budgetTerm := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hm : 0 ≤ᶠ[atTop] budgetTerm := by
    filter_upwards [(Profile.log_top.comp dyadic_infinite).eventually_gt_atTop 0] with l hl
    change 0 < log (↑(2^l:ℕ) : ℝ) at hl
    change 0 ≤ budgetTerm l
    have : 0 ≤ height (2^l) := sqrt_nonneg _
    unfold budgetTerm
    positivity
  have hd : ∀ᶠ l in atTop, budgetTerm (l+1) ≤ budgetTerm l := by
    filter_upwards [(Profile.log_top.comp dyadic_infinite).eventually_gt_atTop 0,
      (height_top.comp dyadic_infinite).eventually_gt_atTop 0,
      dyadic_infinite.eventually_gt_atTop 1] with l hl hh he
    change 0 < log (↑(2^l:ℕ) : ℝ) at hl
    change 0 < height (2^l) at hh
    have hle : (2:ℕ)^l ≤ 2^(l+1) := by gcongr; norm_num
    apply one_div_le_one_div_of_le (by positivity)
    have ht : height (2^l) ≤ height (2^(l+1)) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left (time_mono he hle) zero_le_two)
    gcongr
  apply (summable_condensed_iff_of_eventually_nonneg hm hd).mp
  refine (root_sum.mul_left (1 / (log 2 * √(log 2)^3))).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0,condensed_height] with l hl he
  have hh : 0 < height (2^(2^l:ℕ)) := lt_of_lt_of_le (by positivity) he
  rw [norm_of_nonneg (by unfold budgetTerm; push_cast;rw [log_pow];positivity)]
  unfold budgetTerm
  rw [Nat.cast_pow, Nat.cast_ofNat,log_pow,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,
    ← mul_div_assoc, mul_div_mul_left _ _ (by positivity),one_div_mul_one_div,
    mul_assoc, ← mul_pow]
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- All coordinates use radius divided by log log n as the unit of
displacement. The radial coordinate has a lower bound, the absolute
tangential coordinates have a linearly increasing allowance. -/
structure Corridor (i : I) (C : ℝ) (n : ℕ) (y : I → ℝ) : Prop where
  base : -C ≤ time n * (y i - 1)
  side : ∀ j, j ≠ i → |time n * y j| ≤ C * (1 + |time n * (y i - 1)|)

theorem Corridor.mono {y : I → ℝ} (h : Corridor i C n y) (h' : C ≤ M) :
    Corridor i M n y := by
  refine ⟨(neg_le_neg h').trans h.base,fun k hk => (h.side k hk).trans ?_⟩
  gcongr

private theorem frozen (hm : 4 ≤ m) (ht : 0 < time m) (hn : m ≤ n) (hu : n ≤ 2 * m)
    (hh : 2 ≤ height m ^ 2) (hx : |reading (F i) n z| < 2) :
    |scaled F (height m) n z i - 2 * time n * reading (F i) n z| ≤ 4 ∧
    |scaled F (height m) n z i| ≤ 4 * height m ^ 2 := by
  obtain ⟨he,hb⟩ := height_change hm ht.le hn (by omega)
  have hp := ht.trans_le (time_mono (by omega) hn)
  have hm' : 0 ≤ height m := sqrt_nonneg _
  have hn' := hm'.trans he
  have hd : |height m * height n - height n ^ 2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hb,
      mul_le_mul_of_nonneg_left he hm', mul_le_mul_of_nonneg_right he hn']
  rw [scaled,scaled_factor _ (by omega) hp, ← height_sq hp.le, mul_div_cancel_right₀ _
    (by have hn' : 0 < n := by omega
        positivity)]
  constructor
  · rw [← sub_mul,abs_mul]
    exact (mul_le_mul hd hx.le (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
  rw [abs_mul,abs_of_nonneg (mul_nonneg hm' hn')]
  refine (mul_le_mul_of_nonneg_left hx.le (mul_nonneg hm' hn')).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he hn',hh,hb]

/-- Decompose a corridor visit according to its integer radial excess
on the block's frozen scale. -/
theorem found (hC : 0 ≤ C) (hm : 4 ≤ m) (ht : 0 < time m)
    (hn : m ≤ n) (hu : n ≤ 2 * m) (hh : 2 * C + 4 ≤ height m ^ 2)
    (hx : ∀ j, |reading (F j) n z| < 2)
    (hy : Corridor i C n (vector F z n)) :
    z ∈ search F i (2 * C + 4) (4 + C * (9 + (2 * C + 4))) m := by
  let K := 2 * C + 4
  let d := scaled F (height m) n z i - height m ^ 2 + K
  let j := ⌊d⌋₊
  have h (k) := frozen hm ht hn hu (by linarith) (hx k)
  have he := abs_le.mp (h i).1
  have h₀ := hy.base
  unfold vector at h₀
  rw [height_sq ht.le] at hh
  have hl := time_mono (by omega : 1 < m) hn
  have hp := ht.trans_le hl
  have h₁ := (height_change hm ht.le hn (by omega)).2
  rw [height_sq ht.le,height_sq hp.le] at h₁
  have hd : 0 ≤ d := by
    unfold d K
    rw [height_sq ht.le]
    linarith only [h₀, hl, he]
  have hj : (j:ℝ) ≤ d := Nat.floor_le hd
  have hj' : d < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have hjb : j ∈ bands (height m) := by
    rw [bands,Finset.mem_range,Nat.lt_succ_iff]
    apply Nat.le_floor
    refine hj.trans ?_
    unfold d K
    have htop := (le_abs_self _).trans (h i).2
    rw [height_sq ht.le] at htop ⊢
    linarith only [htop,hh,ht]
  refine mem_iUnion₂.mpr ⟨j,hjb,mem_iUnion₂.mpr
    ⟨n,Finset.mem_Icc.mpr ⟨hn,hu⟩,?_,fun k => (h k).2⟩⟩
  intro k
  by_cases hk : k = i
  · subst k
    simp only [center,span,↓reduceIte]
    unfold d K at hj hj'
    rw [abs_le]
    constructor <;> linarith only [hj,hj',show 0 ≤ C * (9 + (2 * C + 4)) by positivity]
  simp only [center,span,hk,↓reduceIte,sub_zero]
  have hr : 2 * |time n * (reading (F i) n z - 1)| ≤ j + K + 7 := by
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul,abs_le]
    unfold d at hj hj'
    rw [height_sq ht.le] at hj hj'
    constructor <;> linarith only [hj,hj',he,hl,h₁,
      Nat.cast_nonneg (α := ℝ) j,show 0 ≤ K by unfold K; positivity]
  have hc := hy.side k hk
  unfold vector at hc
  have htri := abs_sub_le (scaled F (height m) n z k) (2 * time n * reading (F k) n z) 0
  rw [sub_zero,sub_zero] at htri
  refine htri.trans
    ((add_le_add (h k).1 le_rfl).trans ?_)
  rw [mul_assoc,abs_mul,abs_of_pos zero_lt_two]
  change _ ≤ (4 + C * (9 + K)) * (1+j)
  have hm' : C ≤ 4 + C * (9 + K) := by
    have : 0 ≤ C * K := by unfold K; positivity
    linarith
  linarith only [hc,mul_le_mul_of_nonneg_left hr hC,
    mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg j)]

variable [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xs : ℕ → Ω → X}

theorem no_search [Fintype I] (H : OrthonormalScores q F) (hr : 5 ≤ Fintype.card I)
    (i : I) (K : ℝ) (hM : 1 ≤ M) :
    ∀ᵐ z ∂law q, ∀ᶠ l : ℕ in atTop, z ∉ search F i K M (2^l) := by
  obtain ⟨B,hB,hb⟩ := search_bound H hr i K hM
  have hs : Summable (fun l : ℕ => (law q).real (search F i K M (2^l))) := by
    refine (budget_sum.mul_left B).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [dyadic_infinite.eventually hb] with l hl
    rw [norm_of_nonneg measureReal_nonneg,budgetTerm,← div_eq_mul_one_div]
    exact hl
  apply ae_eventually_notMem
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using hs.tsum_ofReal_ne_top

theorem no_corridor [Fintype I] (H : OrthonormalScores q F) (hr : 5 ≤ Fintype.card I)
    (i : I) (hC : 0 ≤ C) :
    ∀ᵐ z ∂law q, ∀ᶠ n in atTop, ¬ Corridor i C n (vector F z n) := by
  have hm : 1 ≤ 4 + C * (9 + (2 * C + 4)) := by
    have : 0 ≤ C * (9 + (2 * C + 4)) := by positivity
    linarith
  have ht : Tendsto (fun n => Nat.log 2 n) atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    exact (eventually_ge_atTop (2^j)).mono fun _ h => Nat.le_log_of_pow_le (by decide) h
  have hu := dyadic_infinite.comp ht
  filter_upwards [orthogonal_upper H, no_search H hr i (2 * C + 4) hm] with z hz hs
  filter_upwards [hz, ht.eventually hs, hu.eventually_ge_atTop 4,
    (time_top.comp hu).eventually_gt_atTop 0,
    (time_top.comp hu).eventually_ge_atTop (C+2),eventually_gt_atTop 0] with
    n hn he hl hp hh hpos hv
  have hb := Nat.pow_log_le_self 2 hpos.ne'
  have hk := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ'] at hk
  refine he (found hC hl hp hb hk.le ?_ hn hv)
  change C + 2 ≤ time (2 ^ Nat.log 2 n) at hh
  change 0 < time (2 ^ Nat.log 2 n) at hp
  rw [height_sq hp.le]
  linarith only [hh]

/-- Starting at five coordinates, eventually no visit for *any* fixed
allowance, including allowances chosen from the sample path itself. -/
theorem exclusion [Fintype I] (hiid : IsIIDSample q Xs P)
    (H : OrthonormalScores q F) (hr : 5 ≤ Fintype.card I) (i : I) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, ∀ᶠ n in atTop,
      ¬ Corridor i C n (vector F (fun u => Xs u ω) n) := by
  have h := ae_all_iff.mpr fun k : ℕ => no_corridor H hr i (Nat.cast_nonneg k)
  filter_upwards [(preserving hiid).quasiMeasurePreserving.ae h] with ω hω C
  exact (hω ⌈C⌉₊).mono fun _ he hx => he (hx.mono (Nat.le_ceil C))

/-- Exact dimension test. Repeated visits to one fixed corridor are
equivalent to at most four constrained orthogonal coordinates. -/
theorem dimension_iff [Fintype I] (hiid : IsIIDSample q Xs P)
    (H : OrthonormalScores q F) (i : I) :
    ∀ᵐ ω ∂P, (∃ C : ℝ, ∃ᶠ n in atTop,
      Corridor i C n (vector F (fun u => Xs u ω) n)) ↔ Fintype.card I ≤ 4 := by
  rcases le_or_gt (Fintype.card I) 4 with hd | hd
  · filter_upwards [recurrence hiid H (Finset.mem_univ i) 0 (by simpa)] with ω hω
    refine iff_of_true ⟨14,(hω 0).mono fun n hn => ?_⟩ hd
    refine ⟨le_trans (by norm_num) hn.radial.le, fun j hj =>
      (hn.tight _ (Finset.mem_univ j) hj).trans ?_⟩
    exact le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right (abs_nonneg _))
  filter_upwards [exclusion hiid H hd i] with ω hω
  exact iff_of_false (fun ⟨C,hC⟩ => hC (hω C)) (not_le.mpr hd)

end Joint

end Rati.SLT.Phase.Stream.LIL
