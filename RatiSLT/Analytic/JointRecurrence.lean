/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.BoxBounds

/-!
# Joint recurrence through four constrained score directions

A radial fluctuation can beat the iterated-logarithm radius by an
arbitrarily large multiple of √(n/log log n), with up to three fixed
orthogonal tangential scores still within a constant times that unit
of zero. Any remaining orthogonal scores can at the same dates enter
chosen intervals on the larger √n scale.

This uses only third absolute moments and orthogonality in the
one-observation covariance. The coordinates at one date may be
dependent. We transfer the independent block visits to a single
observation stream, restoring both the old prefix and the actual
sample size in each normalization.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Joint

/-! ## Gaining two powers of the height

Within a block of length m we test at a grid with spacing of order
m/H². At each successful test we retain paths on which subsequent
increments stay below a linear boundary. These retained events are
pairwise disjoint and keep at least half the probability of each
test. This gives order H² opportunities without any assumption that
overlapping partial sums are independent.
-/

section

variable {I X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {F : I → X → ℝ} {i : I} {f : X → ℝ} {D : Finset I} {b : I → ℝ}
  {n m L : ℕ} {K h : ℝ}

/-- A condition on a fresh block after a test. -/
def safe (f : X → ℝ) (L m : ℕ) :=
  {z | ∀ k ∈ Finset.Icc L m, |total f k z| ≤ 8*k / √L}

theorem measurable_safe (hf : Measurable f) (L m : ℕ) : MeasurableSet (safe f L m) := by
  simp only [safe, ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_total hf k).abs measurable_const

omit [MeasurableSpace X] in
theorem safe_past (f : X → ℝ) (L m : ℕ) (z w : ℕ → X) (h : ∀ k < m, z k = w k) :
    z ∈ safe f L m ↔ w ∈ safe f L m := by
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [total_past f (n := k) fun j hj => h j (hj.trans_le (Finset.mem_Icc.mp hk).2)]

private theorem dyadic_cover (hL : 0 < L) (hn : L ≤ n) :
    ∃ j ∈ Finset.range (n+1), 2^j * L ≤ n ∧ n ≤ 2^(j+1) * L := by
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near
    (show 1 ≤ n/L from (Nat.le_div_iff_mul_le hL).mpr (by simpa)) one_lt_two
  have hj := Nat.lt_two_pow_self.trans_le (hl.trans (Nat.div_le_self _ _))
  exact ⟨j, Finset.mem_range.mpr (by omega), (Nat.le_div_iff_mul_le hL).mp hl,
    ((Nat.div_lt_iff_lt_mul hL).mp hu).le⟩

/-- Beyond L steps, with probability at least one half all increments
stay inside a line of slope 8/√L. -/
theorem safe_half (hf : Score q f) (hv : cross q f f = 1) (hL : 0 < L) (m : ℕ) :
    1/2 ≤ (law q).real (safe f L m) := by
  let R (j : ℕ) := 4 * 2^j * √L
  let A (j : ℕ) := {z | ¬ ∀ k ≤ 2^(j+1)*L, |total f k z| ≤ 2*R j}
  let u (j : ℕ) := (1:ℝ)/2/2/2^j
  have ha (j : ℕ) : (law q).real (A j) ≤ u j := by
    have hr : 0 < R j := by unfold R; positivity
    have he : (↑(2^(j+1)*L : ℕ) : ℝ) * cross q f f / R j ^ 2 = u j/2 := by
      rw [hv]
      unfold u R
      push_cast
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg _),pow_succ]
      field_simp
      ring
    have hu : u j ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n := j)]
    exact (hf.maximal hr (he.le.trans (by linarith))).trans_eq
      (by rw [he, mul_div_cancel₀ _ two_ne_zero])
  have hs : (safe f L m)ᶜ ⊆ ⋃ j ∈ Finset.range (m+1), A j := by
    intro z hz
    change ¬ ∀ k ∈ Finset.Icc L m, |total f k z| ≤ 8*k / √L at hz
    push Not at hz
    obtain ⟨k,hk,hz⟩ := hz
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
    obtain ⟨j,hj,hlo,hhi⟩ := dyadic_cover hL hl
    refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by
      rw [Finset.mem_range] at hj; omega),?_⟩
    intro he
    apply hz.not_ge
    refine (he k hhi).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have hu : (2:ℝ)^j * L ≤ k := by exact_mod_cast hlo
    unfold R
    rw [mul_assoc, mul_assoc, ← sq, sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hu : HasSum u (1/2) := hasSum_geometric_two' _
  have hsum := hu.summable.sum_le_tsum (Finset.range (m+1)) (fun j _ => by unfold u; positivity)
  have hh := (measureReal_mono (μ := law q) hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun j _ => ha j).trans (hsum.trans_eq hu.tsum_eq)))
  rw [probReal_compl_eq_one_sub (measurable_safe hf.measurable L m)] at hh
  linarith

private theorem spacing {x y r d l : ℝ} (hxy : x ≤ y) (hy : y ≤ 2 * r)
    (hr : 0 < r) (hl : 0 < l) (hh : 0 < h)
    (he : y ^ 2 - x ^ 2 = d) (hd : l ^ 2 ≤ d) (hs : 4096 * r ^ 2 ≤ h ^ 2 * l ^ 2) :
    4*x + h * (8*d/l) ≤ h ^ 2*(y-x) := by
  have hp : 0 ≤ d := (sq_nonneg _).trans hd
  have hu : 64*r ≤ h*l := by
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith only [hs]
  have h₁ : 4*r*(h * (8*d/l)) ≤ h ^ 2*d/2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hu hp]
  have h₂ : 4*r*(4*x) ≤ h ^ 2*d/2 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hd (sq_nonneg h),
      mul_le_mul_of_nonneg_left (hxy.trans hy) hr.le,sq_nonneg r]
  have h₃ : d ≤ 4*r*(y-x) := by
    linarith only [he,mul_le_mul_of_nonneg_right (show x+y ≤ 4*r by linarith)
      (sub_nonneg.mpr hxy)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*r by positivity)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg h)]

omit [MeasurableSpace X] in
private theorem apart {k : ℕ} {z : ℕ → X} (hi : i ∈ D) (hK : 0 ≤ K) (hh : 0 < h)
    (hm : 0 < m) (hL : 0 < L) (hs : 4096 * m ≤ h ^ 2 * L) (hn : m ≤ n)
    (hk : L ≤ k) (hu : n + k ≤ 2 * m)
    (h₁ : z ∈ target F i D b K h n) (h₂ : z ∈ target F i D b K h (n + k)) :
    Blocks.data obs n z ∉ safe (F i) L m := by
  intro hx
  have hq := le_trans (le_abs_self _) (hx k (Finset.mem_Icc.mpr ⟨hk,by omega⟩))
  have hn' : 0 < n := by omega
  have h₃ : √(↑(n + k:ℕ):ℝ) ≤ 2*√m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow,sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast show n + k ≤ 2^2 * m by omega
  have hxy : √(n:ℝ) ≤ √(↑(n + k:ℕ):ℝ) := by gcongr; omega
  have hg := spacing hxy h₃ (by positivity) (l := √(L:ℝ))
    (d := k) (by positivity) hh (by
      rw [sq_sqrt (by positivity), sq_sqrt (by positivity), Nat.cast_add, add_sub_cancel_left])
    (by rw [sq_sqrt (by positivity)]; exact_mod_cast hk)
    (by rwa [sq_sqrt (by positivity),sq_sqrt (by positivity)])
  have ha := (radial hi h₁).2
  have hb := (radial hi h₂).1
  rw [scaled,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at ha
  rw [scaled,div_mul_eq_mul_div,lt_div_iff₀ (by positivity),total_add] at hb
  linarith only [ha,hb,hg,mul_le_mul_of_nonneg_left hq hh.le,
    mul_le_mul_of_nonneg_left hxy hK]

omit [MeasurableSpace X] in
theorem target_past (F : I → X → ℝ) (i : I) (D : Finset I) (b : I → ℝ) (K h : ℝ)
    (n : ℕ) (z w : ℕ → X) (he : ∀ k < n, z k = w k) :
    z ∈ target F i D b K h n ↔ w ∈ target F i D b K h n := by
  simp only [target, mem_ofPred_eq, scaled, fun j => total_past (F j) he]

/-- At least one visit somewhere between m and 2m. -/
def visit (F : I → X → ℝ) (i : I) (D : Finset I) (b : I → ℝ) (K : ℝ) (m : ℕ) :=
  ⋃ n ∈ Finset.Icc m (2 * m), target F i D b K (height m) n

theorem measurable_visit [Countable I] (hF : ∀ j, Measurable (F j))
    (i : I) (D : Finset I) (b : I → ℝ) (K : ℝ) (m : ℕ) :
    MeasurableSet (visit F i D b K m) :=
  MeasurableSet.biUnion (Set.to_countable _) fun n _ =>
    measurable_target hF i D b K _ n

omit [MeasurableSpace X] in
theorem visit_past (F : I → X → ℝ) (i : I) (D : Finset I) (b : I → ℝ) (K : ℝ) (m : ℕ)
    (z w : ℕ → X) (he : ∀ k < 2 * m, z k = w k) :
    z ∈ visit F i D b K m ↔ w ∈ visit F i D b K m := by
  simp only [visit, mem_iUnion, exists_prop]
  exact exists_congr fun n => and_congr_right fun hn =>
    target_past _ _ _ _ _ _ _ _ _ (fun k hk => he k (hk.trans_le (Finset.mem_Icc.mp hn).2))

private theorem grid (H : OrthonormalScores q F) [Countable I]
    (hi : i ∈ D) (hK : 0 ≤ K) (hm : 0 < m) (hh : 0 < height m)
    (hL : 0 < L) (hs : 4096 * m ≤ height m ^ 2 * L) {p : ℝ}
    (ht : ∀ n ≥ m, p ≤ (law q).real (target F i D b K (height m) n)) :
    (↑(m/L+1:ℕ):ℝ) * (p/2) ≤ (law q).real (visit F i D b K m) := by
  let t (j : ℕ) := m + j*L
  let J := Finset.range (m/L+1)
  have hm' (j : ℕ) : m ≤ t j := Nat.le_add_right _ _
  have hu (j) (hj : j ∈ J) : t j ≤ 2 * m := by
    have hx := (Nat.le_div_iff_mul_le hL).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    unfold t
    omega
  let S (j) := target F i D b K (height m) (t j)
  let T := safe (F i) L m
  let A (j) := S j ∩ Blocks.data obs (t j) ⁻¹' T
  have hS j : MeasurableSet (S j) := measurable_target (fun l => (H.score l).measurable) ..
  have hT : MeasurableSet T := measurable_safe (H.score i).measurable _ _
  have hA j : MeasurableSet (A j) :=
    (hS j).inter ((Blocks.preserves (iid q) (t j)).measurable hT)
  have hsub : (⋃ j ∈ J, A j) ⊆ visit F i D b K m := by
    intro z hz
    obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm' j,hu _ hj⟩,hz.1⟩
  have he {j l} (hl : l ∈ J) (hj : j < l) : Disjoint (A j) (A l) := by
    have hb : t j + L ≤ t l := by
      have h := Nat.mul_le_mul_right L hj
      rw [Nat.succ_mul] at h
      unfold t
      omega
    have hu' := hu l hl
    refine disjoint_left.mpr fun z hz hw => ?_
    have ha : t j + (t l - t j) = t l := by omega
    exact apart (k := t l - t j) hi hK hh hm hL hs (hm' j)
      (by omega) (by omega) hz.1 (by rw [ha]; exact hw.1) hz.2
  have hd : Set.PairwiseDisjoint (↑J) A := by
    intro j hj l hl h
    rcases h.lt_or_gt with h|h
    · exact he hl h
    exact (he hj h).symm
  have hp (j) : p/2 ≤ (law q).real (A j) := by
    have hr : (law q).real (A j) = (law q).real (S j) * (law q).real T :=
      Gauge.past_future (n := t j) (k := m) (hS j) hT (target_past _ _ _ _ _ _ _) (safe_past _ _ _)
    rw [hr, div_eq_mul_one_div]
    exact mul_le_mul (ht _ (hm' j)) (safe_half (H.score i) (H.unit i) hL m)
      (by norm_num) measureReal_nonneg
  refine le_trans ?_ (measureReal_mono hsub (measure_ne_top _ _))
  rw [measureReal_biUnion_finset hd (fun j _ => hA j) (fun _ _ => measure_ne_top _ _)]
  simpa only [Finset.sum_const, J, Finset.card_range, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := J) fun j _ => hp j)

theorem opportunities (hm : 0 < m) (hh : 0 < h) (hs : h ^ 2 ≤ m) :
    ∃ L : ℕ, 0 < L ∧ 4096 * m ≤ h ^ 2 * L ∧
      h ^ 2 ≤ 4097 * (↑(m/L+1:ℕ):ℝ) := by
  obtain ⟨L,hL,h₁,h₂⟩ := spacing_step (show (0:ℝ) < 4096 by norm_num) hm hh hs
  refine ⟨L,hL,h₁,?_⟩
  have he : (m:ℝ) ≤ L * (↑(m/L+1:ℕ):ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ m hL).le
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (m/L+1)),
    mul_le_mul_of_nonneg_left he (sq_nonneg h)]

/-- Thin coordinates cost H each. The grid saves two powers of H. -/
theorem visit_lower [Finite I] (H : OrthonormalScores q F)
    (hi : i ∈ D) (b : I → ℝ) (hK : 0 ≤ K) (hd : D.card ≤ 4) :
    ∃ C > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
      C / (log m * height m ^ 2) ≤ (law q).real (visit F i D b K m) := by
  obtain ⟨C,hC,hp⟩ := lower H hi b hK
  refine ⟨C/8194,by positivity,?_⟩
  filter_upwards [hp, height_top.eventually_ge_atTop 1, height_le,
    Profile.log_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with m ht hh he hl hm
  have hh' : 0 < height m := zero_lt_one.trans_le hh
  obtain ⟨L,hL,h₁,h₂⟩ := opportunities hm hh' he
  have hu (n : ℕ) (hn : m ≤ n) : C / (log m * height m ^ 4) ≤
      (law q).real (target F i D b K (height m) n) :=
    le_trans (div_le_div_of_nonneg_left hC.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh hd) hl.le)) (ht _ hn)
  refine le_trans ?_ (grid H hi hK hm hh' hL h₁ hu)
  field_simp
  linarith only [h₂]

open Overshoot

theorem divergent : ¬ Summable (fun j : ℕ => 1 / (j * log j * log (log j))) := by
  let r (j : ℕ) := 1 / (j * log j * log (log j))
  have hr : 0 ≤ᶠ[atTop] r := by
    filter_upwards [Profile.log_top.eventually_gt_atTop 0,
      time_top.eventually_gt_atTop 0] with j hj ht
    change 0 < log (log j) at ht
    change 0 ≤ 1 / (j * log j * log (log j))
    positivity
  have hm : ∀ᶠ j in atTop, r (j+1) ≤ r j := by
    filter_upwards [Profile.log_top.eventually_gt_atTop 0,
      time_top.eventually_gt_atTop 0,eventually_gt_atTop 0] with j hj ht hp
    change 0 < log (log j) at ht
    unfold r
    apply one_div_le_one_div_of_le (by positivity)
    gcongr <;> omega
  intro hs
  have hd := (summable_condensed_iff_of_eventually_nonneg hr hm).mpr hs
  apply Overshoot.divergent
  refine hd.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  have ht : 0 < log 2 := log_pos (by norm_num)
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ht
  filter_upwards [he.eventually_gt_atTop 1, Profile.log_top.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with j hj hl hp
  have hu : j * log 2 ≤ (j:ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
  have hh : 0 < log (j * log 2) := log_pos hj
  rw [norm_of_nonneg (by positivity)]
  unfold r
  push_cast
  rw [log_pow, ← mul_div_assoc, mul_assoc (_^j), mul_div_mul_left _ _ (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hu (log_le_log (by positivity) hu) hh.le (Nat.cast_nonneg _))

theorem budget :
    ∀ᶠ j : ℕ in atTop,
      log (size j) * height (size j) ^ 2 ≤ 48 * (j * log j * log (log j)) := by
  filter_upwards [Profile.log_top.eventually_ge_atTop 3, time_bound,
    (time_top.comp size_top).eventually_gt_atTop 0] with j hj ht hp
  have hl : 0 < log j := by linarith
  have hll : 0 < log (log j) := log_pos (by linarith)
  have he : (base j:ℝ) ≤ 2 * log j := by
    unfold base
    push_cast
    linarith only [hj, Nat.ceil_lt_add_one hl.le]
  have hb := log_le_log (by have := base_ge j; positivity) he
  rw [log_mul two_ne_zero hl.ne'] at hb
  have hh : log (base j) ≤ 2 * log (log j) := by
    linarith only [hb, log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ log j by linarith)]
  have hm : log (size j) ≤ 12 * j * log (log j) := by
    unfold size
    push_cast
    rw [log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg j)]
  have h : height (size j) ^ 2 ≤ 4 * log j := by rw [height_sq hp.le]; linarith
  refine (mul_le_mul hm h (sq_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- Independent blocks of length twice the nominal size see infinitely
many joint visits, including when exactly four coordinates are thin. -/
theorem fresh_visits [Finite I] (H : OrthonormalScores q F) (hi : i ∈ D)
    (b : I → ℝ) (hK : 0 ≤ K) (hd : D.card ≤ 4) :
    ∀ᵐ z ∂law q, ∃ᶠ j in atTop,
      Blocks.data obs (2 * start j) z ∈ visit F i D b K (size j) := by
  refine fresh (K := fun j => 2 * size j) (N := fun j => 2 * start j)
    (fun _ _ h => Nat.mul_le_mul_left _ (start_strict.monotone h))
    (fun j => by rw [start_succ, Nat.mul_add])
    (fun j => measurable_visit (fun k => (H.score k).measurable) ..)
    (fun j => visit_past _ _ _ _ _ _) ?_
  obtain ⟨C,hC,hp⟩ := visit_lower H hi b hK hd
  intro hs
  apply divergent
  apply (summable_mul_left_iff (show C/48 ≠ 0 by positivity)).mp
  refine hs.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [budget, size_top.eventually hp, time_top.eventually_gt_atTop 0,
    Profile.log_top.eventually_gt_atTop 0, (Profile.log_top.comp size_top).eventually_gt_atTop 0,
    (height_top.comp size_top).eventually_gt_atTop 0, eventually_gt_atTop 0]
    with j hj he ht hl hs' hh hm
  change 0 < log (log j) at ht
  change 0 < height (size j) at hh
  change 0 < log (size j) at hs'
  rw [norm_of_nonneg (by positivity), ← div_eq_mul_one_div, div_div]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hj).trans he

end

/-! ## Restoring the prefix -/

variable {I X : Type*} {F : I → X → ℝ} {i : I} {D : Finset I} {b : I → ℝ}
  {p n m : ℕ} {K : ℝ} {z : ℕ → X}

theorem scaled_factor (h : ℝ) (hN : 0 < N) (ht : 0 < time N)
    (F : I → X → ℝ) (z : ℕ → X) (i : I) (n : ℕ) :
    h / √n * total (F i) N z =
      (h * height N * √N / √n) * reading (F i) N z := by
  have hh : 0 < height N := by unfold height; positivity
  rw [reading, radius_eq ht.le]
  by_cases hn : n = 0
  · simp [hn]
  field_simp

private theorem coefficient {l h x y u : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h)
    (hs : h ^ 2 ≤ l ^ 2 + 2) (hx : 0 < x) (hy : x ≤ y)
    (hb : y ≤ x + u) (hc : h ^ 2 * u ≤ 8 * x) :
    |h ^ 2 - l * h * y / x| ≤ 8 := by
  have hp := hl.trans hlh
  rw [abs_le, le_sub_comm, div_le_iff₀ hx, sub_le_comm, le_div_iff₀ hx]
  constructor
  · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlh hp) (hx.le.trans hy)
    linarith only [hh, hc, mul_le_mul_of_nonneg_left hb (sq_nonneg h)]
  · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlh hl) hx.le
    linarith only [hh, mul_le_mul_of_nonneg_right hs hx.le,
      mul_le_mul_of_nonneg_left hy (mul_nonneg hl hp), hx]

/-- Restoring the prefix and changing the normalization costs only a
bounded amount in the thinnest coordinate scale. -/
theorem restore (hp : 1 < p) (ht : 0 < time p) (hpm : p ≤ m) (hm : 4 ≤ m)
    (hl : 1 ≤ time m) (hs : time m ^ 2 * p ≤ 2 * (m : ℝ))
    (hn : m ≤ n) (hu : n ≤ 2 * m)
    (h₀ : |reading (F i) p z| < 2) (h₁ : |reading (F i) (p + n) z| < 2) :
    |scaled F (height (p + n)) (p + n) z i -
      scaled F (height m) n (Blocks.data obs p z) i| ≤ 24 := by
  have hN : m ≤ p + n := by omega
  have he := time_mono (by omega : 1 < m) hN
  have ht' := ht.trans_le (time_mono hp hpm)
  have htN := ht'.trans_le he
  have hn' : 0 < n := by omega
  have h₀' : 0 ≤ height m := sqrt_nonneg _
  have hₚ : height p ≤ height m := sqrt_le_sqrt (by gcongr; exact time_mono hp hpm)
  obtain ⟨hₘ,h₂⟩ := height_change hm ht'.le hN (by omega)
  have ht₁ : time m * √p ≤ 2 * √n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith only [hs, show (m : ℝ) ≤ n by exact_mod_cast hn, Nat.cast_nonneg (α := ℝ) n]
  have ht₂ : height (p + n) ^ 2 * √p ≤ 8 * √n := by
    rw [height_sq ht'.le] at h₂
    linarith only [ht₁, mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg (p:ℝ)),
      mul_le_mul_of_nonneg_right hl (sqrt_nonneg (p:ℝ))]
  have hc := coefficient h₀' hₘ h₂ (show 0 < √(n:ℝ) by positivity)
    (show √(n:ℝ) ≤ √(↑(p + n:ℕ):ℝ) by gcongr; omega)
    (by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by positivity),Nat.cast_add, add_sq, sq_sqrt (by positivity),
        sq_sqrt (by positivity)]
      linarith only [mul_nonneg (sqrt_nonneg (n:ℝ)) (sqrt_nonneg (p:ℝ))]) ht₂
  have ht₃ : |height m * height p * √p / √n| ≤ 4 := by
    have : 0 ≤ height p := sqrt_nonneg _
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hₚ h₀') (sqrt_nonneg (p:ℝ))) ?_
    rw [← sq,height_sq ht'.le]
    linarith only [ht₁]
  have hin : total (F i) n (Blocks.data obs p z) =
      total (F i) (p + n) z - total (F i) p z := by rw [total_add,add_sub_cancel_left]
  rw [self_scaled (by omega) htN, ← height_sq htN.le, scaled, hin,
    mul_sub, scaled_factor _ (by omega) htN, scaled_factor _ (by omega) ht,
    sub_sub_eq_add_sub, add_sub_right_comm, ← sub_mul]
  exact (abs_add_le ..).trans (by
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul hc h₁.le (abs_nonneg _) (by norm_num),
      mul_le_mul ht₃ h₀.le (abs_nonneg _) (by norm_num)])

/-- Precision at a single sample size. Radial excess and the tight
tangents use the short scale. Other coordinates use standard deviations. -/
structure VisitAt (i : I) (D : Finset I) (b : I → ℝ) (K : ℝ) (n : ℕ)
    (y : I → ℝ) : Prop where
  radial : K < time n * (y i - 1)
  cap : time n * (y i - 1) < K + 30
  tight : ∀ j ∈ D, j ≠ i → |time n * y j| ≤ 14
  loose : ∀ j ∉ D, |height n * y j - b j| ≤ 30

theorem restore_visit (hp : 1 < p) (ht : 0 < time p) (hpm : p ≤ m) (hm : 4 ≤ m)
    (hl : 1 ≤ time m) (hs : time m ^ 2 * p ≤ 2 * (m : ℝ))
    (hn : m ≤ n) (hu : n ≤ 2 * m) (hi : i ∈ D)
    (h₀ : ∀ j, |reading (F j) p z| < 2) (h₁ : ∀ j, |reading (F j) (p + n) z| < 2)
    (hb : ∀ j, |b j| ≤ height m)
    (hz : Blocks.data obs p z ∈ target F i D b (2 * K + 26) (height m) n) :
    VisitAt i D b K (p + n) (vector F z (p + n)) := by
  have hN : m ≤ p + n := by omega
  have ht' := ht.trans_le (time_mono hp hpm)
  have htN := ht'.trans_le (time_mono (by omega) hN)
  obtain ⟨hₘ,h₂⟩ := height_change hm ht'.le hN (by omega)
  have hh : 1 ≤ height m := by
    apply le_of_sq_le_sq _ (show 0 ≤ height m from sqrt_nonneg _)
    rw [height_sq ht'.le]
    linarith
  have hh' := hh.trans hₘ
  have h (j) := abs_le.mp (restore hp ht hpm hm hl hs hn hu (h₀ j) (h₁ j))
  simp_rw [self_scaled (by omega) htN] at h
  obtain ⟨ha,hc⟩ := radial hi hz
  refine ⟨?_,?_,?_,?_⟩
  · unfold vector
    rw [height_sq htN.le] at h₂
    linarith only [h₂, ha, (h i).1]
  · unfold vector
    have h₃ := pow_le_pow_left₀ (zero_le_one.trans hh) hₘ 2
    rw [height_sq htN.le] at h₃
    linarith only [h₃, hc, (h i).2]
  · intro j hj he
    unfold vector
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (tight hz hj he),h j]
  intro j hj
  have he : |scaled F (height m) n (Blocks.data obs p z) j - height m * b j| ≤
      height m * 4 := by
    rw [scaled,div_mul_eq_mul_div, mul_div_assoc, ← mul_sub, abs_mul,
      abs_of_nonneg (zero_le_one.trans hh)]
    exact mul_le_mul_of_nonneg_left (loose (zero_lt_one.trans_le hh) hi hz hj)
      (zero_le_one.trans hh)
  have hd : |(height (p + n) - height m) * b j| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hₘ)]
    refine (mul_le_mul_of_nonneg_left (hb j) (sub_nonneg.mpr hₘ)).trans ?_
    nlinarith only [h₂, mul_le_mul_of_nonneg_left hₘ (sub_nonneg.mpr hₘ),
      mul_le_mul_of_nonneg_left hₘ (zero_le_one.trans hh)]
  unfold vector
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hh')
  have hmul (x : ℝ) : height (p + n) * |x| = |height (p + n) * x| := by
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hh')]
  rw [hmul, mul_sub, ← mul_assoc, ← sq,
    height_sq htN.le,abs_le]
  constructor <;> linarith only [abs_le.mp he, abs_le.mp hd, hh', hₘ, h j]

open Overshoot

variable [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]

theorem block_prefix : ∀ᶠ j in atTop, 2 * start j ≤ size j ∧
    time (size j) ^ 2 * (↑(2 * start j : ℕ) : ℝ) ≤ 2 * size j := by
  filter_upwards [thin_past, (time_top.comp size_top).eventually_ge_atTop 2] with j hj ht
  change 2 ≤ time (size j) at ht
  constructor
  · have hu : 2 * (start j:ℝ) ≤ size j := le_trans (mul_le_mul_of_nonneg_right
      (show 2 ≤ time (size j)^2 by nlinarith) (Nat.cast_nonneg _)) hj
    exact_mod_cast hu
  · push_cast
    linarith only [hj]

/-- Each fixed displacement target recurs infinitely often on the same
stream. The thin set includes the radial score. -/
theorem frequent [Finite I] (H : OrthonormalScores q F) (hi : i ∈ D)
    (b : I → ℝ) (hK : 0 ≤ K) (hd : D.card ≤ 4) :
    ∀ᵐ z ∂law q, ∃ᶠ n in atTop, VisitAt i D b K n (vector F z n) := by
  have h := fresh_visits H hi b (show 0 ≤ 2 * K + 26 by positivity) hd
  have hT : Tendsto (fun j => 2 * start j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      start_strict.tendsto_atTop
  have hb : ∀ᶠ j in atTop, ∀ a, |b a| ≤ height (size j) :=
    eventually_all.mpr fun a => (height_top.comp size_top).eventually_ge_atTop _
  filter_upwards [h,orthogonal_upper H] with z hz hu
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hu
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨j,hj,hN,hz₀,hp,ht,hm,hl,hb',hpm,hs⟩ := (hz.and_eventually <|
    (hT.eventually_ge_atTop N).and <| (hT.eventually_ge_atTop n₀).and <|
      (hT.eventually_gt_atTop 1).and <| ((time_top.comp hT).eventually_gt_atTop 0).and <|
        (size_top.eventually_ge_atTop 4).and <|
          ((time_top.comp size_top).eventually_ge_atTop 1).and <| hb.and block_prefix).exists
  obtain ⟨n,hn,hz'⟩ := mem_iUnion₂.mp hj
  obtain ⟨hn,hu'⟩ := Finset.mem_Icc.mp hn
  exact ⟨2 * start j + n, hN.trans (Nat.le_add_right _ _),
    restore_visit hp ht hpm hm hl hs hn hu' hi (hn₀ _ hz₀)
      (hn₀ _ (hz₀.trans (Nat.le_add_right _ _))) hb' hz'⟩

/-- Simultaneous radial overshoots and confinement, on an arbitrary
iid sample space. The statement permits choosing the margin after
observing the entire path. -/
theorem recurrence [Finite I] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xs : ℕ → Ω → X} (hiid : IsIIDSample q Xs P) (H : OrthonormalScores q F)
    (hi : i ∈ D) (b : I → ℝ) (hd : D.card ≤ 4) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ᶠ n in atTop,
      VisitAt i D b k n (vector F (fun t => Xs t ω) n) :=
  (preserving hiid).quasiMeasurePreserving.ae <| ae_all_iff.mpr fun k : ℕ =>
    frequent H hi b (Nat.cast_nonneg k) hd

end Joint

end Rati.SLT.Phase.Stream.LIL
