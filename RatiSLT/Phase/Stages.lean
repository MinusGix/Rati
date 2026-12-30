/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Transition

/-!
# Successive stages of one empirical posterior

Fix a model with offsets `c i + u i / t`, then observe the same stream
at several sample sizes. Along `n/t = a log n + b log log n + O(1)`,
the effective log coefficient is `λ i + β a u i` and the effective
log-log coefficient is `m i - 1 - β b u i`. All local SLT inputs are
at fixed temperature, on the original unshifted models.

* `ProfileBounds` transfers the exact vanishing criterion for arbitrary
  nonnegative costs and log prior shifts to the empirical posterior.
* `SampleSize.stages` controls a whole finite list of observations with
  one failure probability. It also applies at ties on the lower envelope.
* `SampleSize.design` exposes every distinct learning coefficient as a
  strict winner, in order. No monotonicity of random posterior paths
  or independence across sample sizes is assumed.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Topology Real Set Rati.Learning

variable {Ω I T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {l : Filter T} {s : I → Profile} {n : T → ℕ} {β : ℝ}

section Bounds

variable [Fintype I] [Nonempty I] {F : T → Ω → I → ℝ}

/-- A stochastic comparison uniform over all changes of prior odds
and all nonnegative costs. The index can be a continuous parameter,
and the sample sizes need only escape to infinity. -/
structure ProfileBounds (P : Measure Ω) (l : Filter T) (F : T → Ω → I → ℝ)
    (s : I → Profile) (n : T → ℕ) : Prop where
  horizon : Tendsto n l atTop
  compare : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ t in l,
    P.real {ω | ¬ PosteriorBounds C (F t ω) (fun i => (s i).score (n t))} ≤ ε

namespace ProfileBounds

private theorem nonneg (E g : I → ℝ) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ (posterior E).expect g :=
  Finset.sum_nonneg fun i _ => mul_nonneg ((posterior E).nonneg i) (hg i)

/-- A deterministic calculation characterizes consistency even for
growing costs, changing priors and moving regions of interest. -/
theorem expect_zero_iff (h : ProfileBounds P l F s n) (w g : T → I → ℝ)
    (hg : ∀ t i, 0 ≤ g t i) :
    TendstoInMeasure P (fun t ω => (posterior (F t ω + w t)).expect (g t)) l (fun _ => 0) ↔
      Tendsto (fun t => (posterior ((fun i => (s i).score (n t)) + w t)).expect (g t))
        l (𝓝 0) := by
  let X t ω := (posterior (F t ω + w t)).expect (g t)
  let bad (t) (C : ℝ) := {ω | ¬ PosteriorBounds C (F t ω) (fun i => (s i).score (n t))}
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (nonneg _ _ (hg _))]
  constructor
  · intro ht
    refine tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun t =>
      he.trans_le (nonneg _ _ (hg t)), fun η hη => ?_⟩
    obtain ⟨C, hC, hb⟩ := h.compare (1/3) (by norm_num)
    filter_upwards [hb, (ht _ (div_pos hη hC)).eventually (gt_mem_nhds
      (show (0 : ℝ) < 1/3 by norm_num))] with t hb' he
    by_contra! hy
    have hu : bad t C ∪ {ω | η / C ≤ X t ω} = univ := by
      refine eq_univ_of_forall fun ω => or_iff_not_imp_left.mpr fun hok => ?_
      rw [mem_ofPred_eq, div_le_iff₀ hC, mul_comm]
      exact le_trans hy ((not_not.mp hok) (w t) (g t) (hg t)).2
    have hv := (measureReal_union_le _ _).trans (add_le_add hb' he.le)
    rw [hu, probReal_univ] at hv
    norm_num at hv
  · intro ht η hη
    refine tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun _ =>
      he.trans_le measureReal_nonneg, fun ε hε => ?_⟩
    obtain ⟨C, hC, hb⟩ := h.compare _ (half_pos hε)
    filter_upwards [hb, ht.eventually (gt_mem_nhds (div_pos hη hC))] with t hb' he
    refine (measureReal_mono ?_).trans_lt (hb'.trans_lt (half_lt_self hε))
    intro ω hω hgood
    exact (not_le_of_gt (((hgood (w t) (g t) (hg t)).1).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp he))) hω

private theorem lower {i : I} (hi : Optimal s i) :
    ∀ᶠ k in atTop, (Fintype.card I : ℝ)⁻¹ ≤ posterior (fun j => (s j).score k) i := by
  have he (j : I) : ∀ᶠ k in atTop, (s i).score k ≤ (s j).score k := by
    rcases hi.eq_or_ahead j with h | h
    · simp [h]
    · exact (h.gap.eventually_ge_atTop 0).mono fun _ hk => sub_nonneg.mp hk
  filter_upwards [eventually_all.mpr he] with k hk
  rw [posterior_eq_inv_sum]
  refine inv_anti₀ (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty) ?_
  exact (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun j _ =>
    exp_le_one_iff.mpr (sub_nonpos.mpr (hk j))).trans_eq (by simp)

/-- At a tie all the optimal basins carry positive mass on one event
of arbitrarily high probability. The positive floor can depend on
the desired confidence. -/
theorem survives_all (h : ProfileBounds P l F s n) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ᶠ t in l, P.real {ω | ∃ i, Optimal s i ∧ posterior (F t ω) i < r} ≤ ε := by
  classical
  obtain ⟨C, hC, hc⟩ := h.compare _ hε
  refine ⟨(Fintype.card I : ℝ)⁻¹ / C, by positivity, ?_⟩
  filter_upwards [hc, h.horizon.eventually (eventually_all.mpr
    fun i : {i // Optimal s i} => lower i.2)] with t ht hn
  refine (measureReal_mono ?_).trans ht
  rintro ω ⟨i, hi, hlt⟩ hgood
  have he := (hgood 0 (fun j => if j = i then 1 else 0)
    (fun j => by split <;> simp)).2
  simp only [add_zero, ProbDist.expect, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at he
  rw [lt_div_iff₀ hC, mul_comm] at hlt
  exact hlt.not_ge ((hn ⟨i, hi⟩).trans he)

/-- With fixed nonnegative costs, exactly the costs on the optimal
stratum matter. This includes complete profile ties. -/
theorem zero_iff [l.NeBot] (h : ProfileBounds P l F s n) {g : I → ℝ} (hg : ∀ i, 0 ≤ g i) :
    TendstoInMeasure P (fun t ω => (posterior (F t ω)).expect g) l (fun _ => 0) ↔
      ∀ i, Optimal s i → g i = 0 := by
  have he := h.expect_zero_iff 0 (fun _ => g) (fun _ => hg)
  simp only [Pi.zero_apply, add_zero] at he
  rw [he]
  constructor
  · intro ht i hi
    have hle : (Fintype.card I : ℝ)⁻¹ * g i ≤ 0 := by
      refine ge_of_tendsto ht ?_
      filter_upwards [h.horizon.eventually (lower hi)] with t hp
      exact (mul_le_mul_of_nonneg_right hp (hg i)).trans
        (Finset.single_le_sum (f := fun j => posterior (fun k => (s k).score (n t)) j * g j)
          (fun j _ => mul_nonneg ((posterior _).nonneg _) (hg j)) (Finset.mem_univ i))
    exact le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity)) (hg i)
  · intro hz
    have ha (i : I) : Tendsto (fun t => posterior (fun j => (s j).score (n t)) i * g i)
        l (𝓝 0) := by
      by_cases hi : Optimal s i
      · simp [hz i hi]
      obtain ⟨j, hj⟩ := not_forall.mp hi
      simpa only [zero_mul] using (posterior_tendsto_zero
        (F := fun t j => (s j).score (n t)) (i := j) (j := i)
        ((not_not.mp hj).gap.comp h.horizon)).mul_const (g i)
    simpa only [Finset.sum_const_zero, ProbDist.expect] using
      tendsto_finsetSum Finset.univ (fun i _ => ha i)

/-- Any scalar observable shared by the surviving basins is consistently
estimated, without a limiting distribution for their relative weights. -/
theorem average [l.NeBot] (h : ProfileBounds P l F s n) {u : I → ℝ} {y : ℝ}
    (hu : ∀ i, Optimal s i → u i = y) :
    TendstoInMeasure P (fun t ω => (posterior (F t ω)).expect u) l (fun _ => y) := by
  have ht := (h.zero_iff (fun i => abs_nonneg (u i - y))).mpr fun i hi => by simp [hu i hi]
  have bound (p : ProbDist I ℝ) : |p.expect u - y| ≤ |p.expect (fun i => |u i - y|)| := by
    have he : p.expect u - y = p.expect (fun i => u i - y) := by
      rw [p.expect_sub, p.expect_const]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
    exact Finset.sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (p.nonneg i)]
  rw [tendstoInMeasure_iff_measureReal_norm] at ht ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht ε hε)
    (fun _ => measureReal_nonneg) (fun t => measureReal_mono ?_)
  intro ω hω
  simp only [mem_ofPred_eq, Real.norm_eq_abs, sub_zero] at hω ⊢
  exact hω.trans (bound _)

/-- Precisely the strict winners concentrate along this path. -/
theorem concentration_iff [l.NeBot] (h : ProfileBounds P l F s n) (i : I) :
    TendstoInMeasure P (fun t ω => posterior (F t ω) i) l (fun _ => 1) ↔
      ∀ j, j ≠ i → (s i).Ahead (s j) := by
  classical
  let g (j : I) : ℝ := 1 - if j = i then 1 else 0
  have he (p : ProbDist I ℝ) : p.expect g = 1 - p i := by
    unfold g
    rw [p.expect_sub, p.expect_const]
    simp [ProbDist.expect, mul_ite]
  have hs := h.zero_iff (g := g) (fun j => by unfold g; split <;> simp)
  simp only [he, tendstoInMeasure_iff_measureReal_norm, sub_zero, Real.norm_eq_abs,
    abs_sub_comm (1 : ℝ)] at hs
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [Real.norm_eq_abs]
  rw [hs]
  constructor
  · intro ht
    obtain ⟨k, hk⟩ := exists_optimal s
    have hki : k = i := by by_contra hn; simpa [g, hn] using ht k hk
    subst k
    intro j hj
    rcases hk.eq_or_ahead j with h' | h'
    · have hj' : Optimal s j := fun k' => by rw [← h']; exact hk k'
      simpa [g, hj] using ht j hj'
    · exact h'
  · intro ht j hj
    by_cases heq : j = i
    · simp [heq, g]
    exact (hj i (ht j heq)).elim

end ProfileBounds

end Bounds

variable {E : (I → ℝ) → ℕ × Ω → I → ℝ} {A : ℕ × Ω → ℝ}

/-- Fixed log prior odds do not affect the local expansion. -/
theorem Expansion.prior {G : ℕ × Ω → I → ℝ} (h : Expansion P G s A) (w : I → ℝ) :
    Expansion P (fun x => G x + w) s A := by
  intro i ε hε
  obtain ⟨C, he⟩ := h i ε hε
  refine ⟨C + |w i|, ?_⟩
  filter_upwards [he] with k hk
  refine (measureReal_mono ?_).trans hk
  intro ω hω
  simp only [mem_ofPred_eq, Pi.add_apply] at hω ⊢
  rw [show G (k, ω) i + w i - A (k, ω) - (s i).score k =
      G (k, ω) i - A (k, ω) - (s i).score k + w i by ring] at hω
  exact lt_of_add_lt_add_right (hω.trans_le (abs_add_le _ _))

theorem OffsetLaw.prior (law : OffsetLaw P E β) (w : I → ℝ) :
    OffsetLaw P (fun δ x => E δ x + w) β := by
  filter_upwards [law] with x hx δ hd i
  rw [Pi.add_apply, Pi.add_apply, hx δ hd]
  ring

/-- The deterministic offset may track any local profile to order one
on the extensive scale. The index and prior shifts may vary freely. -/
theorem OffsetLaw.path_bounds [Fintype I] [Nonempty I] (law : OffsetLaw P E β)
    (h : Expansion P (E 0) s A) (hn : Tendsto n l atTop)
    {δ : T → I → ℝ} (hδ : ∀ᶠ t in l, ∀ i, 0 ≤ δ t i) {v : I → Profile}
    (hv : ∃ b : ℝ, ∀ᶠ t in l, ∀ i, |(n t : ℝ) * δ t i - (v i).score (n t)| ≤ b) :
    ProfileBounds P l (fun t ω => E (δ t) (n t, ω)) (fun i => (s i).shift β (v i)) n := by
  refine ⟨hn, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Tight.uniform h (half_pos hε)
  obtain ⟨b, hb⟩ := hv
  refine ⟨exp (2 * (M + |β| * b)), exp_pos _, ?_⟩
  filter_upwards [hδ, hb, hn.eventually hM,
    hn.eventually (eventually_inProbability.mp law _ (half_pos hε))] with t hd ht hm he
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hm he).trans_eq (add_halves ε)))
  intro ω hω
  simp only [mem_union, mem_ofPred_eq] at hω ⊢
  by_contra! H
  apply hω
  refine posterior_bounds fun i j => ?_
  let R (k : I) := E (δ t) (n t, ω) k - A (n t, ω) - ((s k).shift β (v k)).score (n t)
  have hr (k : I) : |R k| ≤ M + |β| * b := by
    have heq : R k = E 0 (n t, ω) k - A (n t, ω) - (s k).score (n t) +
        β * ((n t : ℝ) * δ t k - (v k).score (n t)) := by
      unfold R
      rw [H.2 (δ t) hd k]
      simp only [Profile.score, Profile.shift]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add (H.1 k) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ht k) (abs_nonneg _)
  rw [two_mul]
  exact (show _ = |R i - R j| from congrArg abs (by unfold R; ring)).le.trans
    ((abs_sub _ _).trans (add_le_add (hr i) (hr j)))

namespace SampleSize

/-- Loss offsets fixed as the sample size varies. -/
def offsets (c u : I → ℝ) (t : ℝ) (i : I) := c i + u i / t

/-- Effective profile at the stage with `n/t = a log n + b log log n + O(1)`. -/
def stage (s : I → Profile) (β : ℝ) (c u : I → ℝ) (a b : ℝ) (i : I) : Profile :=
  (s i).shift β ⟨c i, a * u i, -(b * u i)⟩

variable {c u : I → ℝ} {a b a' b' : ℝ}

/-- Horizons are ordered first by the log coefficient, then by the
log-log coefficient, then by the position within the order-one window. -/
theorem index_lt {x x' : ℝ} (h : 0 < a ∨ a = 0 ∧ 0 < b)
    (h' : 0 < a' ∨ a' = 0 ∧ 0 < b')
    (he : a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ x < x')) :
    ∀ᶠ t in atTop, index a b x t < index a' b' x' t := by
  have hr := (rounded h' x').sub (rounded h x)
  have H (ht : Tendsto (fun t => center a' b' t - center a b t) atTop atTop) :
      ∀ᶠ t in atTop, index a b x t < index a' b' x' t := by
    filter_upwards [(ht.atTop_add hr).eventually_gt_atTop 0, eventually_gt_atTop 0]
      with t ht' hpos
    have hm : (index a b x t : ℝ) / t < index a' b' x' t / t := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp hm
  rcases he with ha | ⟨rfl, hb | ⟨rfl, hx⟩⟩
  · apply H
    exact Profile.gap_of_linear tendsto_log_atTop
      (by simpa only [← sub_div] using (center_div a' b').sub (center_div a b)) (sub_pos.mpr ha)
  · apply H
    refine ((tendsto_log_atTop.comp tendsto_log_atTop).const_mul_atTop (sub_pos.mpr hb)).congr
      fun t => ?_
    unfold center
    simp only [Function.comp_apply]
    ring
  · filter_upwards [hr.eventually (lt_mem_nhds (sub_pos.mpr hx)), eventually_gt_atTop 0]
      with t ht hpos
    have hm : (index a b x t : ℝ) / t < index a b x' t / t := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp hm

variable [Fintype I] [Nonempty I]

/-- For each admissible stage the whole posterior, including a tied
optimal stratum, is comparable to the effective deterministic profile. -/
theorem bounds (law : OffsetLaw P E β) (h : Expansion P (E 0) s A)
    (hc : ∀ i, 0 ≤ c i) (hu : ∀ i, 0 ≤ u i)
    (ha : 0 < a ∨ a = 0 ∧ 0 < b) (x : ℝ) :
    ProfileBounds P atTop (fun t ω => E (offsets c u t) (index a b x t, ω))
      (stage s β c u a b) (index a b x) := by
  refine law.path_bounds h (index_top ha x) ?_ (v := fun i => ⟨c i, a * u i, -(b * u i)⟩) ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht i
    exact add_nonneg (hc i) (div_nonneg (hu i) ht.le)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  refine ⟨(|x| + 1) * u k, ?_⟩
  filter_upwards [(inversion ha x).abs.eventually (gt_mem_nhds
    (show |x| < |x| + 1 by linarith))] with t ht i
  have he := mul_le_mul ht.le (hk i (Finset.mem_univ i)) (hu i) (by positivity)
  rw [← abs_of_nonneg (hu i), ← abs_mul] at he
  refine le_trans (le_of_eq (congrArg abs ?_)) he
  simp only [offsets, Profile.score]
  ring

end SampleSize

/-- A confidence allocation for finitely many events, including an
empty family. Independence and measurability are unnecessary. -/
theorem finite_budget {J : Type*} [Finite J] (P : Measure Ω) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ U : J → Set Ω, (∀ j, P.real (U j) ≤ δ) → P.real (⋃ j, U j) ≤ ε := by
  let := Fintype.ofFinite J
  let δ := ε / ((Fintype.card J : ℝ) + 1)
  refine ⟨δ, by unfold δ; positivity, fun U ht => ?_⟩
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (g := fun _ => δ) fun j _ => ht j).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  unfold δ
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-- A finite family may be inspected on one data stream. The union
uses outer measure, so no measurability of an event selector is needed. -/
theorem simultaneous_iff {J : Type*} [Finite J] (f : J → T → Ω → ℝ) (y : J → ℝ) :
    (∀ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ t in l,
      P.real {ω | ∃ j, η ≤ |f j t ω - y j|} ≤ ε) ↔
      ∀ j, TendstoInMeasure P (f j) l (fun _ => y j) := by
  simp only [tendstoInMeasure_iff_measureReal_norm, Real.norm_eq_abs]
  constructor
  · intro hs j η hη
    refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
      h.trans_le measureReal_nonneg, fun ε hε => ?_⟩
    filter_upwards [hs _ hη _ (half_pos hε)] with t ht
    refine (measureReal_mono ?_).trans_lt (ht.trans_lt (half_lt_self hε))
    exact fun _ h => ⟨j, h⟩
  · intro hs η hη ε hε
    obtain ⟨δ, hd, hsum⟩ := finite_budget (J := J) P hε
    filter_upwards [eventually_all.mpr fun j =>
      (hs j η hη).eventually (gt_mem_nhds hd)] with t ht
    rw [ofPred_exists]
    exact hsum _ (fun j => (ht j).le)

/-- A simultaneous positive floor for all the requested observables. -/
theorem simultaneous_floor {J : Type*} [Finite J] (f : J → T → Ω → ℝ)
    (h : ∀ j, ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ t in l, P.real {ω | f j t ω < r} ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ᶠ t in l, P.real {ω | ∃ j, f j t ω < r} ≤ ε := by
  obtain ⟨δ, hd, hsum⟩ := finite_budget (J := J) P hε
  choose r hr he using fun j => h j δ hd
  have hh : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ j, x < r j :=
    eventually_all.mpr fun j => (gt_mem_nhds (hr j) : ∀ᶠ x in 𝓝 (0 : ℝ), x < r j).filter_mono
      nhdsWithin_le_nhds
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨b, hb, hle⟩ := (hp.and hh).exists
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_all.mpr he] with t ht
  rw [ofPred_exists]
  refine hsum _ (fun j => (measureReal_mono ?_).trans (ht j))
  exact fun ω hω => lt_trans (show f j t ω < b from hω) (hle j)

namespace SampleSize

variable {c u : I → ℝ}

section Grid

variable [Fintype I] [Nonempty I] {J : Type*} [Finite J] {a b : J → ℝ}

/-- Which scalar decisions can be followed with small *posterior*
absolute error at all the specified horizons simultaneously?
Exactly those shared at each horizon by every optimal basin. -/
theorem stages_iff (law : OffsetLaw P E β) (h : Expansion P (E 0) s A)
    (hc : ∀ i, 0 ≤ c i) (hu : ∀ i, 0 ≤ u i)
    (ha : ∀ j, 0 < a j ∨ a j = 0 ∧ 0 < b j) (x : J → ℝ) (g : J → I → ℝ) (y : J → ℝ) :
    (∀ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
      P.real {ω | ∃ j, η ≤
        (posterior (E (offsets c u t) (index (a j) (b j) (x j) t, ω))).expect
          (fun i => |g j i - y j|)} ≤ ε) ↔
      ∀ j i, Optimal (stage s β c u (a j) (b j)) i → g j i = y j := by
  let f (j : J) (t : ℝ) (ω : Ω) :=
    (posterior (E (offsets c u t) (index (a j) (b j) (x j) t, ω))).expect
        (fun i => |g j i - y j|)
  have hf (j t ω) : 0 ≤ f j t ω :=
    ProfileBounds.nonneg _ _ fun _ => abs_nonneg _
  have he := simultaneous_iff (P := P) (l := atTop) f (fun _ => 0)
  simp only [sub_zero, abs_of_nonneg (hf _ _ _)] at he
  rw [he]
  refine forall_congr' fun j => ?_
  simpa only [f, abs_eq_zero, sub_eq_zero] using
    (bounds law h hc hu (ha j) (x j)).zero_iff (fun i => abs_nonneg (g j i - y j))

/-- Several observations of the posterior mean. Different observables
can be read at different horizons, including at a transition. -/
theorem stages (law : OffsetLaw P E β) (h : Expansion P (E 0) s A)
    (hc : ∀ i, 0 ≤ c i) (hu : ∀ i, 0 ≤ u i)
    (ha : ∀ j, 0 < a j ∨ a j = 0 ∧ 0 < b j) (x : J → ℝ) {g : J → I → ℝ} {y : J → ℝ}
    (hg : ∀ j i, Optimal (stage s β c u (a j) (b j)) i → g j i = y j)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ t in atTop, P.real {ω | ∃ j, η ≤
      |(posterior (E (offsets c u t) (index (a j) (b j) (x j) t, ω))).expect (g j) - y j|} ≤ ε :=
  (simultaneous_iff (P := P) (l := atTop)
    (fun j t ω => (posterior
      (E (offsets c u t) (index (a j) (b j) (x j) t, ω))).expect (g j)) y).mpr
        (fun j => (bounds law h hc hu (ha j) (x j)).average (hg j)) η hη ε hε

end Grid

/-- On an increasing log-scale path, the effective minimizer can
only move to smaller loss slopes, even with multiplicity ties. -/
theorem slope_antitone {i j : I} {a b a' b' : ℝ} (hβ : 0 < β) (ha : a < a')
    (hi : Optimal (stage s β c u a b) i) (hj : Optimal (stage s β c u a' b') j) :
    u j ≤ u i := by
  have le (a b : ℝ) (k m : I) (hk : Optimal (stage s β c u a b) k) :
      (s k).linear + β * c k ≤ (s m).linear + β * c m ∧
      ((s k).linear + β * c k = (s m).linear + β * c m →
        (s k).logCoeff + β * (a * u k) ≤ (s m).logCoeff + β * (a * u m)) :=
    ⟨le_of_not_gt fun h => hk m (.inl h),
      fun he => le_of_not_gt fun h => hk m (.inr ⟨he.symm, .inl h⟩)⟩
  have h₁ := le _ _ _ j hi
  have h₂ := le _ _ _ i hj
  have he := h₁.1.antisymm h₂.1
  by_contra! h
  linarith [h₁.2 he, h₂.2 he.symm, mul_pos hβ (mul_pos (sub_pos.mpr ha) (sub_pos.mpr h))]

/-- Give the simpler model a larger excess loss. The quadratic choice
makes every distinct log coefficient a strict vertex of the envelope. -/
def slope (s : I → Profile) (H : ℝ) (i : I) := (H - (s i).logCoeff) ^ 2

/-- Sample-size coefficient exposing vertex `i` of the designed family. -/
def scale (s : I → Profile) (β H : ℝ) (i : I) :=
  1 / (2 * β * (H - (s i).logCoeff))

variable {H : ℝ}

theorem scale_pos (hβ : 0 < β) (hH : ∀ i, (s i).logCoeff < H) (i : I) :
    0 < scale s β H i :=
  one_div_pos.mpr (mul_pos (by positivity) (sub_pos.mpr (hH i)))

theorem scale_lt (hβ : 0 < β) (hH : ∀ i, (s i).logCoeff < H)
    {i j : I} (hij : (s i).logCoeff < (s j).logCoeff) :
    scale s β H i < scale s β H j :=
  one_div_lt_one_div_of_lt (mul_pos (by positivity) (sub_pos.mpr (hH j)))
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hij H) (by positivity))

/-- Inverse design. After clearing the positive denominator the margin
is exactly the squared difference of learning coefficients. -/
theorem design (hβ : 0 < β) (hH : ∀ i, (s i).logCoeff < H)
    (hl : ∀ i j, (s i).linear = (s j).linear)
    (hd : Function.Injective (fun i => (s i).logCoeff)) (c b : ℝ) (i j : I) (hji : j ≠ i) :
    (stage s β (fun _ => c) (slope s H) (scale s β H i) b i).Ahead
      (stage s β (fun _ => c) (slope s H) (scale s β H i) b j) := by
  refine .inr ⟨congrArg (· + β * c) (hl i j), .inl ?_⟩
  simp only [stage, Profile.shift, scale, slope]
  have hp := sub_pos.mpr (hH i)
  have hn := sub_ne_zero.mpr (mt (@hd j i) hji)
  field_simp
  nlinarith [sq_pos_of_ne_zero hn]

/-- Coefficient of the log-scale crossover. The formula is well
defined even when the two vertices are not adjacent. -/
def crossing (s : I → Profile) (β H : ℝ) (i j : I) :=
  1 / (β * ((H - (s i).logCoeff) + (H - (s j).logCoeff)))

theorem scale_crossing (hβ : 0 < β) (hH : ∀ i, (s i).logCoeff < H)
    {i j : I} (hij : (s i).logCoeff < (s j).logCoeff) :
    scale s β H i < crossing s β H i j ∧ crossing s β H i j < scale s β H j := by
  have hi := sub_pos.mpr (hH i)
  have hj := sub_pos.mpr (hH j)
  unfold scale crossing
  constructor <;> apply one_div_lt_one_div_of_lt (by positivity) <;>
    linarith [mul_pos hβ (sub_pos.mpr hij)]

/-- At the pairwise crossover every third vertex lies above or below
the common log score according as it lies outside or inside the interval. -/
theorem crossing_gap (hβ : 0 < β) (hH : ∀ i, (s i).logCoeff < H)
    (c b : ℝ) (i j k : I) :
    let S := stage s β (fun _ => c) (slope s H) (crossing s β H i j) b
    (S k).logCoeff - (S i).logCoeff =
      ((s k).logCoeff - (s i).logCoeff) * ((s k).logCoeff - (s j).logCoeff) /
        ((H - (s i).logCoeff) + (H - (s j).logCoeff)) := by
  have hp := add_pos (sub_pos.mpr (hH i)) (sub_pos.mpr (hH j))
  simp only [stage, Profile.shift, crossing, slope]
  field_simp
  ring

/-- The entire transition at an adjacent pair in the designed family,
including the multiplicity correction. Negative and positive displacements
on the log-log scale pick opposite winners. At the exact threshold both
survive and every other basin disappears. -/
theorem edge (hβ : 0 < β) (hH : ∀ i, (s i).logCoeff < H)
    (hl : ∀ i j, (s i).linear = (s j).linear)
    (hd : Function.Injective (fun i => (s i).logCoeff))
    {i j : I} (hij : (s i).logCoeff < (s j).logCoeff)
    (hadj : ∀ k, (s k).logCoeff ≤ (s i).logCoeff ∨ (s j).logCoeff ≤ (s k).logCoeff)
    (c b : ℝ) (k : I) :
    let u := slope s H
    let b₀ := ((s i).logLogCoeff - (s j).logLogCoeff) / (β * (u i - u j))
    Optimal (stage s β (fun _ => c) u (crossing s β H i j) b) k ↔
      k = i ∧ b ≤ b₀ ∨ k = j ∧ b₀ ≤ b := by
  let u := slope s H
  let b₀ := ((s i).logLogCoeff - (s j).logLogCoeff) / (β * (u i - u j))
  let S := stage s β (fun _ => c) u (crossing s β H i j) b
  have hlin (r t : I) : (S r).linear = (S t).linear :=
    congrArg (· + β * c) (hl r t)
  have hlog : (S j).logCoeff = (S i).logCoeff := by
    apply sub_eq_zero.mp
    simpa [S, u] using crossing_gap hβ hH c b i j j
  have hhigh (r : I) (hri : r ≠ i) (hrj : r ≠ j) : (S i).logCoeff < (S r).logCoeff := by
    apply sub_pos.mp
    rw [show (S r).logCoeff - (S i).logCoeff = _ from crossing_gap hβ hH c b i j r]
    refine div_pos ?_ (add_pos (sub_pos.mpr (hH i)) (sub_pos.mpr (hH j)))
    rcases hadj r with hr | hr
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (lt_of_le_of_ne hr (mt (@hd r i) hri))) (sub_neg.mpr (hr.trans_lt hij))
    · exact mul_pos (sub_pos.mpr (hij.trans_le hr))
        (sub_pos.mpr (lt_of_le_of_ne hr (mt (@hd j r) (Ne.symm hrj))))
  have hden : 0 < β * (u i - u j) := by
    apply mul_pos hβ
    unfold u slope
    nlinarith [mul_pos (sub_pos.mpr hij) (sub_pos.mpr (hH j)), sq_pos_of_ne_zero
      (sub_ne_zero.mpr hij.ne)]
  have he : (S i).logLogCoeff - (S j).logLogCoeff =
      ((s i).logLogCoeff - (s j).logLogCoeff) - b * (β * (u i - u j)) := by
    simp only [S, stage, Profile.shift]
    ring
  have hi : (S j).Ahead (S i) ↔ b₀ < b := by
    simp only [Profile.Ahead, hlin j i, hlog, lt_self_iff_false, true_and, false_or,
      b₀, div_lt_iff₀ hden]
    constructor <;> intro h <;> linarith
  have hj : (S i).Ahead (S j) ↔ b < b₀ := by
    simp only [Profile.Ahead, hlin j i, hlog, lt_self_iff_false, true_and, false_or,
      b₀, lt_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  have hnot (r t : I) (ht : (S t).logCoeff < (S r).logCoeff) : ¬ (S r).Ahead (S t) := by
    simp [Profile.Ahead, hlin r t, ht.not_gt, ht.ne']
  change Optimal S k ↔ k = i ∧ b ≤ b₀ ∨ k = j ∧ b₀ ≤ b
  constructor
  · intro hk
    by_cases hki : k = i
    · subst k
      exact .inl ⟨rfl, le_of_not_gt fun hb => hk j (hi.mpr hb)⟩
    by_cases hkj : k = j
    · subst k
      exact .inr ⟨rfl, le_of_not_gt fun hb => hk i (hj.mpr hb)⟩
    exact (hk i (.inr ⟨hlin i k, .inl (hhigh k hki hkj)⟩)).elim
  · rintro (⟨rfl, hb⟩ | ⟨rfl, hb⟩) r
    · by_cases hr : r = k
      · subst r; exact (S k).not_ahead_self
      by_cases hr' : r = j
      · subst r; exact fun h => hb.not_gt (hi.mp h)
      exact hnot _ _ (hhigh r hr hr')
    · by_cases hr : r = k
      · subst r; exact (S k).not_ahead_self
      by_cases hr' : r = i
      · subst r; exact fun h => hb.not_gt (hj.mp h)
      exact hnot _ _ (hlog.trans_lt (hhigh r hr' hr))

end SampleSize

/-! ## Optimizing under unresolved competition -/

namespace ProfileBounds

variable {D : Type*} [Nonempty D] [Fintype I] [Nonempty I]
  {F : T → Ω → I → ℝ} {L : I → D → ℝ} {R : I → T → Ω → ℝ}

/-- Minimum achievable risk, with a within-basin residual cost. An
infimum avoids any regularity or compactness assumption on the actions. -/
def risk (F : T → Ω → I → ℝ) (L : I → D → ℝ) (R : I → T → Ω → ℝ)
    (t : T) (ω : Ω) : ℝ :=
  ⨅ a, (posterior (F t ω)).expect (fun i => L i a + R i t ω)

omit [MeasurableSpace Ω] in
private theorem risk_bounds (hL : ∀ i a, 0 ≤ L i a) (hR : ∀ i t ω, 0 ≤ R i t ω)
    (F : T → Ω → I → ℝ) (t : T) (ω : Ω) :
    0 ≤ risk F L R t ω ∧ ∀ a, risk F L R t ω ≤
      (posterior (F t ω)).expect (fun i => L i a + R i t ω) := by
  have hp (a) := nonneg (F t ω) _ (fun i => add_nonneg (hL i a) (hR i t ω))
  exact ⟨le_ciInf hp, fun a => ciInf_le ⟨0, forall_mem_range.mpr hp⟩ a⟩

/-- If every action incurs a loss of at least δ in some surviving
basin, even the optimal posterior risk stays above a positive floor
with arbitrarily high confidence. This covers data-dependent actions. -/
theorem irreducible (h : ProfileBounds P l F s n)
    (hL : ∀ i a, 0 ≤ L i a) (hR : ∀ i t ω, 0 ≤ R i t ω)
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ a, ∃ i, Optimal s i ∧ δ ≤ L i a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b > (0 : ℝ), ∀ᶠ t in l, P.real {ω | risk F L R t ω < b} ≤ ε := by
  obtain ⟨r, hr, he⟩ := h.survives_all hε
  refine ⟨r * δ, mul_pos hr hδ, ?_⟩
  filter_upwards [he] with t ht
  refine (measureReal_mono ?_).trans ht
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra! hmiss
  refine hω.not_ge (le_ciInf fun a => ?_)
  obtain ⟨i, hi, ha⟩ := hs a
  refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
    posterior (F t ω) k * (L k a + R k t ω))
    (fun k _ => mul_nonneg ((posterior _).nonneg k) (add_nonneg (hL k a) (hR k t ω)))
    (Finset.mem_univ i))
  exact mul_le_mul (hmiss i hi) (ha.trans (le_add_of_nonneg_right (hR i t ω))) hδ.le
    ((posterior _).nonneg _)

/-- With vanishing within-basin costs, the Bayes risk tends to zero
exactly when the optimal stratum admits common arbitrarily good actions.
This includes infinite action spaces with no minimizer. -/
theorem risk_zero_iff [l.NeBot] (h : ProfileBounds P l F s n)
    (hL : ∀ i a, 0 ≤ L i a) (hR : ∀ i t ω, 0 ≤ R i t ω)
    (ht : ∀ i, TendstoInMeasure P (R i) l (fun _ => 0)) :
    TendstoInMeasure P (risk F L R) l (fun _ => 0) ↔
      ∀ δ > (0 : ℝ), ∃ a, ∀ i, Optimal s i → L i a < δ := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (risk_bounds hL hR F _ _).1]
  constructor
  · intro hr δ hd
    by_contra! he
    obtain ⟨b, hb, hf⟩ := h.irreducible hL hR hd he (by norm_num : (0 : ℝ) < 1/3)
    obtain ⟨t, h₁, h₂⟩ := (hf.and ((hr b hb).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1/3 by norm_num)))).exists
    have hu := (measureReal_union_le _ _).trans (add_le_add h₁ h₂.le)
    have heq : {ω | risk F L R t ω < b} ∪ {ω | b ≤ risk F L R t ω} = univ :=
      eq_univ_of_forall fun ω => lt_or_ge (risk F L R t ω) b
    rw [heq, probReal_univ] at hu
    norm_num at hu
  · intro ha η hη
    let δ := η / 3
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨a, hgood⟩ := ha δ hd
    let g i := max (L i a - δ) 0
    have hz := (h.zero_iff (g := g) (fun _ => le_max_right _ _)).mpr fun i hi =>
      max_eq_right (sub_nonpos.mpr (hgood i hi).le)
    rw [tendstoInMeasure_iff_measureReal_norm] at hz
    simp only [sub_zero, Real.norm_eq_abs] at hz
    refine tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun _ =>
      he.trans_le measureReal_nonneg, fun ε hε => ?_⟩
    have hj := (simultaneous_iff (P := P) (l := l) R (fun _ => 0)).mpr ht
      δ hd (ε / 2) (half_pos hε)
    simp only [sub_zero] at hj
    filter_upwards [hj, (hz δ hd).eventually (gt_mem_nhds (half_pos hε))] with t ht' hz'
    refine (measureReal_mono ?_).trans_lt ((measureReal_union_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt ht' hz').trans_eq (add_halves ε)))
    intro ω hω
    simp only [mem_union, mem_ofPred_eq] at hω ⊢
    by_contra! hm
    let p := posterior (F t ω)
    have hle : risk F L R t ω ≤ p.expect (fun i => g i + 2 * δ) := by
      refine ((risk_bounds hL hR F t ω).2 a).trans (p.expect_mono fun i => ?_)
      have hx : L i a - δ ≤ g i := le_max_left _ _
      linarith [(le_abs_self _).trans_lt (hm.1 i)]
    rw [p.expect_add, p.expect_const] at hle
    have hy : p.expect g < δ := (le_abs_self _).trans_lt hm.2
    unfold δ at *
    linarith

/-- Failure of consistency is a high-probability lower bound on risk.
Oscillating paths with only an occasional positive error are excluded. -/
theorem floor_of_not_zero [l.NeBot] (h : ProfileBounds P l F s n)
    (hL : ∀ i a, 0 ≤ L i a) (hR : ∀ i t ω, 0 ≤ R i t ω)
    (ht : ∀ i, TendstoInMeasure P (R i) l (fun _ => 0))
    (hn : ¬TendstoInMeasure P (risk F L R) l (fun _ => 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > (0 : ℝ), ∀ᶠ t in l, P.real {ω | risk F L R t ω < b} ≤ ε := by
  rw [h.risk_zero_iff hL hR ht] at hn
  push Not at hn
  obtain ⟨δ, hd, hs⟩ := hn
  exact h.irreducible hL hR hd hs hε

omit [Nonempty I] in
/-- Exact regret of using an arbitrary scalar action in place of
the posterior mean, for any additive within-basin costs. -/
theorem square_regret (p : ProbDist I ℝ) (z v : I → ℝ) (x : ℝ) :
    p.expect (fun i => (x - z i) ^ 2 + v i) =
      p.expect (fun i => (p.expect z - z i) ^ 2 + v i) + (x - p.expect z) ^ 2 := by
  have he (a : ℝ) :
      p.expect (fun i => (a - z i) ^ 2 + v i) =
        a ^ 2 - 2 * a * p.expect z + p.expect (fun i => z i ^ 2) + p.expect v := by
    simp_rw [sub_sq]
    rw [p.expect_add, p.expect_add, p.expect_sub, p.expect_const, p.expect_const_mul]
  rw [he, he]
  ring

omit [MeasurableSpace Ω] in
theorem square_risk (F : T → Ω → I → ℝ) (z : I → ℝ) (R : I → T → Ω → ℝ) (t : T) (ω : Ω) :
    let p := posterior (F t ω)
    risk F (fun i x => (x - z i) ^ 2) R t ω =
      p.expect (fun i => (p.expect z - z i) ^ 2 + R i t ω) := by
  let p := posterior (F t ω)
  have he (x : ℝ) := square_regret p z (fun i => R i t ω) x
  have hb (x : ℝ) := (le_add_of_nonneg_right (sq_nonneg (x - p.expect z))).trans_eq (he x).symm
  exact le_antisymm (ciInf_le ⟨_, forall_mem_range.mpr hb⟩ (p.expect z)) (le_ciInf hb)

/-- In particular, disagreement on a scalar target gives a strictly
positive irreducible squared loss. -/
theorem square_zero_iff [l.NeBot] (h : ProfileBounds P l F s n)
    (z : I → ℝ) (hR : ∀ i t ω, 0 ≤ R i t ω)
    (ht : ∀ i, TendstoInMeasure P (R i) l (fun _ => 0)) :
    TendstoInMeasure P (risk F (fun i x => (x - z i) ^ 2) R) l (fun _ => 0) ↔
      ∀ i j, Optimal s i → Optimal s j → z i = z j := by
  rw [h.risk_zero_iff (fun _ _ => sq_nonneg _) hR ht]
  constructor
  · intro he i j hi hj
    by_contra hn
    obtain ⟨x, hx⟩ := he _ (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (by norm_num : (0 : ℝ) < 4))
    nlinarith [hx i hi, hx j hj, sq_nonneg (2 * x - z i - z j)]
  · intro hz δ hd
    obtain ⟨j, hj⟩ := exists_optimal s
    exact ⟨z j, fun i hi => by simpa [hz j i hj hi] using hd⟩

end ProfileBounds

end Rati.SLT.Phase
