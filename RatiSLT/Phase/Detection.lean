/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Panels
import RatiSLT.Phase.Margins

/-!
# Detecting signals of unknown random strength

Each panel is sampled from one unobserved training environment. Its
gate can have large fluctuations, and need not have a deterministic
rate or even converge. An exact test against the background uses a
deterministic threshold extracted from a lower quantile of the gate.
The test works more generally for signal directions separable by a
linear statistic through the background law.

When a new symbol distinguishes the signal from the background, count
successes. Otherwise a fluctuation of the background must be overcome.
The resulting conditions involve N G and N G² in probability.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel

open Filter Topology MeasureTheory Set Real Rati.Learning

variable {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype Y] {N : ℕ → ℕ}

/-- A deterministic divergent lower bound with high probability. -/
theorem lower_quantile {u : ℕ × Ω → ℝ} (h : Tendsto u (inProbability P) atTop) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ᶠ x in inProbability P, r x.1 ≤ u x := by
  classical
  let B (n k : ℕ) := P.real {ω | ¬ (k : ℝ) ≤ u (n, ω)} ≤ 1 / (k + 1)
  have hb (k : ℕ) : ∀ᶠ n in atTop, B n k :=
    eventually_inProbability.mp (h.eventually_ge_atTop k) _ (by positivity)
  let a n := Nat.findGreatest (B n) n
  have ha : Tendsto a atTop atTop := tendsto_atTop.mpr fun k => by
    filter_upwards [eventually_ge_atTop k,hb k] with n hn hn'
    exact Nat.le_findGreatest hn hn'
  refine ⟨_,tendsto_natCast_atTop_iff.mpr ha,eventually_inProbability.mpr fun ε hε => ?_⟩
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ha
  filter_upwards [hb 0,he.eventually_le_const hε] with n hn hu
  exact (show B n (a n) from Nat.findGreatest_spec (Nat.zero_le n) hn).trans hu

/-- A test with both error probabilities tending to zero witnesses
separation of the two *averaged* laws. -/
theorem separates_of_test (D E : ℕ → Source P Y) (A : ∀ n, (Fin (N n) → Y) → Prop)
    (hd : Tendsto (fun n => (observations D N n).chance (A n)) atTop (𝓝 0))
    (he : Tendsto (fun n => (observations E N n).chance (fun w => ¬ A n w)) atTop (𝓝 0)) :
    Separates D E N := by
  classical
  have ht := hd.add he
  rw [add_zero] at ht
  have hs := squeeze_zero (fun n => sub_nonneg.mpr
      (tvDist_le_one (observations D N n) (observations E N n))) (fun n => ?_) ht
  · simpa [Separates] using (tendsto_const_nhds (x := (1 : ℝ))).sub hs
  rw [← one_mul (1 - tvDist _ _)]
  exact two_point_loss _ _ (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
    fun w => by by_cases h : A n w <;> simp [h]

/-- Conditional Chebyshev with an unobserved, sample-dependent margin.
Only the decision rule A needs to be visible to the reader. -/
theorem test_error (D : ℕ → Source P Y) (hN : ∀ᶠ n in atTop, 0 < N n)
    (A : ∀ n, (Fin (N n) → Y) → Prop) (f : Y → ℝ) (r : ℕ × Ω → ℝ)
    (he : ∀ᶠ x in inProbability P, 0 < r x ∧ ∀ w, A x.1 w →
      r x ≤ |ProbDist.sampleAverage f w - ((D x.1).row x.2).expect f|)
    (ht : Tendsto (fun x => ((D x.1).row x.2).expect (fun y => f y ^ 2) /
      (N x.1 * r x ^ 2)) (inProbability P) (𝓝 0)) :
    Tendsto (fun n => (observations D N n).chance (A n)) atTop (𝓝 0) := by
  let u (x : ℕ × Ω) := (((D x.1).row x.2).iid (N x.1)).chance (A x.1)
  simp_rw [observations,Source.average_chance]
  refine (integral_zero_iff (u := u) (P := P) (fun n =>
    ((D n).replicate (N n)).chance_integrable (A n)) (fun _ => chance_mem _ _)).mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => ProbDist.chance_nonneg _ _) ?_ ht
  filter_upwards [(horizon (P := P)).eventually hN,he] with x hn hx
  let p := (D x.1).row x.2
  rw [div_mul_eq_div_div]
  have hm := p.sample_mse f hn (p.expect f)
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at hm
  refine (le_div_iff₀ (sq_pos_of_pos hx.1)).mpr ?_
  exact (mul_le_mul_of_nonneg_right ((p.iid (N x.1)).chance_mono hx.2)
    (sq_nonneg _)).trans (((p.iid _).chance_sq _ hx.1).trans hm)

namespace Gate

variable {G : Gate P} {k : ℕ}

/-- The hidden gate is sampled once per panel. -/
def Enough (G : Gate P) (N : ℕ → ℕ) (k : ℕ) : Prop :=
  Tendsto (fun x => N x.1 * G.prob x ^ k) (inProbability P) atTop

theorem Enough.grows (h : G.Enough N k) : Tendsto N atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp ((horizon_top_iff P (fun n => (N n : ℝ))).mp ?_)
  exact tendsto_atTop_mono (fun x => mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (G.mem x).1 (G.mem x).2)) h

theorem Enough.positive (h : G.Enough N k) (hk : 0 < k) :
    ∀ᶠ x in inProbability P, 0 < G.prob x := by
  filter_upwards [h.eventually_gt_atTop 0] with x hx
  rcases (G.mem x).1.eq_or_lt with he|he
  · simp [← he,hk.ne'] at hx
  exact he

theorem Enough.cutoff (h : G.Enough N k) (hk : k = 1 ∨ k = 2) :
    ∃ t : ℕ → ℝ, (∀ᶠ n in atTop, 0 < t n) ∧
      (∀ᶠ x in inProbability P, t x.1 ≤ G.prob x) ∧
      Tendsto (fun n => N n * t n ^ k) atTop atTop := by
  obtain ⟨r,hr,hl⟩ := lower_quantile h
  have hn := h.grows.eventually_gt_atTop 0
  have hp : ∀ᶠ n in atTop, 0 < r n / N n := by
    filter_upwards [hr.eventually_gt_atTop 0,hn] with n hn hn'
    positivity
  have he : ∀ᶠ x in inProbability P, r x.1 / N x.1 ≤ G.prob x ^ k := by
    filter_upwards [hl,horizon.eventually hn] with x hx hx'
    exact (div_le_iff₀' (by positivity)).mpr hx
  have hu : Tendsto (fun n => N n * (r n / N n)) atTop atTop := by
    refine hr.congr' ?_
    filter_upwards [hn] with n hn'
    exact (mul_div_cancel₀ _ (by positivity)).symm
  rcases hk with rfl|rfl
  · simp only [pow_one] at he ⊢
    exact ⟨_,hp,he,hu⟩
  refine ⟨fun n => √(r n / N n),hp.mono fun _ h => sqrt_pos.mpr h,
    he.mono fun x hx => sqrt_le_iff.mpr ⟨(G.mem x).1,hx⟩,hu.congr' ?_⟩
  filter_upwards [hp] with n hn'
  rw [sq_sqrt hn'.le]

variable (ν p q : ProbDist Y ℝ)

/-- Rare environments force a lower bound on panel size. On samples
where the gate is already large, growth of the panel suffices for
this implication. -/
theorem necessary (hN : Tendsto N atTop atTop)
    (h : Separates (G.report ν p) (G.report ν q) N)
    {K : ℝ} (hk : ∀ x, G.prob x ≤ 1 / 2 →
      ProbDist.hellingerSq ((G.report ν p x.1).row x.2) ((G.report ν q x.1).row x.2) ≤
        G.prob x ^ k * K) : G.Enough N k := by
  have ha := conditional_necessary _ _ h
  have hg := (tendsto_natCast_atTop_iff (R := ℝ)).mpr hN
  let C := max K 1
  have hc : 0 < C := one_pos.trans_le (le_max_right _ _)
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [ha.eventually_lt_const (exp_pos (-(b * C))),
    ((hg.atTop_mul_const (by positivity : 0 < ((1 : ℝ) / 2) ^ k)).comp
      horizon).eventually_ge_atTop b]
    with x hx hn
  by_cases hu : G.prob x ≤ 1 / 2
  · have hp := (show (1 : ℝ) / 2 ≤ 1 - G.prob x by linarith).trans
      (common ν p q G x (by linarith))
    have hl := mul_le_mul_of_nonneg_left
      (ProbDist.affinity_log_gap (by norm_num) hp) (Nat.cast_nonneg (α := ℝ) (N x.1))
    rw [← exp_log (pow_pos (lt_of_lt_of_le (by norm_num) hp) _),
      Real.log_pow,Real.exp_lt_exp] at hx
    have hh := mul_le_mul_of_nonneg_left
      ((hk x hu).trans (mul_le_mul_of_nonneg_left (le_max_left K 1)
        (pow_nonneg (G.mem x).1 k))) (Nat.cast_nonneg (α := ℝ) (N x.1))
    rw [ProbDist.hellingerSq] at hh
    refine le_of_mul_le_mul_right ?_ hc
    unfold C at *
    linarith only [hx,hl,hh]
  exact hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (le_of_not_ge hu) _)
    (Nat.cast_nonneg _))

theorem necessary_linear (hN : Tendsto N atTop atTop)
    (h : Separates (G.report ν p) (G.report ν q) N) : G.Enough N 1 := by
  refine necessary ν p q hN h (K := 2) fun x hx => ?_
  rw [ProbDist.hellingerSq,pow_one]
  linarith [common ν p q G x (by linarith)]

theorem necessary_quadratic (hN : Tendsto N atTop atTop)
    (h : Separates (G.report ν p) (G.report ν q) N) (hn : ¬ Novel ν p q) :
    G.Enough N 2 :=
  necessary ν p q hN h (quadratic ν p q G hn)

omit [IsProbabilityMeasure P] in
theorem report_expect (G : Gate P) (f : Y → ℝ) (x : ℕ × Ω) :
    ((G.report ν p x.1).row x.2).expect f =
      (1 - G.prob x) * ν.expect f + G.prob x * p.expect f := by
  simp only [ProbDist.expect,report,ProbDist.mix_apply,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

private theorem noise_limit {t : ℕ × Ω → ℝ} {a : ℝ} (ha : 0 < a) (f : Y → ℝ)
    (h : Tendsto (fun x => N x.1 * t x ^ 2) (inProbability P) atTop) :
    Tendsto (fun x => ((G.report ν p x.1).row x.2).expect (fun y => f y ^ 2) /
      (N x.1 * (t x * a) ^ 2)) (inProbability P) (𝓝 0) := by
  let g y := f y ^ 2
  have hp (r : ProbDist Y ℝ) : 0 ≤ r.expect g :=
    Finset.sum_nonneg fun y _ => mul_nonneg (r.nonneg y) (sq_nonneg _)
  have ht := tendsto_const_nhds (x := ν.expect g + p.expect g)
    |>.div_atTop (h.atTop_mul_const (sq_pos_of_pos ha))
  refine squeeze_zero (fun x => div_nonneg (hp _) (by positivity)) (fun x => ?_) ht
  rw [mul_pow,← mul_assoc,report_expect]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (mul_le_of_le_one_left (hp ν) (sub_le_self _ (G.mem x).1))
    (mul_le_of_le_one_left (hp p) (G.mem x).2)

private theorem rare_limit {a : ℝ} (ha : 0 < a) (f : Y → ℝ)
    (hf : ν.expect (fun y => f y ^ 2) = 0) (h : G.Enough N 1) :
    Tendsto (fun x => ((G.report ν p x.1).row x.2).expect (fun y => f y ^ 2) /
      (N x.1 * (G.prob x * a) ^ 2)) (inProbability P) (𝓝 0) := by
  have ht := tendsto_const_nhds (x := p.expect (fun y => f y ^ 2))
    |>.div_atTop ((show Tendsto _ _ _ from h).atTop_mul_const (sq_pos_of_pos ha))
  refine ht.congr' ?_
  filter_upwards [h.positive one_pos] with x hx
  rw [report_expect,hf,mul_zero,zero_add,pow_one]
  field_simp

/-- A separating direction through the background. The linear regime
requires zero background noise in this direction. A signal with zero
mean on the negative side must then also make no noise there. -/
def Direction (ν p q : ProbDist Y ℝ) (k : ℕ) : Prop :=
  ∃ f : Y → ℝ, ν.expect f = 0 ∧ 0 < p.expect f ∧ q.expect f ≤ 0 ∧
    (k = 2 ∨ k = 1 ∧ ν.expect (fun y => f y ^ 2) = 0 ∧
      (q.expect f < 0 ∨ q.expect (fun y => f y ^ 2) = 0))

theorem Direction.separates (hd : Direction ν p q k) (h : G.Enough N k) :
    Separates (G.report ν p) (G.report ν q) N := by
  obtain ⟨f,hν,hp,hq,hk⟩ := hd
  have hk' : k = 1 ∨ k = 2 := hk.elim Or.inr fun h => Or.inl h.1
  obtain ⟨t,ht,hl,hu⟩ := h.cutoff hk'
  have hg := h.positive (by rcases hk' with rfl|rfl <;> norm_num)
  have hn := h.grows.eventually_gt_atTop 0
  let A n (w : Fin (N n) → Y) := ProbDist.sampleAverage f w ≤ t n * (p.expect f / 2)
  refine separates_of_test _ _ A ?_ ?_
  · refine test_error _ hn _ f (fun x => G.prob x * (p.expect f / 2)) ?_ ?_
    · filter_upwards [hl,hg] with x hx hx'
      refine ⟨mul_pos hx' (half_pos hp),fun w hw => ?_⟩
      rw [report_expect,hν,mul_zero,zero_add]
      apply le_trans _ (neg_le_abs _)
      unfold A at hw
      linarith [mul_le_mul_of_nonneg_right hx (half_pos hp).le]
    rcases hk with rfl|⟨rfl,hf,_⟩
    · exact noise_limit ν p (half_pos hp) f h
    exact rare_limit ν p (half_pos hp) f hf h
  rcases hk with rfl|⟨rfl,hf,hq'⟩
  · refine test_error _ hn _ f (fun x => t x.1 * (p.expect f / 2)) ?_
      (noise_limit ν q (half_pos hp) f (hu.comp horizon))
    filter_upwards [horizon.eventually ht] with x hx
    refine ⟨mul_pos hx (half_pos hp),fun w hw => ?_⟩
    rw [report_expect,hν,mul_zero,zero_add]
    apply le_trans _ (le_abs_self _)
    exact (le_of_not_ge hw).trans (le_sub_iff_add_le.mpr
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (G.mem x).1 hq)))
  rcases hq' with hq'|hz
  · refine test_error _ hn _ f (fun x => G.prob x * (-q.expect f)) ?_
      (rare_limit ν q (neg_pos.mpr hq') f hf h)
    filter_upwards [horizon.eventually ht,hg] with x hx hx'
    refine ⟨mul_pos hx' (neg_pos.mpr hq'),fun w hw => ?_⟩
    rw [report_expect,hν,mul_zero,zero_add]
    apply le_trans _ (le_abs_self _)
    have ha := (mul_pos hx (half_pos hp)).trans_le (le_of_not_ge hw)
    linarith
  refine test_error _ hn _ f (fun x => t x.1 * (p.expect f / 2)) ?_ ?_
  · filter_upwards [horizon.eventually ht] with x hx
    refine ⟨mul_pos hx (half_pos hp),fun w hw => ?_⟩
    rw [report_expect,hν,mul_zero,zero_add]
    apply le_trans _ (le_abs_self _)
    exact (le_of_not_ge hw).trans (le_sub_iff_add_le.mpr
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (G.mem x).1 hq)))
  simpa only [report_expect,hf,hz,mul_zero,add_zero,zero_div] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := inProbability P))

/-- Two-sided threshold if the directions are distinguished by a
static linear functional on the relevant alphabet. -/
theorem direction_iff (hN : Tendsto N atTop atTop)
    (hd : Direction ν p q k)
    (hk : k = 1 ∨ k = 2 ∧ ¬ Novel ν p q) :
    Separates (G.report ν p) (G.report ν q) N ↔ G.Enough N k := by
  refine ⟨fun h => ?_,fun h => hd.separates ν p q h⟩
  rcases hk with rfl|⟨rfl,hn⟩
  · exact necessary_linear ν p q hN h
  exact necessary_quadratic ν p q hN h hn

open scoped Classical in
/-- One on a fresh signal letter, two when every letter already has
positive background probability or the new letters are identical. -/
def order (ν p q : ProbDist Y ℝ) : ℕ := if Novel ν p q then 1 else 2

theorem order_pos : 0 < order ν p q := by
  unfold order
  split <;> norm_num

/-- To test against the background, a centered indicator or its
negative always supplies the required direction. -/
theorem direction_background (hp : p ≠ ν) : Direction ν p ν (order ν p ν) := by
  classical
  by_cases hn : Novel ν p ν
  · rw [order,ite_eq_left hn]
    obtain ⟨y,hy,h⟩ := hn
    have hp' : 0 < p y := (p.nonneg y).lt_of_ne (by rw [← hy]; exact Ne.symm h)
    refine ⟨fun z => if z = y then 1 else 0,?_⟩
    simp [ProbDist.expect,hy,hp',ite_pow]
  rw [order,ite_eq_right hn]
  obtain ⟨y,hy⟩ : ∃ y, p y ≠ ν y := by
    by_contra! he
    exact hp (ProbDist.ext (funext he))
  let f (z : Y) := (if z = y then 1 else 0) - ν y
  have he (r : ProbDist Y ℝ) : r.expect f = r y - ν y := by
    unfold f
    rw [ProbDist.expect_sub,ProbDist.expect_const]
    simp [ProbDist.expect]
  refine ⟨fun z => f z * (p y - ν y),?_⟩
  simp only [ProbDist.expect_mul_const,he,sub_self,zero_mul]
  exact ⟨trivial,mul_self_pos.mpr (sub_ne_zero.mpr hy),le_rfl,.inl trivial⟩

/-- No regularity or convergence of the random acceptance probabilities
is assumed. The panel sizes grow, allowing even disjoint signal and
background laws in the same theorem. -/
theorem background_iff (G : Gate P) (hN : Tendsto N atTop atTop) :
    Separates (G.report ν p) (G.report ν ν) N ↔
      p ≠ ν ∧ G.Enough N (order ν p ν) := by
  classical
  by_cases hp : p = ν
  · subst p
    simp [Separates,tvDist_self,tendsto_const_nhds_iff]
  rw [and_iff_right hp]
  apply direction_iff ν p ν hN (direction_background ν p hp)
  unfold order
  split <;> simp_all

/-- Clipping a raw evidence ratio has no effect on the amplified
test for panels whose size tends to infinity. -/
theorem enough_clip {R : ℕ × Ω → ℝ}
    (he : ∀ x, G.prob x = max 0 (min 1 (R x))) (hN : Tendsto N atTop atTop) (hk : 0 < k) :
    G.Enough N k ↔
      Tendsto (fun x => exp (log (N x.1) / k) * R x) (inProbability P) atTop := by
  have hN' := (horizon (P := P)).eventually (hN.eventually_gt_atTop 0)
  rw [Enough,budget_pow_iff G.prob (fun x => (G.mem x).1) (fun x => N x.1) hN' hk]
  have hl := tendsto_log_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hN)
  have hu := tendsto_exp_atTop.comp (hl.atTop_div_const (Nat.cast_pos.mpr hk))
  constructor
  · intro h
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [h.eventually_gt_atTop 0] with x hx
    have hp := pos_of_mul_pos_right hx (exp_pos _).le
    rw [he x] at hp ⊢
    have hm := lt_of_not_ge (fun h => hp.not_ge (max_le le_rfl h))
    rw [max_eq_right hm.le]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (exp_pos _).le
  intro h
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [h.eventually_ge_atTop M,(hu.comp horizon).eventually_ge_atTop M] with x hx hb
  rw [he x]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le)
  rcases le_total 1 (R x) with h|h
  · rw [min_eq_left h,mul_one]
    exact hb
  rw [min_eq_right h]
  exact hx

end Gate
end Rati.SLT.Phase.Panel
