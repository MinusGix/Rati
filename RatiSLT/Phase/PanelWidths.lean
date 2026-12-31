/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Panels
import Rati.Learning.RefiningExperiments

/-!
# Uniform transition curves and least informative panel widths

For fixed hidden data, dropping the last symbol is a state-independent
simulation. Hence distinguishability is monotone in the number of
reports even after averaging over the training data.

Convergence on a family of critical widths is enough to control every
integer width simultaneously. This also gives sharp inverse thresholds.
Nothing requires that the chosen widths grow monotonically.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel

open Filter Topology MeasureTheory Real Set Function Rati.Learning

section Refinement

variable {Ω Ω' I Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [Fintype Y]

/-- Forgetting one report commutes with averaging over hidden data. -/
theorem Source.forget [DecidableEq Y] (D : Source P Y) (m : ℕ) :
    ((D.replicate (m+1)).average.bind
      (Channel.ofDet (fun w : Fin (m+1) → Y => fun i : Fin m => w i.castSucc)).kernel) =
        (D.replicate m).average := by
  let cut (w : Fin (m+1) → Y) (i : Fin m) := w i.castSucc
  let K : Channel (Fin (m+1) → Y) (Fin m → Y) ℝ := Channel.ofDet cut
  ext v
  change (D.replicate (m+1)).average.expect (fun w => K w v) = _
  rw [Source.average_expect]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have hm := congrArg (fun d => d v) ((D.row ω).iid_succ_map_init m)
  simpa only [ProbDist.expect, K, cut, Source.replicate, ProbDist.map_apply,
    Channel.ofDet_apply, mul_ite, mul_one, mul_zero, eq_comm] using hm

variable {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  {M : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (M i)]

/-- A family of hidden experiments with a common report alphabet. -/
def family (D : ∀ i, Source (M i) Y) (m : ℕ) : Channel I (Fin m → Y) ℝ :=
  ⟨fun i => ((D i).replicate m).average⟩

theorem refining (D : ∀ i, Source (M i) Y) : Channel.Refining (family D) := by
  classical
  refine Channel.refining_of_step fun m => ⟨Channel.ofDet
    (fun w : Fin (m+1) → Y => fun i : Fin m => w i.castSucc), ?_⟩
  ext i v
  exact congrArg (fun d => d v) ((D i).forget m)

/-- The two sources need not even share the latent sample space. -/
theorem distance_mono (D : Source P Y) (E : Source Q Y) :
    Monotone (fun m => tvDist (D.replicate m).average (E.replicate m).average) := by
  classical
  refine monotone_nat_of_le_succ fun m => ?_
  have he := tvDist_bind_le (D.replicate (m+1)).average (E.replicate (m+1)).average
    (Channel.ofDet (fun w : Fin (m+1) → Y => fun i : Fin m => w i.castSucc))
  rwa [D.forget, E.forget] at he

theorem baseline_mono (D : Source P Y) (ν : ProbDist Y ℝ) :
    Monotone (fun m => tvDist (D.replicate m).average (ν.iid m)) := by
  let E : Source P Y := ⟨fun _ => ν, fun _ => aemeasurable_const⟩
  have he (m) : (E.replicate m).average = ν.iid m := by
    ext w
    simp [Source.average, E, Source.replicate]
  simpa only [he] using distance_mono D E

end Refinement

/-! ## From local comparisons to a uniform law -/

theorem uniform_of_crossings {α : Type*} [LinearOrder α] {X Y : ℕ → α → ℝ}
    (hx : ∀ n, Monotone (X n))
    (hy : ∀ᶠ n in atTop, Monotone (Y n)) (hX : ∀ n m, X n m ∈ Icc (0 : ℝ) 1)
    (hY : ∀ᶠ n in atTop, ∀ m, Y n m ∈ Icc (0 : ℝ) 1)
    (h : ∀ a ∈ Ioo (0 : ℝ) 1, ∃ N : ℕ → α,
      Tendsto (fun n => X n (N n)) atTop (𝓝 a) ∧ Tendsto (fun n => Y n (N n)) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ m, |X n m - Y n m| < ε := by
  by_contra hn
  have hh := (not_eventually.mp hn).and_eventually hY
  obtain ⟨φ, hφ, hw⟩ := extraction_of_frequently_atTop hh
  choose m hm using fun n => not_forall.mp (hw n).1
  let u (n : ℕ) := (X (φ n) (m n), Y (φ n) (m n))
  have hu (n) : u n ∈ Icc (0 : ℝ × ℝ) 1 := by
    have ha := hX (φ n) (m n)
    have hb := (hw n).2 (m n)
    exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩
  obtain ⟨p, hp, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq hu
  let k := φ ∘ ψ
  have hk : Tendsto k atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have htx : Tendsto (fun n => X (k n) (m (ψ n))) atTop (𝓝 p.1) := ht.fst_nhds
  have hty : Tendsto (fun n => Y (k n) (m (ψ n))) atTop (𝓝 p.2) := ht.snd_nhds
  have hlt : ε ≤ |p.1 - p.2| := ge_of_tendsto (htx.sub hty).abs
    (.of_forall fun n => le_of_not_gt (hm (ψ n)))
  have hd : p.1 ≠ p.2 := sub_ne_zero.mp (abs_pos.mp (hε.trans_le hlt))
  rcases lt_or_gt_of_ne hd with he|he
  · obtain ⟨a, ha, hb⟩ := exists_between he
    obtain ⟨N, h₁, h₂⟩ := h a ⟨lt_of_le_of_lt hp.1.1 ha, lt_of_lt_of_le hb hp.2.2⟩
    obtain ⟨n, h₃, h₄, h₅⟩ := ((htx.eventually_lt (h₁.comp hk) ha).and
      (((h₂.comp hk).eventually_lt hty hb).and (hk.eventually hy))).exists
    have hm' : m (ψ n) < N (k n) := (hx _).reflect_lt h₃
    exact h₄.not_ge (h₅ hm'.le)
  obtain ⟨a, ha, hb⟩ := exists_between he
  obtain ⟨N, h₁, h₂⟩ := h a ⟨lt_of_le_of_lt hp.1.2 ha, lt_of_lt_of_le hb hp.2.1⟩
  obtain ⟨n, h₃, h₄, h₅⟩ := ((hty.eventually_lt (h₂.comp hk) ha).and
    (((h₁.comp hk).eventually_lt htx hb).and (hk.eventually hy))).exists
  have hm' : m (ψ n) < N (k n) := h₅.reflect_lt h₃
  exact h₄.not_ge (hx _ hm'.le)

variable {s : ℕ → ℝ} {N : ℕ → ℕ} {a : ℝ}

/-- Round a desired local sample size to the next whole report. -/
def rounded (s : ℕ → ℝ) (a : ℝ) (n : ℕ) := ⌈a / s n⌉₊

theorem rounding (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < s n) (ha : 0 < a) :
    Tendsto (rounded s a) atTop atTop ∧
      Tendsto (fun n => rounded s a n * s n) atTop (𝓝 a) := by
  have ht := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hs, hp⟩)
  constructor
  · unfold rounded
    simpa only [div_eq_mul_inv, comp_def, Pi.inv_apply] using
      tendsto_nat_ceil_atTop.comp (ht.const_mul_atTop ha)
  have hu := hs.const_add a
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hp] with n hn
    exact (div_le_iff₀ hn).mp (Nat.le_ceil _)
  filter_upwards [hp] with n hn
  have he := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg ha.le hn.le)).le hn.le
  rwa [add_mul, div_mul_cancel₀ _ hn.ne', one_mul] at he

/-- A statistic on growing experiments, with its characteristic scale
per observation and continuous limiting curve. The only convergence
assumed is at the rounded critical widths. -/
structure Curve (X : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (F : ℝ → ℝ) : Prop where
  bounded : ∀ n m, X n m ∈ Icc (0 : ℝ) 1
  mono : ∀ n, Monotone (X n)
  positive : ∀ᶠ n in atTop, 0 < s n
  rare : Tendsto s atTop (𝓝 0)
  range : ∀ t, 0 ≤ t → F t ∈ Ico (0 : ℝ) 1
  continuous : ContinuousOn F (Ici 0)
  increasing : StrictMonoOn F (Ici 0)
  covers : ∀ b ∈ Ioo (0 : ℝ) 1, ∃ t, 0 < t ∧ F t = b
  local_limit : ∀ t, 0 < t → Tendsto (fun n => X n (rounded s t n)) atTop (𝓝 (F t))

/-- The least width attaining a requested level. It is zero when
the target cannot yet be attained. -/
def leastWidth (X : ℕ → ℕ → ℝ) (b : ℝ) (n : ℕ) := sInf {m | b ≤ X n m}

namespace Curve

variable {X : ℕ → ℕ → ℝ} {F : ℝ → ℝ} (h : Curve X s F)

include h

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m : ℕ, |X n m - F (m * s n)| < ε := by
  refine uniform_of_crossings h.mono ?_ h.bounded ?_ ?_ he
  · filter_upwards [h.positive] with n hn i j hij
    exact h.increasing.monotoneOn (mul_nonneg (Nat.cast_nonneg i) hn.le)
      (mul_nonneg (Nat.cast_nonneg j) hn.le)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hn.le)
  · filter_upwards [h.positive] with n hn m
    exact Ico_subset_Icc_self (h.range _ (mul_nonneg (Nat.cast_nonneg m) hn.le))
  intro b hb
  obtain ⟨t, ht, rfl⟩ := h.covers b hb
  refine ⟨rounded s t, h.local_limit t ht, (h.continuous t ht.le).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(rounding h.rare h.positive ht).2, ?_⟩)⟩
  filter_upwards [h.positive] with n hn
  exact mul_nonneg (Nat.cast_nonneg _) hn.le

theorem error (N : ℕ → ℕ) :
    Tendsto (fun n => X n (N n) - F (N n * s n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.uniform he] with n hn
  rw [Real.dist_eq, sub_zero]
  exact hn _

theorem transition {b : ℝ} :
    Tendsto (fun n => X n (N n)) atTop (𝓝 b) ↔
    Tendsto (fun n => F (N n * s n)) atTop (𝓝 b) := by
  constructor
  · intro hx
    simpa only [sub_sub_cancel, sub_zero] using hx.sub (h.error N)
  intro hy
  simpa only [sub_add_cancel, zero_add] using (h.error N).add hy

theorem limit_iff (ha : 0 ≤ a) :
    Tendsto (fun n => X n (N n)) atTop (𝓝 (F a)) ↔
      Tendsto (fun n => N n * s n) atTop (𝓝 a) := by
  have hn : ∀ᶠ n in atTop, 0 ≤ N n * s n :=
    h.positive.mono fun n he => mul_nonneg (Nat.cast_nonneg _) he.le
  rw [h.transition]
  refine ⟨fun ht => tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩,
    fun ht => (h.continuous a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hn⟩)⟩
  · rcases lt_or_ge b 0 with hu|hu
    · exact hn.mono fun _ he => hu.trans_le he
    filter_upwards [hn, ht.eventually_const_lt (h.increasing hu ha hb)] with n hn he
    exact h.increasing.monotoneOn.reflect_lt hu hn he
  filter_upwards [hn, ht.eventually_lt_const (h.increasing ha (ha.trans hb.le) hb)] with n hn he
  exact h.increasing.monotoneOn.reflect_lt hn (ha.trans hb.le) he

theorem full_iff :
    Tendsto (fun n => X n (N n)) atTop (𝓝 1) ↔ Tendsto (fun n => N n * s n) atTop atTop := by
  have hn : ∀ᶠ n in atTop, 0 ≤ N n * s n :=
    h.positive.mono fun n he => mul_nonneg (Nat.cast_nonneg _) he.le
  rw [h.transition]
  constructor
  · intro ht
    refine tendsto_atTop.mpr fun a => ?_
    have hp := le_max_right a (0 : ℝ)
    filter_upwards [hn, ht.eventually_const_lt (h.range _ hp).2] with n hu hv
    exact (le_max_left _ _).trans (h.increasing.monotoneOn.reflect_lt hp hu hv).le
  intro ht
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc, hd⟩ := exists_between (max_lt hb zero_lt_one)
    obtain ⟨t, hv, rfl⟩ := h.covers c ⟨(le_max_right _ _).trans_lt hc, hd⟩
    filter_upwards [hn, ht.eventually_ge_atTop t] with n he hm
    exact ((le_max_left _ _).trans_lt hc).trans_le (h.increasing.monotoneOn hv.le he hm)
  exact hn.mono fun n he => (h.range _ he).2.trans hb

theorem reaches (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ m, F a ≤ X n m ↔ leastWidth X (F a) n ≤ m := by
  have he := h.increasing ha.le (le_trans ha.le (lt_add_one _).le) (lt_add_one a)
  filter_upwards [(h.local_limit _ (ha.trans (lt_add_one a))).eventually_const_lt he]
    with n hn m
  have hh : {m | F a ≤ X n m}.Nonempty := ⟨_, hn.le⟩
  exact ⟨fun hm => Nat.sInf_le hm, fun hm => (Nat.sInf_mem hh).trans (h.mono n hm)⟩

/-- Sharp asymptotic sample complexity, including the leading constant. -/
theorem least (ha : 0 < a) :
    Tendsto (fun n => leastWidth X (F a) n * s n) atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc, hd⟩ := exists_between (max_lt hb ha)
    have hp := (le_max_right _ _).trans_lt hc
    have hl := (h.local_limit c hp).eventually_lt_const (h.increasing hp.le ha.le hd)
    have ht := (rounding h.rare h.positive hp).2.eventually_const_lt ((le_max_left _ _).trans_lt hc)
    filter_upwards [h.positive, h.reaches ha, hl, ht] with n hn he hx hy
    have hm := lt_of_not_ge ((he _).not.mp hx.not_ge)
    exact hy.trans (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hm) hn)
  obtain ⟨c, hc, hd⟩ := exists_between hb
  have hp := ha.trans hc
  have hl := (h.local_limit c hp).eventually_const_lt (h.increasing ha.le hp.le hc)
  have ht := (rounding h.rare h.positive hp).2.eventually_lt_const hd
  filter_upwards [h.positive, h.reaches ha, hl, ht] with n hn he hx hy
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((he _).mp hx.le)) hn.le) hy

end Curve
end Rati.SLT.Phase.Panel
