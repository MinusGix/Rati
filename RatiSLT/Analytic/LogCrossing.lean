/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LogCurve

/-!
# Temperature crossings between different log orders

Consider a fixed-prior posterior at a decision boundary. The first
nonzero terms of its signed evidence can be a deterministic deficit
−b at inverse-log order m > 0 and a random homogeneous gain J of
degree k > 0 in the empirical field. This file gives the crossing law
at β = w²/(log n)^(2m/k). Lower orders and interior terms are tested
on the support of the data. No independence between basins is needed.

The probability of an actual sign change on [l,r] tends to the
probability of b/r^k < J < b/l^k. Every tie lies near the same
sample-dependent location in w^k, even if there is more than one
empirical root. The switch probability is positive on every nontrivial
positive interval iff a finite training sample can produce a positive
gain with positive probability.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed.Axis

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Pricing

variable {X I Ω : Type*} [MeasurableSpace X] [Fintype I] {q : Measure X}
  {D : I → Basin q} {A : ∀ i, (D i).Atlas} {c : I → ℝ} {g : I → ℕ}
  {a l r w : ℝ} {k m : ℕ}

/-- Two endpoints at the same order. Only intermediate terms and
terms of lower order must vanish. The gain is allowed to be zero. -/
structure TwoTerms (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ)
    (a : ℝ) (k m : ℕ) : Prop where
  order : 0 < a
  degree : 0 < k
  delay : 0 < m
  tie : a * k = m
  deficit : entry A c g 0 m 0 < 0
  below : Below A c g a m
  interior : ∀ j d : ℕ, 0 < j → 0 < d → a * j + d = m → Vanishes A c g j d

namespace TwoTerms

variable (e : TwoTerms A c g a k m)

local notation "J" => entry A c g k 0
local notation "B" => -entry A c g 0 m 0

/-- At a unit multiplicity delay the only tests are for the leading
log coefficient at degrees below k. -/
theorem unit (ha : 0 < a) (hk : 0 < k) (ht : a * k = 1)
    (hb : entry A c g 0 1 0 < 0) (hv : ∀ j < k, Vanishes A c g j 0) :
    TwoTerms A c g a k 1 where
  order := ha
  degree := hk
  delay := one_pos
  tie := by simpa using ht
  deficit := hb
  below j d hh := by
    rw [Nat.cast_one] at hh
    have hd : d = 0 := by
      by_contra hn
      exact hh.not_ge ((Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)).trans
        (le_add_of_nonneg_left (by positivity)))
    subst d
    rw [Nat.cast_zero, add_zero, ← ht] at hh
    exact hv j (Nat.cast_lt.mp (lt_of_mul_lt_mul_left hh ha.le))
  interior j d hj hd he := by
    rw [Nat.cast_one] at he
    exact False.elim ((lt_add_of_pos_left _ (by positivity : 0 < a * j)).not_ge
      (he.le.trans (Nat.one_le_cast.mpr hd)))

variable [IsProbabilityMeasure q]

include e

theorem width_lt : m < width D g :=
  lt_of_not_ge fun h => e.deficit.ne (outside A c g h 0 0)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)

include h hiid

theorem formula {z : ChartSpace A} (hz : z ∈ (chartCover A).support μ) (w : ℝ) :
    band A c g a w m z = w^k * J z - B := by
  have ht : a * k + (↑(0:ℕ) : ℝ) = m := by simpa using e.tie
  have hk := Finset.mem_range.mp (contains _ _ e.order ht.le)
  have hw := e.width_lt
  have hw' : 0 < width D g := e.delay.trans hw
  let T (j d : ℕ) := (if j = k then if d = 0 then w^k * J z else 0 else 0) +
    (if j = 0 then if d = m then entry A c g 0 m 0 else 0 else 0)
  have hT : band A c g a w m z = ∑ j ∈ Finset.range (depth a m + 1),
      ∑ d ∈ Finset.range (width D g), T j d := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hj : j = 0
    · subst j
      by_cases hd : d = m
      · subst d
        simp [T, e.degree.ne, entry_constant A c g m z]
      simp [T, e.degree.ne, hd]
    by_cases hd : d = 0
    · subst d
      have he : a * j + (↑(0:ℕ) : ℝ) = m ↔ j = k := by
        rw [Nat.cast_zero, add_zero, ← e.tie, mul_right_inj' e.order.ne', Nat.cast_inj]
      simp only [T, he, hj, ite_false, ite_true, add_zero, ite_mul, zero_mul]
      split_ifs with hv
      · rw [hv]
      · rfl
    simp only [T, hd, hj, ite_false, ite_self, add_zero]
    split_ifs with he
    · have hv := (vanishes_iff h hiid j d).mp
        (e.interior j d (Nat.pos_of_ne_zero hj) (Nat.pos_of_ne_zero hd) he)
      have he' : entry A c g j d z = 0 := hz _
        ((chartCover A).closed_preimage (regular_entry A c g j d)
          (isClosed_singleton (x := (0:ℝ)))) hv
      rw [he', mul_zero]
    · rw [zero_mul]
  rw [hT]
  simp only [T, Finset.sum_add_distrib, ← Finset.ite_sum_zero]
  simp [hk, hw, hw']

/-- There can be an atom at zero only in the completely degenerate
case. In particular, endpoints of positive threshold intervals have
zero probability without any nondegeneracy hypothesis. -/
theorem atomless_at {t : ℝ} (ht : 0 < t) : ∀ᵐ z ∂μ, J z ≠ t := by
  by_cases hv : Vanishes A c g k 0
  · filter_upwards [(vanishes_iff h hiid _ _).mp hv] with z hz
    rw [hz]
    exact ht.ne
  have hd : μ.map J ≪ volume := by
    rw [h.density_regular_iff hiid (regular_entry A c g k 0) (analytic_entry A c g k 0),
      entry_origin A c g e.degree, ← vanishes_iff h hiid]
    exact hv
  have hm := (h.map_regular hiid (regular_entry A c g k 0)).aemeasurable_limit
  have hh := hd (measure_singleton t)
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton t)] at hh
  exact ae_iff.mpr (measure_mono_null (fun _ hz => not_not.mp hz) hh)

/-- Any positive direction in support gives the whole positive
half-line in the support of the gain law. -/
theorem interval_positive (hl : 0 < l) (hlr : l < r) :
    0 < μ {z | J z ∈ Ioo l r} ↔ 0 < μ {z | 0 < J z} := by
  constructor
  · intro hp
    exact hp.trans_le (measure_mono (fun _ hz => hl.trans hz.1))
  intro hp
  by_contra! hn
  have hs : (J ⁻¹' (Ioo l r)ᶜ) ∈ ae μ := by
    rw [mem_ae_iff, preimage_compl, compl_compl]
    exact nonpos_iff_eq_zero.mp hn
  have hv := h.regular hiid
  suffices he : ∀ᵐ z ∂μ, ¬ 0 < J z by
    refine hp.ne' (measure_mono_null ?_ (ae_iff.mp he))
    exact fun _ hz h' => h' hz
  filter_upwards [(chartCover A).support_ae hv, hv] with z hz hz'
  intro hj
  obtain ⟨s, hl', hr'⟩ := exists_between hlr
  let t := (s / J z) ^ (k:ℝ)⁻¹
  have he := (chartCover A).support_smul hv h.matching.invariant hz t
    _ ((chartCover A).closed_preimage (regular_entry A c g k 0) isOpen_Ioo.isClosed_compl) hs
  apply he
  rw [entry_smul _ _ _ _ _ hz', show t^k = s / J z from
    rpow_inv_natCast_pow (div_pos (hl.trans hl') hj).le e.degree.ne', div_mul_cancel₀ _ hj.ne']
  exact ⟨hl', hr'⟩

theorem thresholds (hl : 0 < l) (hr : 0 < r) :
    (∀ᵐ z ∂μ, J z ≠ B / r^k) ∧ (∀ᵐ z ∂μ, J z ≠ B / l^k) :=
  ⟨e.atomless_at h hiid (div_pos (neg_pos.mpr e.deficit) (pow_pos hr k)),
    e.atomless_at h hiid (div_pos (neg_pos.mpr e.deficit) (pow_pos hl k))⟩

/-- A finite-sample criterion for the existence of a genuine random
transition in every positive, nontrivial temperature interval. -/
theorem feasible (hl : 0 < l) (hlr : l < r) :
    0 < μ {z | J z ∈ Ioo (B / r^k) (B / l^k)} ↔
      ∃ n, 0 < P {ω | 0 < J (fields A Xs n ω)} := by
  have hr := hl.trans hlr
  have hb := neg_pos.mpr e.deficit
  rw [e.interval_positive h hiid (div_pos hb (pow_pos hr _))
    (div_lt_div_of_pos_left hb (pow_pos hl _) (pow_lt_pow_left₀ hlr hl.le e.degree.ne'))]
  exact h.open_regular_iff hiid (regular_entry A c g k 0) (isOpen_Ioi (a := (0:ℝ)))

omit e h hiid [MeasurableSpace Ω] [Fintype I] [IsProbabilityMeasure q] in
private theorem bracket {F : C(↥(Icc l r), ℝ)} {b L M : ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (hb : 0 < b) (hm : 0 < M)
    (hf : ∀ t : Icc l r, F t = ((t:ℝ)^k * L - b) / M)
    (hr' : L ≠ b / r^k) (hl' : L ≠ b / l^k) :
    (F ∈ hits l r → F ∈ switches l r) ∧
      (F ∈ switches l r ↔ L ∈ Ioo (b / r^k) (b / l^k)) := by
  have hr := hl.trans_le hlr
  have hn : F ∈ hits l r → L ∈ Ioo (b / r^k) (b / l^k) := by
    rintro ⟨t, ht⟩
    rw [hf, div_eq_zero_iff, or_iff_left hm.ne', sub_eq_zero] at ht
    have ht' := hl.trans_le t.property.1
    have hp := pos_of_mul_pos_right (ht.trans_gt hb) (pow_pos ht' k).le
    refine ⟨lt_of_le_of_ne ?_ hr'.symm, lt_of_le_of_ne ?_ hl'⟩
    · rw [div_le_iff₀' (pow_pos hr _), ← ht]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'.le t.property.2 _) hp.le
    rw [le_div_iff₀' (pow_pos hl _), ← ht]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le t.property.1 _) hp.le
  have hs : L ∈ Ioo (b / r^k) (b / l^k) → F ∈ switches l r := by
    intro ht
    refine ⟨⟨⟨l, le_rfl, hlr⟩, ?_⟩, ⟨r, hlr, le_rfl⟩, ?_⟩
    · rw [hf]
      exact div_neg_of_neg_of_pos (sub_neg.mpr ((lt_div_iff₀' (pow_pos hl k)).mp ht.2)) hm
    rw [hf]
    exact div_pos (sub_pos.mpr ((div_lt_iff₀' (pow_pos hr k)).mp ht.1)) hm
  exact ⟨hs ∘ hn, fun ht => hn (switches_subset l r ht), hs⟩

end TwoTerms
section Fixed

variable [Nonempty I] [IsProbabilityMeasure q] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {μ : Measure (ChartSpace A)}
  [IsProbabilityMeasure μ] {j : I} {v u : I → ℝ} {y : ℝ}

local notation "W" => active D j v
local notation "G" => Pricing.delay D j
local notation "C₀" => Coexistence.contrast W u y
local notation "J" => entry A C₀ G k 0
local notation "B" => -entry A C₀ G 0 m 0
local notation "M" => (∑ i, anchor D W G i)

variable (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (hj : ∀ i, Ahead (D j) (D i))
  (e : TwoTerms A (Coexistence.contrast (active D j v) u y) (Pricing.delay D j) a k m)

include h hiid e

omit [Nonempty I] in
theorem TwoTerms.response_eq {z : ChartSpace A} (hz : z ∈ (chartCover A).support μ)
    (t : ℝ) : response A W G 0 u y a t m z = (t^k * J z - B) / M := by
  rw [response, e.formula h hiid hz t]
  simp [drift]

include hj

/-- Sharp switch probability with any convention at equality. The
sandwich can include an additional event of probability tending to
one, such as a simultaneous bound on the location of all roots. -/
theorem TwoTerms.transition (hl : 0 < l) (hlr : l ≤ r) (E : ℕ → Set Ω)
    (hs : ∀ᶠ x in inProbability P,
      ((∃ w ∈ Icc l r, reading D Xs v u a x w < y) ∧
        (∃ w ∈ Icc l r, y < reading D Xs v u a x w) → x.2 ∈ E x.1) ∧
      (x.2 ∈ E x.1 → ∃ w ∈ Icc l r, reading D Xs v u a x w = y)) :
    Tendsto (fun n => P.real (E n)) atTop
      (𝓝 (μ.real {z | J z ∈ Ioo (B / r^k) (B / l^k)})) := by
  have hm : 0 < M := (Pricing.fixed hiid (LogWindow.wbic horizon).basic j v hj m).mass
  obtain ⟨hr', hl'⟩ := e.thresholds h hiid hl (hl.trans_le hlr)
  let F := curve A W G u a y m l r
  have hv : ∀ᵐ z ∂μ, (F z ∈ hits l r → F z ∈ switches l r) ∧
      (F z ∈ switches l r ↔ J z ∈ Ioo (B / r^k) (B / l^k)) := by
    filter_upwards [hr', hl', (chartCover A).support_ae (h.regular hiid)] with z hz hz' hm'
    exact TwoTerms.bracket hl hlr (neg_pos.mpr e.deficit) hm
      (fun t => e.response_eq h hiid hm' t) hz hz'
  have he := measure_congr (μ := μ) (s := F ⁻¹' switches l r)
    (t := {z | J z ∈ Ioo (B / r^k) (B / l^k)}) (hv.mono fun _ hz => hz.2)
  rw [measureReal_def, ← he]
  exact crossing_limit h hiid hj e.order (Nat.cast_pos.mpr e.delay) e.below hl hlr
    (hv.mono fun _ hz => hz.1) E hs

/-- The event observes the actual posterior on one and the same
training sample at a pair of temperatures in the interval. -/
def flips (D : I → Basin q) (Xs : ℕ → Ω → X) (v u : I → ℝ) (a y l r : ℝ) (n : ℕ) :=
  {ω | (∃ w ∈ Icc l r, reading D Xs v u a (n, ω) w < y) ∧
    (∃ w ∈ Icc l r, y < reading D Xs v u a (n, ω) w)}

omit h hiid hj e [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem flips_hit {n : ℕ} {ω : Ω} (hv : ∀ i, (D i).Valid Xs (n, ω))
    (hf : ω ∈ flips D Xs v u a y l r n) :
    ∃ w ∈ Icc l r, reading D Xs v u a (n, ω) w = y := by
  obtain ⟨⟨t, ht, ht'⟩, s, hs, hs'⟩ := hf
  exact isPreconnected_Icc.intermediate_value ht hs (continuous hv v u a).continuousOn
    ⟨ht'.le, hs'.le⟩

theorem TwoTerms.switch_probability (hl : 0 < l) (hlr : l ≤ r) :
    Tendsto (fun n => P.real (flips D Xs v u a y l r n)) atTop
      (𝓝 (μ.real {z | J z ∈ Ioo (B / r^k) (B / l^k)})) := by
  refine e.transition h hiid hj hl hlr _ ?_
  filter_upwards [Coexistence.Balance.valid hiid D] with x hv
  exact ⟨id, flips_hit hv⟩

theorem TwoTerms.tie_probability (hl : 0 < l) (hlr : l ≤ r) :
    Tendsto (fun n => P.real {ω | ∃ w ∈ Icc l r, reading D Xs v u a (n, ω) w = y})
      atTop (𝓝 (μ.real {z | J z ∈ Ioo (B / r^k) (B / l^k)})) := by
  refine e.transition h hiid hj hl hlr _ ?_
  filter_upwards [Coexistence.Balance.valid hiid D] with x hv
  exact ⟨flips_hit hv, id⟩

omit h hiid hj e [MeasurableSpace Ω] [IsProbabilityMeasure q] [Nonempty I] [Fintype I] in
private theorem root_bound {b L s R ε : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hsR : s ≤ R) (he : 0 < ε) (hv : |s * L - b| < min (b / 2) (ε * (b / 2 / R))) :
    0 < L ∧ |s - b/L| < ε := by
  have hr := hs.trans_le hsR
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hv
  have hx : b/2 < s*L := by linarith [(abs_lt.mp h₁).1]
  have hp := pos_of_mul_pos_right ((half_pos hb).trans hx) hs.le
  have hl : b/2 / R < L :=
    (div_lt_iff₀' hr).mpr (hx.trans_le (mul_le_mul_of_nonneg_right hsR hp.le))
  refine ⟨hp, ?_⟩
  rw [← mul_div_cancel_right₀ s hp.ne', ← sub_div, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  exact h₂.trans (mul_lt_mul_of_pos_left hl he)

/-- Simultaneous location of *every* empirical root. The predictor
uses the finite-sample fields, with no Gaussian coupling required. -/
theorem TwoTerms.location (hl : 0 < l) (hlr : l ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ w ∈ Icc l r, reading D Xs v u a x w = y →
      0 < J (fields A Xs x.1 x.2) ∧ |w^k - B / J (fields A Xs x.1 x.2)| < ε := by
  have hm : 0 < M := (Pricing.fixed hiid (LogWindow.wbic horizon).basic j v hj m).mass
  have hb := neg_pos.mpr e.deficit
  have hr := hl.trans_le hlr
  have hd : 0 < min (B/2) (ε * (B/2 / r^k)) / M := by positivity
  have hu := uniform h hiid hj e.order (Nat.cast_pos.mpr e.delay) e.below hl hlr hd
  have hs := h.fields_mem hiid ((chartCover A).closed_support μ)
    ((chartCover A).support_ae (h.regular hiid))
  filter_upwards [hu, eventually_of_ae (p := fun x => fields A Xs x.1 x.2 ∈
    (chartCover A).support μ) (.of_forall hs)] with x hx hz w hw hw'
  have hv := hx w hw
  rw [hw', sub_self, mul_zero, zero_sub, abs_neg, e.response_eq h hiid hz, abs_div,
    abs_of_pos hm, div_lt_div_iff_of_pos_right hm] at hv
  have hw₀ := hl.trans_le hw.1
  exact root_bound hb (pow_pos hw₀ k) (pow_le_pow_left₀ hw₀.le hw.2 _) he hv

/-- At a fixed temperature the strict upper decision is given by the
upper tail of the same gain. Threshold atoms at a positive level are
automatically excluded. -/
theorem TwoTerms.decision (hw : 0 < w) :
    Tendsto (fun n => P.real {ω | y < reading D Xs v u a (n, ω) w}) atTop
      (𝓝 (μ.real {z | B / w^k < J z})) := by
  have hm : 0 < M := (Pricing.fixed hiid (LogWindow.wbic horizon).basic j v hj m).mass
  let t : Icc w w := ⟨w, le_rfl, le_rfl⟩
  let F := path D Xs v u a y m w w
  let H := curve A W G u a y m w w
  let eval (f : C(↥(Icc w w), ℝ)) := f t
  have ht := functional_limit h hiid hj e.order (Nat.cast_pos.mpr e.delay) e.below hw le_rfl
  have hv := ht.continuous_comp (g := eval) (continuous_eval_const _)
  have h₁ : μ.map (eval ∘ H) (frontier (Ioi 0)) = 0 := by
    rw [frontier_Ioi, Measure.map_apply_of_aemeasurable hv.aemeasurable_limit
      (measurableSet_singleton _)]
    have hh : ∀ᵐ z ∂μ, eval (H z) ≠ 0 := by
      filter_upwards [(chartCover A).support_ae (h.regular hiid),
        e.atomless_at h hiid (div_pos (neg_pos.mpr e.deficit) (pow_pos hw k))] with z hz hne
      change ¬ response A W G 0 u y a w m z = 0
      rw [e.response_eq h hiid hz, div_eq_zero_iff, or_iff_left hm.ne', sub_eq_zero]
      exact fun h' => hne ((eq_div_iff (pow_pos hw k).ne').mpr ((mul_comm _ _).trans h'))
    refine measure_mono_null ?_ (ae_iff.mp hh)
    exact fun _ hz hn => hn hz
  have hs : μ ((eval ∘ H) ⁻¹' Ioi 0) = μ {z | B / w^k < J z} := by
    refine measure_congr ?_
    filter_upwards [(chartCover A).support_ae (h.regular hiid)] with z hz
    change 0 < response A W G 0 u y a w m z ↔ B / w^k < J z
    rw [e.response_eq h hiid hz, div_pos_iff_of_pos_right hm, sub_pos, div_lt_iff₀' (pow_pos hw k)]
  rw [measureReal_def, ← hs]
  refine Contact.probability_transfer (U := fun n => (eval ∘ F n) ⁻¹' Ioi 0)
    ?_ (event_limit hv measurableSet_Ioi h₁)
  filter_upwards [Coexistence.Balance.valid hiid D,
    (Profile.log_top.comp (horizon (P := P))).eventually_gt_atTop 0] with x hx hn
  change 0 < F x.1 x.2 t ↔ y < reading D Xs v u a x w
  unfold F
  rw [path_apply hx, mul_pos_iff_of_pos_left
    (rpow_pos_of_pos (show 0 < log x.1 from hn) _), sub_pos]

end Fixed

end Rati.SLT.Phase.Basin.Mixed.Axis
