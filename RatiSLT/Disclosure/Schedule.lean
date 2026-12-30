/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Disclosure.Windows
import RatiSLT.Phase.PooledMarket
import RatiSLT.Phase.Recurrence
import Rati.LogicalInduction.InfraLI

/-!
# Disclosure frequency changes the singular phase boundary

Each day n a new claim is offered at an ask discount computed from
the sample prefix. The claim settles after a review date τ n. All
outstanding claims remain tradable. Arbitrary finite portfolios are
allowed. The bid includes a reserve against short sales.

If each review is itself fixed by τ and the delay stretches effective
sample size by a bounded factor, only the number of reviews per
geometric block matters. Its power and logarithmic orders shift the
two ideal thresholds of the winning basin. Daily settlement and one
review per block are the endpoints.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Dated

open LogicalInduction LogicalInduction.Imprecise Filter Real Set MeasureTheory
open Phase Phase.Frequencies SingularLearningTheory
open scoped ENNReal Topology

variable {τ : ℕ → ℕ} {D R : Pay} {r x y : ℝ}

/-- Today's discount applies only to the newly issued claim. Bids
for outstanding claims are capped at one minus the reserve R. -/
def issue (τ : ℕ → ℕ) (D : Pay) (n i : ℕ) :=
  if τ i < n then 1 else if i = n then 1 - D n else 1

def book (τ : ℕ → ℕ) (D R : Pay) : BidAskMarket ℕ ℝ where
  ask := issue τ D
  bid n i := if τ i < n then 1 else min (1 - R n) (issue τ D n i)
  bid_le_ask n i := by
    by_cases h : τ i < n
    · simp [issue, h]
    simp only [h, ite_false]
    exact min_le_right ..

/-- A single charge sequence must pay for each offer at its own
date or during the remaining holding period. -/
def Covered (τ : ℕ → ℕ) (D : Pay) :=
  ∃ e : Pay, (∀ n, 0 ≤ e n) ∧ Summable e ∧ ∀ᶠ n in atTop, D n ≤ balance τ e n n

/-- The bid reserve must be bounded away from zero eventually. -/
def PositiveReserve (R : Pay) := ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ R n

theorem book_closed (τ : ℕ → ℕ) (D R : Pay) : Closed τ (book τ D R) :=
  Eventually.of_forall fun _ _ h => by simp [book, issue, h]

theorem book_gap (hτ : ∀ n, n ≤ τ n) :
    Gap τ (book τ D R) ↔ PositiveReserve R := by
  constructor
  · rintro ⟨c, hc, he⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [he] with n hn
    have ht := lt_of_lt_of_le (Nat.lt_succ_self n) (hτ (n + 1))
    have hp := hn (n + 1) ht.le
    simp only [book, issue, ht.not_gt, Nat.succ_ne_self, ite_false, min_le_iff] at hp
    rcases hp with h|h <;> linarith
  rintro ⟨c, hc, he⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [he] with n hn i hi
  simp only [book, hi.not_gt, ite_false]
  exact (min_le_left ..).trans (sub_le_sub_left hn _)

theorem book_cover (hτ : ∀ n, n ≤ τ n) :
    Coverable τ (book τ D R) ↔ Covered τ D := by
  constructor
  · rintro ⟨e, he, hs, hc⟩
    refine ⟨e, he, hs, ?_⟩
    filter_upwards [hc] with n hn
    simpa only [book, issue, (hτ n).not_gt, ite_false, ite_true, sub_sub_cancel] using
      hn n (hτ n)
  rintro ⟨e, he, hs, hc⟩
  refine ⟨e, he, hs, ?_⟩
  filter_upwards [hc] with n hn i hi
  by_cases h : i = n
  · subst i
    simpa only [book, issue, hi.not_gt, ite_false, ite_true, sub_sub_cancel] using hn
  simp only [book, issue, hi.not_gt, h, ite_false, sub_self]
  exact Finset.sum_nonneg fun k _ => he k

theorem book_iff (hτ : ∀ n, n ≤ τ n) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ (book τ D R) ↔
      Covered τ D ∧ PositiveReserve R := by
  rw [all_iff, and_iff_right (book_closed ..), book_gap hτ, book_cover hτ]

/-- Every holding window eventually lies beyond the same small tail,
regardless of how long holdings are locked up. -/
theorem Covered.tendsto_zero (h : Covered τ D) (hd : ∀ n, 0 ≤ D n) :
    Tendsto D atTop (𝓝 0) := by
  obtain ⟨e, _, hs, hc⟩ := h
  refine tendsto_order.mpr ⟨fun _ hz => Eventually.of_forall fun _ => hz.trans_le (hd _),
    fun b hb => ?_⟩
  filter_upwards [hc, small_balance τ hs (half_pos hb)] with n hn he
  exact (hn.trans (he n)).trans_lt (half_lt_self hb)

theorem no_delay (hτ : ∀ n, n ≤ τ n) (hd : ∀ n, 0 ≤ D n)
    (h : ¬ Tendsto D atTop (𝓝 0)) (R : Pay) :
    ¬ IsBidAskLogicalInductor (live τ) payoff (buyers ℕ) (book τ D R) :=
  fun hl => h (((book_cover hτ).mp ((buyers_iff (book_closed ..)).mp hl)).tendsto_zero hd)

/-- With no bound on latency, vanishing prices of risk are sufficient.
Pick successive review dates after which the discount stays below
the next geometric threshold. The choice need not be predictable. -/
theorem some_delay_iff (hd : ∀ n, 0 ≤ D n) (hr : PositiveReserve R) :
    (∃ τ : ℕ → ℕ, (∀ n, n ≤ τ n) ∧ Monotone τ ∧ (∀ n, τ (τ n) = τ n) ∧
      IsBidAskLogicalInductor (live τ) payoff Set.univ (book τ D R)) ↔
        Tendsto D atTop (𝓝 0) := by
  constructor
  · rintro ⟨τ, ht, _, _, h⟩
    exact ((book_iff ht).mp h).1.tendsto_zero hd
  intro h
  let p (k : ℕ) := ((1 : ℝ) / 2) ^ k
  have hp (k) : 0 < p k := by unfold p; positivity
  have hx (k : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ n ≥ m, D n ≤ p (k+1) :=
    eventually_atTop.mpr (by
      obtain ⟨m, hm⟩ := eventually_atTop.mp (h.eventually_le_const (hp (k+1)))
      exact ⟨m, fun _ hi _ hj => hm _ (hi.trans hj)⟩)
  obtain ⟨t, ht, hb⟩ := extraction_forall_of_eventually hx
  have ex (n : ℕ) : ∃ k, n ≤ t k := ⟨n, ht.id_le n⟩
  let k (n : ℕ) := Nat.find (ex n)
  let τ (n : ℕ) := t (k n)
  have hl (n) : n ≤ τ n := Nat.find_spec (ex n)
  have hm : Monotone τ := fun a b hab => ht.monotone
    (Nat.find_min' (ex a) (hab.trans (hl b)))
  have hf (n) : τ (τ n) = τ n :=
    le_antisymm (ht.monotone (Nat.find_min' (ex (τ n)) (le_refl (τ n)))) (hl _)
  refine ⟨τ, hl, hm, hf, (book_iff hl).mpr ⟨?_, hr⟩⟩
  let e := Function.extend t p (fun _ => 0)
  have he (i) : e (t i) = p i := ht.injective.extend_apply _ _ _
  have hz : ∀ x ∉ Set.range t, e x = 0 :=
    fun x hh => Function.extend_apply' _ _ x hh
  have hn (i) : 0 ≤ e i := by
    by_cases hi : i ∈ Set.range t
    · obtain ⟨a, rfl⟩ := hi
      rw [he]
      exact (hp a).le
    exact (hz _ hi).ge
  refine ⟨e, hn, (ht.injective.summable_iff hz).mp ?_, ?_⟩
  · rw [show e ∘ t = p from funext he]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop (t 0)] with n h0
  refine le_trans ?_ (Finset.single_le_sum (f := e) (fun _ _ => hn _)
    (Finset.mem_Ico.mpr ⟨hl n, Nat.lt_succ_self _⟩))
  unfold τ
  rw [he]
  have hmin (i) (hi : i < k n) := lt_of_not_ge (Nat.find_min (ex n) hi)
  cases hkn : k n with
  | zero =>
    have hh := hl n
    unfold τ at hh
    rw [hkn] at hh
    exact (h0.not_ge hh).elim
  | succ i => exact hb i n (hmin i (by omega)).le

/-- All portfolios with bounded outstanding net short exposure,
including arbitrary switches between dates, have exactly the same
criterion as the original one-claim desks. -/
theorem sharp_iff (hd : ∀ n, 0 ≤ D n) :
    IsLogicalInductorStream (live id) payoff (limited id) (quotes D) ↔ Summable D := by
  rw [← isBidAskLogicalInductor_ofSharp_iff]
  apply PromptBook.limited_iff
  refine ⟨hd, Eventually.of_forall fun n => ⟨?_, ?_⟩, fun n => ⟨n, rfl, ?_⟩⟩
  · intro i hi
    simp [quotes, BidAskMarket.ofSharp, show i < n from hi]
  · intro i hi
    simp [quotes, BidAskMarket.ofSharp, (show n ≤ i from hi).not_gt, hd n]
  simp [quotes, BidAskMarket.ofSharp]

theorem covered_daily (hd : ∀ n, 0 ≤ D n) : Covered id D ↔ Summable D := by
  constructor
  · rintro ⟨e, _, hs, he⟩
    exact Basin.compare_series hd hs (by simpa [balance] using he)
  exact fun hs => ⟨D, hd, hs, Eventually.of_forall fun _ => by simp [balance]⟩

theorem covered_test (τ : ℕ → ℕ) (I : Type*) [Fintype I] :
    Basin.PriceTest I (Covered τ) where
  mono {f g A} _ h ha he := by
    obtain ⟨d, hd, hs, ht⟩ := h
    refine ⟨fun n => A * d n, fun n => mul_nonneg ha (hd n), hs.mul_left A, ?_⟩
    filter_upwards [he, ht] with n hn hn'
    rw [balance, ← Finset.mul_sum]
    exact hn.trans (mul_le_mul_of_nonneg_left hn' ha)
  sum f hf := by
    choose d hd hs ht using hf
    refine ⟨fun n => ∑ i, d i n, fun n => Finset.sum_nonneg fun _ _ => hd _ n,
      summable_sum fun i _ => hs i, ?_⟩
    filter_upwards [eventually_all.mpr ht] with n hn
    rw [balance, Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => hn i

/-- The indicator of an actual opportunity to reuse the capital. -/
def review (τ : ℕ → ℕ) (n : ℕ) : ℝ := if τ n = n then 1 else 0

theorem review_nonneg (τ : ℕ → ℕ) (n : ℕ) : 0 ≤ review τ n := by
  unfold review
  split <;> norm_num

/-- Review dates fix themselves. No monotonicity of τ is needed,
and the information at settlement can exceed that at the issue date by
any bounded factor. Exposure is exp(x k) k^(-y) up to constant factors. -/
structure Schedule (τ : ℕ → ℕ) (r x y : ℝ) : Prop where
  late : ∀ n, n ≤ τ n
  fixed : ∀ n, τ (τ n) = τ n
  stretch : ∃ b > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (τ n : ℝ) ^ r ≤ b * (n : ℝ) ^ r
  exposure : Sublevel.Exposure r (review τ) x y

theorem Covered.on_reviews (h : Covered τ D) (hd : ∀ n, 0 ≤ D n) :
    Summable (fun n => review τ n * D n) := by
  obtain ⟨e, he, hs, h⟩ := h
  refine Basin.compare_series (fun n => mul_nonneg (review_nonneg τ n) (hd n)) hs ?_
  filter_upwards [h] with n hn
  by_cases ht : τ n = n
  · simpa [balance, ht, review] using hn
  simpa [review, ht] using he n

theorem Schedule.cover (h : Schedule τ r x y) {f : Pay} (hf : ∀ n, 0 ≤ f n)
    (hs : Summable (fun n => review τ n * f n)) (he : ∀ᶠ n in atTop, D n ≤ f (τ n)) :
    Covered τ D := by
  have hp (n) := mul_nonneg (review_nonneg τ n) (hf n)
  refine ⟨_, hp, hs, ?_⟩
  filter_upwards [he] with n hn
  refine hn.trans (le_trans ?_ (Finset.single_le_sum (f := fun k => review τ k * f k)
    (fun k _ => hp k) (Finset.mem_Ico.mpr ⟨h.late n, Nat.lt_succ_self _⟩)))
  simp [review, h.fixed]

theorem Schedule.daily (hr : 0 < r) : Schedule id r r⁻¹ 0 where
  late _ := le_rfl
  fixed _ := rfl
  stretch := ⟨1, one_pos, Eventually.of_forall fun _ => by simp⟩
  exposure := by
    rw [show review id = fun _ => 1 by funext n; simp [review]]
    exact Sublevel.daily hr

section Experiments

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure X} {μ : Measure Y} {S : Set X} {W : Set Y} {K : X → ℝ} {L : Y → ℝ}
  {l m a b : ℝ}

/-- One test for arbitrary review density. A discount at an issue
is bounded by the discount of a cooler numerator at settlement, while
the denominator can only decrease. This needs no volume law for the
numerator. -/
theorem Schedule.ratio_iff (h : Schedule τ r x y) (hr : 0 < r)
    (hK : Sublevel.Data ν S K) (hL : Volume μ W L l m) (ha : 0 < a) (hb : 0 < b) :
    Covered τ (Sublevel.ratio ν S K μ W L r a b) ↔
      Sublevel.Bounded ν S K (l + x) (m - 1 + y) := by
  constructor
  · intro he
    exact (Sublevel.weighted_ratio_iff hK hL hr ha hb h.exposure (review_nonneg τ)).mp
      (he.on_reviews (fun _ => Sublevel.ratio_nonneg ..))
  intro he
  obtain ⟨c, hc, ht⟩ := h.stretch
  refine h.cover (fun _ => Sublevel.ratio_nonneg ..)
    ((Sublevel.weighted_ratio_iff hK hL hr (div_pos ha hc) hb
      h.exposure (review_nonneg τ)).mpr he) ?_
  filter_upwards [ht] with n hn
  have h' : a / c * (τ n : ℝ) ^ r ≤ a * (n : ℝ) ^ r := by
    refine (mul_le_mul_of_nonneg_left hn (div_pos ha hc).le).trans_eq ?_
    field_simp
  have hm := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_le.mpr (h.late n)) hr.le
  exact div_le_div₀ (laplace_ge ..) (decreasing hK.region hK.finite hK.measurable
    hK.nonneg (by positivity) h') (hL.positive (by positivity)) (decreasing hL.region
      hL.finite hL.measurable hL.nonneg (by positivity) (mul_le_mul_of_nonneg_left hm hb.le))

/-- The scalar population version for arbitrary finite data measures. -/
theorem Schedule.curve_iff (h : Schedule τ r x y) (hr : 0 < r)
    (hL : Volume μ W L l m) {g : Y → ℝ} (hg : Cost μ W g) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ (book τ (curve μ W g L r) R) ↔
      Sublevel.Bounded (weightedPrior μ g) W L (l + x) (m - 1 + y) ∧ PositiveReserve R := by
  have hK : Sublevel.Data (weightedPrior μ g) W L :=
    ⟨hL.region, hg.finite, hL.measurable, hL.nonneg⟩
  have he : curve μ W g L r = Sublevel.ratio (weightedPrior μ g) W L μ W L r 1 1 := by
    funext n
    rw [curve, gibbsCost_eq_ratio hL.region hg.measurable hg.nonneg, Sublevel.ratio, one_mul]
  rw [book_iff h.late, he, h.ratio_iff hr hK hL one_pos one_pos]

end Experiments

section Pooled

variable {I X Ω : Type*} [MeasurableSpace X] [Fintype X] [Nonempty X]
  [MeasurableSingletonClass X] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {ω : Ω} {u : Pay} (B C : Basin q)

theorem Schedule.part_iff (h : Schedule τ r x y) (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hl : C.loss ≤ B.loss) (hc : B.loss = C.loss → B.Compatible C r)
    {ν : Measure (Fin B.d → ℝ)} (hf : ν B.W ≠ ⊤) :
    Covered τ (B.part C ν Xs ω u r) ↔
      (B.loss = C.loss → Sublevel.Bounded ν B.W B.excess (C.lam + x) (C.m - 1 + y)) := by
  rw [← B.relative_budget C hl]
  obtain ⟨a, ha, b, hb, z, he⟩ := B.part_bounds C hw hu hl hc hf
  have hd := B.relative_data C hl hf
  have test := covered_test τ Unit
  constructor
  · intro hp
    refine (h.ratio_iff hu.pos hd C.law hb one_pos).mp
      (test.mono (fun _ => Sublevel.ratio_nonneg ..) hp (exp_pos z).le ?_)
    filter_upwards [he] with n hn
    simpa only [exp_neg, inv_mul_le_iff₀ (exp_pos _)] using hn.1
  intro hp
  exact test.mono (fun _ => B.part_nonneg ..) ((h.ratio_iff hu.pos hd C.law ha one_pos).mpr hp)
    (exp_pos z).le (he.mono fun _ hn => hn.2)

variable [Fintype I] (H : I → Basin q) (j : I) (g : ∀ i, (Fin (H i).d → ℝ) → ℝ) {v : I → ℝ}

/-- Empirical posterior pricing, arbitrary integrable nonnegative
costs, all portfolios. A gap on bids and the local tests on the
minimum-loss basins are the only conditions. -/
theorem Schedule.pooled_iff (h : Schedule τ r x y)
    (hw : Tame q Xs ω) (hu : PowerCalendar u r) (hj : Optimal (Basin.profiles H 1) j)
    (hc : ∀ i, (H i).loss = (H j).loss → (H i).Compatible (H j) r)
    (hg : ∀ i, Cost (H i).base (H i).W (g i)) (hv : ∀ i, 0 < v i) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ
      (book τ (Basin.pooledDiscounts H g v Xs ω u) R) ↔
      (∀ i, (H i).loss = (H j).loss → Sublevel.Bounded
        (weightedPrior (H i).base (g i)) (H i).W (H i).excess
        ((H j).lam + x) ((H j).m - 1 + y)) ∧ PositiveReserve R := by
  rw [book_iff h.late, Basin.pooled_test H j g (covered_test τ I) hw hu hj hc hg hv]
  exact and_congr_left' (forall_congr' fun i => h.part_iff (H i) (H j) hw hu
    (Basin.trailing_of_optimal H j hj i).loss_le (hc i) (hg i).finite)

/-- Continuous squared observables accepted by the unlimited
portfolio test, expressed as a family of ideals. -/
theorem Schedule.ideal_iff (h : Schedule τ r x y)
    (f : ∀ i, C(Fin (H i).d → ℝ, ℝ)) (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hj : Optimal (Basin.profiles H 1) j)
    (hc : ∀ i, (H i).loss = (H j).loss → (H i).Compatible (H j) r)
    (hv : ∀ i, 0 < v i) (hr : PositiveReserve R) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ
      (book τ (Basin.pooledDiscounts H (fun i => Sublevel.Region.square (f i)) v Xs ω u) R) ↔
      ∀ i, (H i).loss = (H j).loss → f i ∈
        (H i).sublevelRegion.ideal ((H j).lam + x) ((H j).m - 1 + y) := by
  exact (h.pooled_iff H j _ hw hu hj hc (fun i => (H i).sublevelRegion.cost (f i)) hv).trans
    (and_iff_left hr)

/-- A wider interval market inherits the guarantee, even if its
prices vary by claim, date or observation. -/
theorem Schedule.wider (h : Schedule τ r x y)
    (f : ∀ i, C(Fin (H i).d → ℝ, ℝ)) (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hj : Optimal (Basin.profiles H 1) j)
    (hc : ∀ i, (H i).loss = (H j).loss → (H i).Compatible (H j) r)
    (hv : ∀ i, 0 < v i) (hr : PositiveReserve R)
    (hf : ∀ i, (H i).loss = (H j).loss → f i ∈
      (H i).sublevelRegion.ideal ((H j).lam + x) ((H j).m - 1 + y))
    {M : BidAskMarket ℕ ℝ} (hm : InfraLI.Nested
      (book τ (Basin.pooledDiscounts H (fun i => Sublevel.Region.square (f i)) v Xs ω u) R) M) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ M :=
  InfraLI.isBidAskLI_of_nested hm ((h.ideal_iff H j f hw hu hj hc hv hr).mpr hf)

/-- A discount equal to a single basin’s empirical posterior mass
passes the test automatically at strictly larger loss. At a loss tie, equality of the learning
coefficient gap with the review exponent leaves a strict multiplicity
test. All positive prior masses lead to the same criterion. -/
theorem Schedule.share_iff (h : Schedule τ r x y) (i : I)
    (hw : Tame q Xs ω) (hu : PowerCalendar u r) (hj : Optimal (Basin.profiles H 1) j)
    (hc : ∀ k, (H k).loss = (H j).loss → (H k).Compatible (H j) r)
    (hv : ∀ k, 0 < v k) (hr : PositiveReserve R) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ
      (book τ (Basin.share H i v Xs ω u) R) ↔
      ((H i).loss = (H j).loss →
        (H j).lam + x < (H i).lam ∨
        (H j).lam + x = (H i).lam ∧ ((H i).m : ℝ) < (H j).m - 1 + y) := by
  classical
  rw [Basin.share_indicator, h.ideal_iff H j _ hw hu hj hc hv hr,
    ← (H i).sublevelRegion.top_threshold (H i).exponents, Ideal.eq_top_iff_one]
  constructor
  · exact fun he hl => by simpa using he i hl
  intro he k hl
  by_cases hk : k = i
  · subst k
    simpa using he hl
  rw [ite_eq_right hk]
  exact Ideal.zero_mem _

omit [Fintype X] [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q] in
/-- An event passes precisely when each component passes. -/
theorem book_report (S : Finset I) (hτ : ∀ n, n ≤ τ n)
    (hv : ∀ k, 0 < v k) (hr : PositiveReserve R) (Xs : ℕ → Ω → X) (ω : Ω) (u : Pay) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ
      (book τ (fun n => ∑ i ∈ S, Basin.share H i v Xs ω u n) R) ↔
      ∀ i ∈ S, IsBidAskLogicalInductor (live τ) payoff Set.univ
        (book τ (Basin.share H i v Xs ω u) R) := by
  simp_rw [book_iff hτ, and_iff_left hr]
  constructor
  · intro hcov i hi
    refine (covered_test τ I).mono (fun n => (Basin.share_mem H hv i Xs ω u n).1)
      hcov zero_le_one (Eventually.of_forall fun n => ?_)
    rw [one_mul]
    exact Finset.single_le_sum (f := fun i => Basin.share H i v Xs ω u n)
      (fun k _ => (Basin.share_mem H hv k Xs ω u n).1) hi
  intro hcov
  rw [show (fun n => ∑ i ∈ S, Basin.share H i v Xs ω u n) =
      (fun n => ∑ i : S, Basin.share H i v Xs ω u n) by
    ext n
    exact (Finset.sum_attach S (fun i => Basin.share H i v Xs ω u n)).symm]
  exact (covered_test τ S).sum (fun i => Basin.share H i v Xs ω u)
    fun i => hcov i i.property

/-- Any reported event, including a union of singular basins.
A single component in the report suffices to cross the boundary. -/
theorem Schedule.report_iff (h : Schedule τ r x y) (S : Finset I)
    (hw : Tame q Xs ω) (hu : PowerCalendar u r) (hj : Optimal (Basin.profiles H 1) j)
    (hc : ∀ k, (H k).loss = (H j).loss → (H k).Compatible (H j) r)
    (hv : ∀ k, 0 < v k) (hr : PositiveReserve R) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ
      (book τ (fun n => ∑ i ∈ S, Basin.share H i v Xs ω u n) R) ↔
      ∀ i ∈ S, (H i).loss = (H j).loss →
        (H j).lam + x < (H i).lam ∨
        (H j).lam + x = (H i).lam ∧ ((H i).m : ℝ) < (H j).m - 1 + y := by
  simp_rw [book_report H S h.late hv hr, fun i => h.share_iff H j i hw hu hj hc hv hr]

omit [Fintype X] in
/-- Recurrence with any positive mass rules out *every* latency
policy. There is no bound on the delay or restriction on how it is
chosen. A weak optimum in just one window is sufficient. -/
theorem recurrent [Finite X] [MeasurableSpace Ω] [Nonempty I]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a : I → ℝ} {f : X → ℝ} (ho : Basin.OnLine H a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ i, (∃ w, Optimal (Line.adjust (Basin.fixedProfile H) a w) i) →
      ∀ v : I → ℝ, (∀ k, 0 < v k) → ∀ β : ℝ, 0 < β → ∀ τ : ℕ → ℕ, (∀ n, n ≤ τ n) →
      ∀ R : Pay, ¬ IsBidAskLogicalInductor (live τ) payoff (buyers ℕ)
        (book τ (Basin.share H i v Xs ω (fun _ => β)) R) := by
  let := Fintype.ofFinite X
  filter_upwards [Basin.ae_share H hiid, ho.repeated hiid] with ω hw hh i hi v hv β hβ τ hτ R
  refine no_delay hτ (fun n => (Basin.share_mem H hv i Xs ω _ n).1) ?_ R
  intro ht
  obtain ⟨w, hw'⟩ := hi
  let U := Optimal (Line.adjust (Basin.fixedProfile H) a w)
  obtain ⟨p, ⟨φ, hp, _⟩, he⟩ :=
    ((hh β hβ (fun j => -log (v j))).supports U).mpr ⟨w, fun _ => Iff.rfl⟩
  apply ((he i).mpr hw').ne'
  refine tendsto_nhds_unique ?_ (ht.comp hp.strict.tendsto_atTop)
  exact (hp.tendsto i).congr fun k => (hw v hv (fun _ => β) (φ k) i).symm

end Pooled

/-! ## All realizable review frequencies -/

open Sublevel Asymptotics

/-- With exp(x k) k^(-y) reviews in a block the count is at least
one eventually and cannot exceed the number of dates. -/
def Feasible (r x y : ℝ) :=
  (0 < x ∨ x = 0 ∧ y ≤ 0) ∧ (x < r⁻¹ ∨ x = r⁻¹ ∧ 0 ≤ y)

theorem review_count (τ : ℕ → ℕ) (r : ℝ) (k : ℕ) :
    ∑ n ∈ Sublevel.block r k, review τ n =
      (((Sublevel.block r k).filter fun n => τ n = n).card : ℝ) := by
  simp only [review, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem Schedule.feasible (h : Schedule τ r x y) (hr : 0 < r) : Feasible r x y := by
  let f := fun k => ∑ n ∈ Sublevel.block r k, review τ n
  have hw : f =Θ[atTop] Sublevel.weight x y := h.exposure
  have hl : Sublevel.weight 0 0 =O[atTop] f := by
    obtain ⟨C, hc, he⟩ := hw.2.exists_pos
    refine IsBigO.of_bound 1 ?_
    filter_upwards [he.bound, eventually_gt_atTop 0] with k hk hn
    rw [norm_of_nonneg (Sublevel.weight_nonneg ..), norm_of_nonneg
      (show 0 ≤ f k from Finset.sum_nonneg fun _ _ => review_nonneg ..)] at hk
    have hp : 0 < Sublevel.weight x y k := by unfold Sublevel.weight; positivity
    have h1 : 0 < f k := pos_of_mul_pos_right (hp.trans_le hk) hc.le
    rw [norm_of_nonneg (Sublevel.weight_nonneg ..), norm_of_nonneg h1.le]
    unfold f at h1 ⊢
    rw [review_count] at h1 ⊢
    simp only [Sublevel.weight, zero_mul, exp_zero, neg_zero, rpow_zero, one_mul]
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp h1)
  have hu : f =O[atTop] (fun k => ((Sublevel.block r k).card : ℝ)) := by
    refine IsBigO.of_bound 1 <| Eventually.of_forall fun k => ?_
    unfold f
    rw [review_count, norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (Nat.cast_nonneg _),
      one_mul, Nat.cast_le]
    exact Finset.card_filter_le ..
  have he := weight_order.mp (hl.trans hw.1)
  have hd : (fun k => ((Sublevel.block r k).card : ℝ)) =Θ[atTop] Sublevel.weight r⁻¹ 0 := by
    unfold Sublevel.weight
    simpa only [neg_zero, rpow_zero, mul_one] using block_size hr
  exact ⟨he.imp_right fun h => ⟨h.1.symm, h.2⟩, weight_order.mp (hw.2.trans (hu.trans hd.1))⟩

namespace Design

variable {k n : ℕ}

theorem locate (hr : 0 < r) (hn : 0 < n) : ∃ k, n ∈ Sublevel.block r k := by
  have ht : Tendsto (cut r) atTop atTop := tendsto_nat_ceil_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (inv_pos.mpr hr)))
  have he : ∃ k, n < cut r k := (ht.eventually_gt_atTop n).exists
  have hi := Nat.find_spec he
  generalize hk : Nat.find he = k at hi
  cases k with
  | zero => simp [cut] at hi; omega
  | succ k =>
    exact ⟨k, Finset.mem_Ico.mpr ⟨le_of_not_gt (Nat.find_min he (by omega : k < Nat.find he)),
      hi⟩⟩

def stage (hr : 0 < r) (n : ℕ) :=
  if h : 0 < n then (locate hr h).choose else 0

theorem stage_eq (hr : 0 < r) (hn : n ∈ Sublevel.block r k) : stage hr n = k := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
  have hc : 1 ≤ cut r k := by
    have := cut_mono hr (Nat.zero_le k)
    simpa [cut] using this
  have hp : 0 < n := hc.trans hl
  have hs : n ∈ Sublevel.block r (stage hr n) := by
    rw [stage, dite_eq_left hp]
    exact (locate hr hp).choose_spec
  obtain ⟨hl', hu'⟩ := Finset.mem_Ico.mp hs
  exact le_antisymm (le_of_not_gt fun h => hu.not_ge ((cut_mono hr h).trans hl'))
    (le_of_not_gt fun h => hu'.not_ge ((cut_mono hr h).trans hl))

/-- Use the last N dates of each block, rounding up to one
review on a nonempty block and saturating at daily settlement. -/
def dates (hr : 0 < r) (N : ℕ → ℕ) (n : ℕ) :=
  if n = 0 then 0 else max n (cut r (stage hr n + 1) - max 1 (N (stage hr n)))

theorem dates_eq (hr : 0 < r) (N : ℕ → ℕ) (hn : n ∈ Sublevel.block r k) :
    dates hr N n = max n (cut r (k + 1) - max 1 (N k)) := by
  have hp : 0 < n := by
    have he := (cut_mono hr (Nat.zero_le k)).trans (Finset.mem_Ico.mp hn).1
    exact (show 1 ≤ n by simpa [cut] using he)
  rw [dates, ite_eq_right hp.ne', stage_eq hr hn]

theorem dates_mem (hr : 0 < r) (N : ℕ → ℕ) (hn : n ∈ Sublevel.block r k) :
    dates hr N n ∈ Sublevel.block r k := by
  rw [dates_eq hr N hn]
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
  exact Finset.mem_Ico.mpr ⟨hl.trans (le_max_left ..), by omega⟩

theorem count (hr : 0 < r) (N : ℕ → ℕ) (k : ℕ) :
    ∑ n ∈ Sublevel.block r k, review (dates hr N) n =
      (↑(min (Sublevel.block r k).card (max 1 (N k))) : ℝ) := by
  have he : ((Sublevel.block r k).filter fun n => dates hr N n = n) =
      Finset.Ico (max (cut r k) (cut r (k + 1) - max 1 (N k))) (cut r (k + 1)) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hn, hp⟩
      rw [dates_eq hr N hn] at hp
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
      omega
    rintro ⟨hl, hu⟩
    have hn : n ∈ Sublevel.block r k := Finset.mem_Ico.mpr ⟨by omega, hu⟩
    exact ⟨hn, by rw [dates_eq hr N hn]; omega⟩
  rw [review_count, he, Sublevel.block, Nat.card_Ico, Nat.card_Ico, Nat.cast_inj]
  omega

def capacity (x y : ℝ) (k : ℕ) := ⌈Sublevel.weight x y k⌉₊

theorem exposure (hr : 0 < r) (h : Feasible r x y) :
    Exposure r (review (dates hr (capacity x y))) x y := by
  have hl : ∀ᶠ k in atTop, 1 ≤ Sublevel.weight x y k := by
    have he := weight_le (a := 0) (b := 0) (s := x) (t := y)
      (h.1.imp_right fun e => ⟨e.1.symm, e.2⟩)
    simpa [Sublevel.weight] using he
  have hu : Sublevel.weight x y =O[atTop]
      (fun k => ((Sublevel.block r k).card : ℝ)) := by
    refine (weight_order.mpr h.2).trans ?_
    unfold Sublevel.weight
    simpa only [neg_zero, rpow_zero, mul_one] using (block_size hr).2
  obtain ⟨A, ha, he⟩ := hu.exists_pos
  unfold Exposure
  simp only [count]
  constructor
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [hl] with k hk
    rw [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (Sublevel.weight_nonneg ..),
      Nat.cast_min, Nat.cast_max, Nat.cast_one]
    refine (min_le_right ..).trans (max_le ?_ ?_)
    · linarith
    unfold capacity
    linarith [Nat.ceil_lt_add_one (Sublevel.weight_nonneg x y k)]
  refine IsBigO.of_bound (max A 1) ?_
  filter_upwards [he.bound] with k hk
  rw [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (Sublevel.weight_nonneg ..)] at hk
  rw [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (Sublevel.weight_nonneg ..),
    Nat.cast_min, Nat.cast_max]
  rcases le_total ((Sublevel.block r k).card : ℝ) (max (↑(1 : ℕ) : ℝ) (capacity x y k : ℝ))
    with h'|h'
  · rw [min_eq_left h']
    exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  rw [min_eq_right h']
  exact ((Nat.le_ceil (Sublevel.weight x y k)).trans (le_max_right ..)).trans
    (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg _) (le_max_right ..)) (le_max_right ..))

/-- A deterministic realization including the two logarithmic
endpoints. It depends only on the requested calendar orders. -/
theorem realize (hr : 0 < r) (h : Feasible r x y) :
    Schedule (dates hr (capacity x y)) r x y := by
  let N := capacity x y
  refine ⟨?_, ?_, ⟨exp 1, exp_pos _, ?_⟩, exposure hr h⟩
  · intro n
    rw [dates]
    split <;> omega
  · intro n
    rcases Nat.eq_zero_or_pos n with hn|hn
    · simp [hn, dates]
    obtain ⟨k, hk⟩ := locate hr hn
    rw [dates_eq hr N (dates_mem hr N hk), dates_eq hr N hk]
    exact max_eq_left (le_max_right ..)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k, hk⟩ := locate hr hn
  exact (block_range hr (dates_mem hr N hk)).2.trans
    (mul_le_mul_of_nonneg_left (block_range hr hk).1 (exp_pos _).le)

end Design

/-- Precisely the attainable shifts of the ideal criterion. -/
theorem schedule_iff (hr : 0 < r) : (∃ τ, Schedule τ r x y) ↔ Feasible r x y :=
  ⟨fun ⟨_, h⟩ => h.feasible hr, fun h => ⟨_, Design.realize hr h⟩⟩

end Rati.SLT.Disclosure.Dated
