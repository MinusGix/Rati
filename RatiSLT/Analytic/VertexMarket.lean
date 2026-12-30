/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Tempering
import RatiSLT.Phase.Dominance
import RatiSLT.Disclosure.Critical

/-!
# Markets above the square-root scale

At nβ comparable to n^r with 1 / 2 < r < 1 the empirical likelihood
can overwhelm *any* RLCT difference. Test each minimum-loss reference
against its own local champion. These tests suffice for any family.
They are necessary for every vertex of the tied log likelihoods, so
the answer is exact whenever all tied references are vertices.

For necessity use entire geometric blocks of dates won by one
reference. Even an irregular cost can be tested on that subsequence.
The result is simultaneous over positive prior weights, power calendars
of the given exponent, and every review policy with given or varying
exposure. No power law for the numerator is required.
-/

noncomputable section
namespace Rati.SLT.Phase

open MeasureTheory Filter Real Set SingularLearningTheory Disclosure Disclosure.Dated
open LogicalInduction LogicalInduction.Imprecise Frequencies
open scoped ENNReal Topology Filter

variable {X Ω I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {ω : Ω} {u : Pay} {r x y : ℝ} {τ : ℕ → ℕ}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace Basin

variable [Fintype I] {H : I → Basin q} {j : I}

open Sublevel in
/-- Blocks entirely won by the indicated reference, including
the first date of the next block. -/
def won (H : I → Basin q) (j : I) (r : ℝ) (k : ℕ) :=
  lead H j (cut r k) (cut r (k + 1))

open Sublevel in
theorem Vertex.won_blocks [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (hj : Vertex H j) (hr : 0 < r) : Stream.FrequentBlocks q (won H j r) := by
  obtain ⟨Ω', mΩ', Q, hQ, Z, h⟩ := joint H j one_pos (Stream.iid q)
    (fun _ => Integrable.of_finite) (fun _ => Walk.finite_lp _ _)
  have ht : Tendsto (cut r) atTop atTop := tendsto_nat_ceil_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (inv_pos.mpr hr)))
  refine h.frequentBlocks one_pos hj (fun i => (H i).residual_tight one_pos (Stream.iid q))
    _ _ ht (show 0 < exp r⁻¹ + 1 by positivity) ?_
  filter_upwards [ht.eventually_ge_atTop 1] with k hk
  refine ⟨cut_mono hr (Nat.le_succ _), (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_⟩
  rw [Nat.cast_succ, mul_add, mul_one, add_comm _ r⁻¹, exp_add, add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le)
    (by exact_mod_cast hk)

omit [IsProbabilityMeasure P] in
/-- Whole blocks continue to detect divergent budgets. The exceptional
set depends on the cost measure and exponent, but not the exposure. -/
theorem Vertex.recovery [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (hj : Vertex H j) (hr : 0 < r) (hiid : IsIIDSample q Xs P)
    {W : Type*} [MeasurableSpace W] {ν : Measure W} {S : Set W} {K : W → ℝ}
    (h : Sublevel.Data ν S K) :
    ∀ᵐ ω ∂P, Sublevel.Data.Recovers ν S K (Stream.mark (won H j r) (fun n => Xs n ω)) := by
  exact (Stream.preserving hiid).quasiMeasurePreserving.ae
    (h.recovers_ae (Stream.mark_nonneg _) (fun _ => (hj.won_blocks hr).infinite))

/-- A path on which the local empirical free energy admits the precise
tempered expansion and represents positive evidence. -/
structure PowerPath (B : Basin q) (Xs : ℕ → Ω → X) (ω : Ω) : Prop where
  tempering : ∀ (u : Pay) (r : ℝ), PowerCalendar u r →
    B.Tempering Xs (Filter.map (fun n => (n, ω)) atTop) (fun x => u x.1)
  pos : ∀ n β, 0 < evidence B.p B.W B.φ β Xs n ω

theorem power_path [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, B.PowerPath Xs ω := by
  filter_upwards [B.ae_tempering hiid, ae_all_iff.mpr fun n =>
    ae_regular B.standing B.prior B.zeroSet hiid n] with ω hw he
  exact ⟨fun u _ hu => hw (fun x => u x.1) 0 hu.log_limit hu.diverges,
    fun n β => (he n β).2⟩

section
omit [MeasurableSpace Ω]
variable {B C : Basin q}

/-- Center at the empirical fit, even for schedules chosen from the
same trajectory. The log coefficient is rescaled by r. -/
theorem PowerPath.centered (hb : B.PowerPath Xs ω) (hu : PowerCalendar u r) :
    Tendsto (fun n => (B.energy (u n) Xs (n, ω) - u n * (n * B.fit Xs (n, ω))) / log n)
      atTop (𝓝 (B.lam * r)) := by
  have he := tendsto_map'_iff.mp (hb.tempering u r hu).energy_limit
  have hl := hu.log_scale
  have hh := (Profile.log_div.comp (tendsto_log_atTop.comp hu.diverges)).mul hl
  have ht := ((he.div_atTop Profile.log_top).add (hl.const_mul B.lam)).sub
    (hh.const_mul ((B.m : ℝ) - 1))
  simp only [zero_mul, mul_zero, zero_add, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hu.diverges.eventually_gt_atTop 1] with n hn
  have hp := one_pos.trans hn
  simp only [Function.comp_def, approximation, laplaceScale,
    log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos (log_pos hn) _).ne',
    log_rpow hp, log_rpow (log_pos hn), div_mul_div_cancel₀ (log_pos hn).ne']
  ring

/-- In fact the empirical gap overwhelms an arbitrary log penalty.
In particular no fixed prior weight can obstruct the comparisons. -/
theorem PowerPath.beats (hb : B.PowerPath Xs ω) (hc : C.PowerPath Xs ω)
    (hu : PowerCalendar u r) (hr : 1 / 2 < r) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) ≤ Walk.sum (B.contrast C) Xs n ω →
      M * log n ≤ C.energy (u n) Xs (n, ω) - B.energy (u n) Xs (n, ω) := by
  have hd := (hu.sqrt_top hr).atTop_add ((hc.centered hu).sub (hb.centered hu))
  filter_upwards [hd.eventually_ge_atTop M, Profile.log_top.eventually_gt_atTop 0,
    hu.positive] with n hn hlog hp hlead
  rw [← sub_div, ← add_div, le_div_iff₀ hlog] at hn
  unfold Walk.sum at hlead
  rw [contrast_sum] at hlead
  linarith [mul_le_mul_of_nonneg_left hlead hp.le]

theorem PowerPath.dominates (hb : B.PowerPath Xs ω) (hc : C.PowerPath Xs ω)
    (hu : PowerCalendar u r) (hr : 1 / 2 < r) :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) ≤ Walk.sum (B.contrast C) Xs n ω →
      evidence C.p C.W C.φ (u n) Xs n ω ≤ evidence B.p B.W B.φ (u n) Xs n ω := by
  filter_upwards [hb.beats hc hu hr 0] with n hn hlead
  rw [← log_le_log_iff (hc.pos ..) (hb.pos ..)]
  have he := hn hlead
  simp only [energy, freeEnergy, zero_mul, sub_nonneg, neg_le_neg_iff] at he
  exact he

end

section
omit [MeasurableSpace Ω]
variable (H : I → Basin q) (g : ∀ i, (Fin (H i).d → ℝ) → ℝ) {v : I → ℝ}

/-- Separate the nonnegative contributions before choosing a different
denominator for each reference class. -/
def piece (i : I) (v : I → ℝ) (Xs : ℕ → Ω → X) (ω : Ω) (u : Pay) : Pay :=
  fun n => (H i).charged (g i) (u n) Xs n ω / pooledEvidence H v (u n) Xs n ω

omit [IsProbabilityMeasure q] in
theorem piece_nonneg (hg : ∀ i, Cost (H i).base (H i).W (g i)) (hv : ∀ i, 0 < v i)
    (i : I) (Xs : ℕ → Ω → X) (ω : Ω) (u : Pay) (n : ℕ) : 0 ≤ piece H g i v Xs ω u n := by
  refine div_nonneg ((H i).charged_nonneg (hg i) ..)
    (Finset.sum_nonneg fun k _ => mul_nonneg (hv k).le ?_)
  exact setIntegral_nonneg (H k).standing.compact.measurableSet fun w hw =>
    mul_nonneg (exp_pos _).le ((H k).prior.nonneg hw)

omit [IsProbabilityMeasure q] in
theorem pieces (hg : ∀ i, Cost (H i).base (H i).W (g i)) (hv : ∀ i, 0 < v i)
    {Q : Pay → Prop} (test : PriceTest I Q) :
    Q (pooledDiscounts H g v Xs ω u) ↔ ∀ i, Q (piece H g i v Xs ω u) := by
  refine test.positive_mix hv (pooledDiscounts_nonneg H g hg hv Xs ω u)
    (fun i => piece_nonneg H g hg hv i Xs ω u) (Eventually.of_forall fun n => ?_)
  simp only [piece, pooledDiscounts, ← mul_div_assoc, ← Finset.sum_div]

variable [Fintype X] [Nonempty X] [MeasurableSingletonClass X]

theorem piece_eq (i j : I) (hw : Tame q Xs ω) (hg : ∀ i, Cost (H i).base (H i).W (g i))
    (v : I → ℝ) (u : Pay) (r : ℝ) {n : ℕ} (hn : 0 < n) :
    piece H g i v Xs ω u n =
      (H i).part (H j) (weightedPrior (H i).base (g i)) Xs ω u r n /
        mix H j (fun k => (H k).base) v Xs ω u r n := by
  simp only [mix, fun k => (H k).part_base (H j) hw u r hn,
    (H i).part_charged (H j) hw (hg i) u r hn, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ ((H j).normalizer_pos Xs ω u r n).ne']
  rfl

theorem mix_floor (j : I) (hw : Tame q Xs ω) (hu : PowerCalendar u r) (hv : ∀ i, 0 < v i) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ mix H j (fun i => (H i).base) v Xs ω u r n := by
  obtain ⟨c, hp, he⟩ := (H j).positive_part hw hu
  refine ⟨v j * c, mul_pos (hv j) hp, ?_⟩
  filter_upwards [he] with n hn
  refine (mul_le_mul_of_nonneg_left hn (hv j).le).trans ?_
  exact Finset.single_le_sum (f := fun i => v i * (H i).part (H j) (H i).base Xs ω u r n)
    (fun i _ => mul_nonneg (hv i).le (part_nonneg ..)) (Finset.mem_univ j)

/-- Normalize by any other basin. On the upper side the empirical
denominator only helps, even for a reference in the interior. -/
theorem piece_covered (i j : I) (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (ht : Schedule τ r x y) (hv : ∀ i, 0 < v i) (hg : ∀ i, Cost (H i).base (H i).W (g i))
    (hl : (H j).loss ≤ (H i).loss)
    (hc : (H i).loss = (H j).loss → (H i).Compatible (H j) r)
    (hs : (H i).loss = (H j).loss → Sublevel.Bounded (weightedPrior (H i).base (g i))
      (H i).W (H i).excess ((H j).lam + x) ((H j).m - 1 + y)) :
    Covered τ (piece H g i v Xs ω u) := by
  obtain ⟨c, hc', he⟩ := mix_floor H j hw hu hv
  refine (covered_test τ I).mono (piece_nonneg H g hg hv i Xs ω u)
    ((ht.part_iff (H i) (H j) hw hu hl hc (hg i).finite).mpr hs) (inv_pos.mpr hc').le ?_
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn'
  rw [piece_eq H g i j hw hg v u r hn', inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (part_nonneg ..) hc' hn

/-- At one date every distinct minimum-loss competitor trails by at
least a square root in cumulative reference log likelihood. -/
def leads (j : I) (Xs : ℕ → Ω → X) (ω : Ω) (n : ℕ) : Prop :=
  ∀ i ∈ rivals H j, √(n : ℝ) ≤ Walk.sum ((H j).contrast (H i)) Xs n ω

variable {H}

theorem Visible.part_cap (hj : Visible H j) (hw : Tame q Xs ω)
    (hp : ∀ i, (H i).PowerPath Xs ω) (hu : PowerCalendar u r) (hr : 1 / 2 < r) (i : I) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, leads H j Xs ω n →
      (H i).part (H j) (H i).base Xs ω u r n ≤ M := by
  obtain ⟨hl, _, ht⟩ := (visible_iff H j).mp hj
  by_cases hi : i ∈ rivals H j
  · obtain ⟨M, hM, hm⟩ := (H j).bounded_part (H j) hw hu
      (.inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩) (fun _ => .inr EventuallyEq.rfl)
    refine ⟨M, hM, ?_⟩
    filter_upwards [hm, (hp j).dominates (hp i) hu hr, eventually_gt_atTop 0] with n hn he hn' h
    rw [(H i).part_base (H j) hw u r hn']
    rw [(H j).part_base (H j) hw u r hn'] at hn
    exact le_trans (div_le_div_of_nonneg_right (he (h i hi))
      ((H j).normalizer_pos Xs ω u r n).le) hn
  have hc (he : (H i).loss = (H j).loss) : (H j).reference =ᵐ[q] (H i).reference :=
    Classical.byContradiction fun h => hi ((mem_rivals j i).mpr ⟨he, h⟩)
  have ho : (H i).Trailing (H j) := (hl i).lt_or_eq.imp_right fun h =>
    ⟨h, ht i h (hc h.symm)⟩
  obtain ⟨M, hM, hm⟩ := (H i).bounded_part (H j) hw hu ho (fun he => .inr (hc he).symm)
  exact ⟨M, hM, hm.mono fun _ hn _ => hn⟩

/-- On the winning blocks all reference classes together cost at most
a fixed multiple of the champion's evidence scale. -/
theorem Visible.mix_cap (hj : Visible H j) (hw : Tame q Xs ω)
    (hp : ∀ i, (H i).PowerPath Xs ω) (hu : PowerCalendar u r) (hr : 1 / 2 < r)
    (hv : ∀ i, 0 < v i) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, leads H j Xs ω n →
      mix H j (fun i => (H i).base) v Xs ω u r n ≤ M := by
  choose M hm he using hj.part_cap hw hp hu hr
  refine ⟨∑ i, v i * M i, Finset.sum_pos (fun i _ => mul_pos (hv i) (hm i))
    ⟨j, Finset.mem_univ _⟩, ?_⟩
  filter_upwards [eventually_all.mpr he] with n hn h
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i h) (hv i).le

/-- Test one charge against its own visible reference. Restrict to
reviews on won blocks to obtain the converse. -/
theorem Visible.piece_iff (hj : Visible H j) (hw : Tame q Xs ω)
    (hp : ∀ i, (H i).PowerPath Xs ω) (hu : PowerCalendar u r) (hr : 1 / 2 < r)
    (ht : Schedule τ r x y) (hv : ∀ i, 0 < v i) (hg : ∀ i, Cost (H i).base (H i).W (g i))
    (i : I) (hi : (H i).reference =ᵐ[q] (H j).reference)
    (hz : Sublevel.Data.Recovers (weightedPrior (H i).base (g i)) (H i).W (H i).excess
      (Stream.mark (won H j r) (fun k => Xs k ω))) :
    Covered τ (piece H g i v Xs ω u) ↔
      Sublevel.Bounded (weightedPrior (H i).base (g i)) (H i).W (H i).excess
        ((H j).lam + x) ((H j).m - 1 + y) := by
  have he := (H i).loss_eq_of_reference (H j) hi
  have hc : (H i).loss = (H j).loss → (H i).Compatible (H j) r := fun _ => .inr hi
  refine ⟨fun hs => ?_, fun hb => piece_covered H g i j hw hu ht hv hg he.ge hc (fun _ => hb)⟩
  obtain ⟨c, hpos, hlo⟩ := mix_floor H j hw hu hv
  obtain ⟨M, hM, hhi⟩ := hj.mix_cap hw hp hu hr hv
  obtain ⟨_, _, b, hb, L, hb'⟩ := (H i).part_bounds (H j) hw hu he.ge hc (hg i).finite
  have hrel : (H i).relativeLoss (H j) = (H i).excess := by
    funext w
    simp only [relativeLoss, he, sub_self, add_zero]
  rw [hrel] at hb'
  let z := Stream.mark (won H j r) (fun k => Xs k ω)
  let f := fun n => z (Design.stage hu.pos n)
  have hn (k) : 0 ≤ z k := Stream.mark_nonneg _ _ k
  have hf (k n) (h : n ∈ Sublevel.block r k) : f n = z k := congrArg z (Design.stage_eq hu.pos h)
  have hd := piece_nonneg H g hg hv i Xs ω u
  apply hz _ _ _ (mul_pos hb (exp_pos 1))
  apply (Sublevel.block_comparison ((H i).weighted_data (hg i)) (H j).law hu.pos hb one_pos
    ht.exposure (review_nonneg τ) hn hf (fun _ => hn _)).1
  refine compare_series (fun n => mul_nonneg (review_nonneg τ n)
    (mul_nonneg (hn _) (Sublevel.ratio_nonneg ..)))
    ((hs.on_reviews hd).mul_left (exp L * M)) ?_
  filter_upwards [hlo, hhi, hb', eventually_gt_atTop 0] with n hl hh hn' hp'
  rw [mul_left_comm (exp L * M)]
  apply mul_le_mul_of_nonneg_left _ (review_nonneg τ n)
  obtain ⟨k, hk⟩ := Design.locate hu.pos hp'
  rw [hf k n hk]
  by_cases hwin : (fun l => Xs l ω) ∈ won H j r k
  · have hlead : leads H j Xs ω n := hwin n
      ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
    rw [show z k = 1 by simp [z, Stream.mark, hwin], one_mul, mul_assoc]
    apply (inv_mul_le_iff₀ (exp_pos L)).mp
    rw [← exp_neg]
    refine hn'.1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hh hlead) (hd n)))
    rw [piece_eq H g i j hw hg v u r hp', mul_div_cancel₀ _ (hpos.trans_le hl).ne']
  rw [show z k = 0 by simp [z, Stream.mark, hwin], zero_mul]
  exact mul_nonneg (mul_nonneg (exp_pos _).le hM.le) (hd n)

end

variable [Finite X] [Nonempty X] [MeasurableSingletonClass X]
  (H : I → Basin q) (g : ∀ i, (Fin (H i).d → ℝ) → ℝ)

/-- The local test uses the champion of each reference class. -/
def vertexBudgets (x y : ℝ) :=
  ∀ j, Visible H j → ∀ i, (H i).reference =ᵐ[q] (H j).reference →
    Sublevel.Bounded (weightedPrior (H i).base (g i)) (H i).W (H i).excess
      ((H j).lam + x) ((H j).m - 1 + y)

/-- Exact test per contribution as soon as its log likelihood is
represented by a visible component, regardless of interior references
elsewhere in the model. -/
theorem visible_pieces (hiid : IsIIDSample q Xs P) (hr : 1 / 2 < r)
    (hg : ∀ i, Cost (H i).base (H i).W (g i)) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ u : Pay, PowerCalendar u r →
      ∀ (τ : ℕ → ℕ) (x y : ℝ), Schedule τ r x y →
      ∀ j, Visible H j → ∀ i, (H i).reference =ᵐ[q] (H j).reference →
        (Covered τ (piece H g i v Xs ω u) ↔
          Sublevel.Bounded (weightedPrior (H i).base (g i)) (H i).W (H i).excess
            ((H j).lam + x) ((H j).m - 1 + y)) := by
  let := Fintype.ofFinite X
  have hz := ae_all_iff.mpr fun j : {j // Visible H j} => ae_all_iff.mpr fun i =>
    j.property.2.recovery (by linarith : 0 < r) hiid ((H i).weighted_data (hg i))
  filter_upwards [tame hiid, ae_all_iff.mpr fun i => (H i).power_path hiid, hz]
    with ω hw hp he v hv u hu τ x y ht j hj i hi
  exact hj.piece_iff g hw hp hu hr ht hv hg i hi (he ⟨j, hj⟩ i)

/-- The criterion still permits interior references as long as their
charges are already covered at their *own* scale. -/
theorem mixed_review_ae (hiid : IsIIDSample q Xs P) (hr : 1 / 2 < r)
    (hg : ∀ i, Cost (H i).base (H i).W (g i)) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ u : Pay, PowerCalendar u r →
      ∀ (τ : ℕ → ℕ) (x y : ℝ), Schedule τ r x y →
      (∀ i, (∀ k, (H i).loss ≤ (H k).loss) →
        (∃ j, Visible H j ∧ (H i).reference =ᵐ[q] (H j).reference) ∨
          Sublevel.Bounded (weightedPrior (H i).base (g i)) (H i).W (H i).excess
            ((H i).lam + x) ((H i).m - 1 + y)) →
      ∀ R : Pay, IsBidAskLogicalInductor (live τ) payoff Set.univ
        (book τ (pooledDiscounts H g v Xs ω u) R) ↔
        vertexBudgets H g x y ∧ PositiveReserve R := by
  let := Fintype.ofFinite X
  filter_upwards [tame hiid, visible_pieces H g hiid hr hg]
    with ω hw he v hv u hu τ x y ht hp R
  rw [book_iff ht.late, pieces H g hg hv (covered_test τ I)]
  refine and_congr_left' ⟨fun hs j hj i hi =>
    (he v hv u hu τ x y ht j hj i hi).mp (hs i), fun hs i => ?_⟩
  by_cases hl : ∀ k, (H i).loss ≤ (H k).loss
  · rcases hp i hl with ⟨j, hj, hi⟩|hi
    · exact (he v hv u hu τ x y ht j hj i hi).mpr (hs j hj i hi)
    exact piece_covered H g i i hw hu ht hv hg le_rfl
      (fun _ => .inr EventuallyEq.rfl) (fun _ => hi)
  push Not at hl
  obtain ⟨j, hj⟩ := hl
  exact piece_covered H g i j hw hu ht hv hg hj.le
    (fun h => (hj.ne' h).elim) (fun h => (hj.ne' h).elim)

/-- **Supercritical review law.** One test per minimum-loss reference
class. Arbitrarily many components can share a reference, a penalty,
or both. No restriction on singularities with strictly larger loss. -/
theorem vertex_review_ae (hiid : IsIIDSample q Xs P) (hr : 1 / 2 < r)
    (hg : ∀ i, Cost (H i).base (H i).W (g i))
    (hj : ∀ i, (∀ k, (H i).loss ≤ (H k).loss) → Vertex H i) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ u : Pay, PowerCalendar u r →
      ∀ (τ : ℕ → ℕ) (x y : ℝ), Schedule τ r x y →
      ∀ R : Pay, IsBidAskLogicalInductor (live τ) payoff Set.univ
        (book τ (pooledDiscounts H g v Xs ω u) R) ↔
        vertexBudgets H g x y ∧ PositiveReserve R := by
  filter_upwards [mixed_review_ae H g hiid hr hg] with ω hw v hv u hu τ x y ht
  apply hw v hv u hu τ x y ht
  intro i hi
  obtain ⟨j, h, he⟩ := visible_representative H hj i hi
  exact .inl ⟨j, h, he.symm⟩

theorem vertex_daily_ae (hiid : IsIIDSample q Xs P) (hr : 1 / 2 < r)
    (hg : ∀ i, Cost (H i).base (H i).W (g i))
    (hj : ∀ i, (∀ k, (H i).loss ≤ (H k).loss) → Vertex H i) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ u : Pay, PowerCalendar u r →
      Boundary (pooledDiscounts H g v Xs ω u) (¬ vertexBudgets H g r⁻¹ 0) := by
  have hp : PositiveReserve (fun _ => 1) := ⟨1, one_pos, Eventually.of_forall fun _ => le_rfl⟩
  filter_upwards [vertex_review_ae H g hiid hr hg hj] with ω hw v hv u hu
  have hd := pooledDiscounts_nonneg H g hg hv Xs ω u
  have he := hw v hv u hu id r⁻¹ 0 (Schedule.daily hu.pos) (fun _ => 1)
  rw [book_iff (τ := id) (fun _ => le_rfl), covered_daily hd, and_iff_left hp, and_iff_left hp]
    at he
  exact (Disclosure.boundary_iff hd).mpr (not_congr he)

/-! ## Recurring posterior distributions over growing windows -/

section
omit [MeasurableSpace Ω]
variable {B C : Basin q} {H} {v : I → ℝ} {l : Filter ℕ}

/-- Coexistence requires identity on the support and both pole data. -/
def SamePhase (B C : Basin q) : Prop :=
  B.reference =ᵐ[q] C.reference ∧ B.lam = C.lam ∧ B.m = C.m

omit [Finite X] [Nonempty X] [MeasurableSingletonClass X] in
theorem PowerPath.tied (hb : B.PowerPath Xs ω) (hc : C.PowerPath Xs ω)
    (hu : PowerCalendar u r) (hf : ∀ n, B.fit Xs (n, ω) = C.fit Xs (n, ω))
    (hl : B.lam = C.lam) :
    Tendsto (fun n => C.energy (u n) Xs (n, ω) - B.energy (u n) Xs (n, ω) -
      (B.m - (C.m : ℝ)) * log (log (n * u n))) atTop (𝓝 (log B.amplitude - log C.amplitude)) := by
  have he := (tendsto_map'_iff.mp (hc.tempering u r hu).energy_limit).sub
    (tendsto_map'_iff.mp (hb.tempering u r hu).energy_limit)
  rw [neg_sub_neg] at he
  refine he.congr' ?_
  filter_upwards [hu.diverges.eventually_gt_atTop 1] with n hn
  have hp := one_pos.trans hn
  simp only [Function.comp_def, approximation, laplaceScale, hf, hl,
    log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos (log_pos hn) _).ne',
    log_rpow hp, log_rpow (log_pos hn)]
  ring

omit [MeasurableSingletonClass X] [IsProbabilityMeasure q] in
theorem same_fit [Fintype X] (hw : Tame q Xs ω) (he : B.reference =ᵐ[q] C.reference) (n : ℕ) :
    B.fit Xs (n, ω) = C.fit Xs (n, ω) :=
  congrArg (fun z : ℝ => -z / n) (Finset.sum_congr (s₁ := Finset.range n) rfl
    fun i _ => ae_iff_of_countable.mp he _ (hw.support i))

omit [MeasurableSingletonClass X] in
/-- Strict empirical ordering at every sublinear power for better
loss or a better penalty at a common reference. -/
theorem PowerPath.wins [Fintype X] (hb : B.PowerPath Xs ω) (hc : C.PowerPath Xs ω)
    (hw : Tame q Xs ω) (hu : PowerCalendar u r) (h : B.Wins C) :
    Tendsto (fun n => C.energy (u n) Xs (n, ω) - B.energy (u n) Xs (n, ω)) atTop atTop := by
  rcases h with h|⟨_, he, h|⟨hl, h⟩⟩
  · have hs (D : Basin q) (hd : D.PowerPath Xs ω) :=
      tendsto_map'_iff.mp ((hd.tempering u r hu).energy_scale (tendsto_map' (D.fit_limit hw)))
    refine Profile.gap_of_linear hu.diverges ?_ (sub_pos.mpr h)
    simpa only [Function.comp_def, sub_div] using (hs C hc).sub (hs B hb)
  · refine Profile.gap_of_linear Profile.log_top ?_
      (sub_pos.mpr (mul_lt_mul_of_pos_right h hu.pos))
    refine ((hc.centered hu).sub (hb.centered hu)).congr fun n => ?_
    rw [same_fit hw he]
    ring
  have ht := ((tendsto_log_atTop.comp (tendsto_log_atTop.comp hu.diverges)).const_mul_atTop
    (sub_pos.mpr (Nat.cast_lt (α := ℝ) |>.mpr h))).atTop_add
      (hb.tied hc hu (same_fit hw he) hl)
  exact ht.congr fun n => by simp only [Function.comp_def]; ring

open scoped Classical in
/-- A class member contributes its prior mass times the leading
Laplace constant. This uses the actual prior in its own dimension. -/
def vertexWeight (H : I → Basin q) (j : I) (v : I → ℝ) (i : I) :=
  if (H j).SamePhase (H i) then v i * (H i).amplitude else 0

def vertexMass (H : I → Basin q) (j : I) (v : I → ℝ) (i : I) :=
  vertexWeight H j v i / ∑ k, vertexWeight H j v k

omit [Finite X] [Nonempty X] [MeasurableSingletonClass X] [Fintype I] in
theorem vertexWeight_pos (j : I) (hv : ∀ i, 0 < v i) :
    0 < vertexWeight H j v j := by
  rw [vertexWeight, ite_eq_left (show (H j).SamePhase (H j) from ⟨EventuallyEq.rfl, rfl, rfl⟩)]
  exact mul_pos (hv _) (H j).amplitude_pos

omit [Finite X] [Nonempty X] [MeasurableSingletonClass X] in
theorem vertex_total (j : I) (hv : ∀ i, 0 < v i) :
    0 < ∑ k, vertexWeight H j v k := by
  refine (vertexWeight_pos (H := H) j hv).trans_le (Finset.single_le_sum
    (fun i _ => ?_) (Finset.mem_univ j))
  unfold vertexWeight
  split
  · exact mul_nonneg (hv _).le (H i).amplitude_pos.le
  exact le_rfl

omit [MeasurableSingletonClass X] in
theorem Visible.gap [Fintype X] (hj : Visible H j) (hw : Tame q Xs ω)
    (hp : ∀ i, (H i).PowerPath Xs ω) (hu : PowerCalendar u r) (hr : 1 / 2 < r)
    (hl : l ≤ atTop) (hd : ∀ᶠ n in l, leads H j Xs ω n) {i : I}
    (hi : ¬ (H j).SamePhase (H i)) :
    Tendsto (fun n => (H i).energy (u n) Xs (n, ω) - (H j).energy (u n) Xs (n, ω)) l atTop := by
  by_cases h : i ∈ rivals H j
  · refine tendsto_atTop_mono' l ?_ (Profile.log_top.mono_left hl)
    filter_upwards [hd, ((hp j).beats (hp i) hu hr 1).filter_mono hl] with n hn he
    simpa only [one_mul] using he (hn i h)
  apply ((hp j).wins (hp i) hw hu ?_).mono_left hl
  obtain ⟨hc, _, ht⟩ := (visible_iff H j).mp hj
  rcases (hc i).lt_or_eq with h'|h'
  · exact .inl h'
  have he : (H j).reference =ᵐ[q] (H i).reference :=
    Classical.byContradiction fun hx => h ((mem_rivals j i).mpr ⟨h'.symm, hx⟩)
  exact .inr ⟨h', he, (ht i h' he).imp_right fun ⟨e, hm⟩ =>
    ⟨e, hm.lt_of_ne fun hx => hi ⟨he, e, hx.symm⟩⟩⟩

omit [MeasurableSingletonClass X] in
/-- The entire limiting distribution on arbitrary sets of winning
dates. An exact tie retains the leading constant from [Wat09, 7.1]. -/
theorem Visible.shares [Fintype X] (hj : Visible H j) (hw : Tame q Xs ω)
    (hp : ∀ i, (H i).PowerPath Xs ω) (hu : PowerCalendar u r) (hr : 1 / 2 < r)
    (hl : l ≤ atTop) (hd : ∀ᶠ n in l, leads H j Xs ω n) (hv : ∀ i, 0 < v i) (i : I) :
    Tendsto (share H i v Xs ω u) l (𝓝 (vertexMass H j v i)) := by
  let Z (n : ℕ) (k : I) := evidence (H k).p (H k).W (H k).φ (u n) Xs n ω
  let f (k : I) (n : ℕ) := v k * Z n k * ((H j).amplitude / Z n j)
  have ht (k : I) : Tendsto (f k) l (𝓝 (vertexWeight H j v k)) := by
    have he (n : ℕ) : f k n = v k * (H j).amplitude * exp
        ((H j).energy (u n) Xs (n, ω) - (H k).energy (u n) Xs (n, ω)) := by
      unfold f Z
      rw [energy, energy, freeEnergy, freeEnergy, neg_sub_neg, exp_sub,
        exp_log ((hp k).pos ..), exp_log ((hp j).pos ..)]
      ring
    by_cases h : (H j).SamePhase (H k)
    · obtain ⟨hs, hlam, hm⟩ := h
      have ha := (hp j).tied (hp k) hu (same_fit hw hs) hlam
      simp only [hm, sub_self, zero_mul, sub_zero] at ha
      have hh := ((ha.mono_left hl).neg.rexp).const_mul (v k * (H j).amplitude)
      rw [neg_sub, exp_sub, exp_log (H k).amplitude_pos, exp_log (H j).amplitude_pos,
        mul_assoc, mul_div_cancel₀ _ (H j).amplitude_pos.ne'] at hh
      rw [vertexWeight, ite_eq_left (show (H j).SamePhase (H k) from ⟨hs, hlam, hm⟩)]
      exact hh.congr fun n => by rw [he, neg_sub]
    have hg := hj.gap hw hp hu hr hl hd h
    have hh := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)).const_mul
      (v k * (H j).amplitude)
    rw [mul_zero] at hh
    rw [vertexWeight, ite_eq_right h]
    exact hh.congr fun n => by simp only [he, Function.comp_def, neg_sub]
  refine ((ht i).div (tendsto_finsetSum Finset.univ fun k _ => ht k)
    (vertex_total (H := H) j hv).ne').congr fun n => ?_
  simp only [Pi.div_apply, f, ← Finset.sum_mul, mul_div_mul_right _
    _ (div_pos (H j).amplitude_pos (show 0 < Z n j from (hp j).pos ..)).ne']
  rfl

end

omit [IsProbabilityMeasure P] in
/-- A vertex wins intervals of every fixed multiplicative length
infinitely often. Different events can be used at successive visits. -/
theorem long_leads (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ j, Vertex H j → ∀ m : ℕ, ∃ᶠ n in atTop,
      ∀ k ∈ Icc n ((m + 1) * n), leads H j Xs ω k := by
  have he (j : {j // Vertex H j}) (m : ℕ) :
      ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ∀ k ∈ Icc n ((m + 1) * n), leads H j Xs ω k := by
    obtain ⟨Ω', mΩ', Q, hQ, Z, h⟩ := joint H j one_pos (Stream.iid q)
      (fun _ => Integrable.of_finite) (fun _ => Walk.finite_lp _ _)
    apply (Stream.preserving hiid).quasiMeasurePreserving.ae
      (h.frequentBlocks one_pos j.property
        (fun i => (H i).residual_tight one_pos (Stream.iid q)) id (fun n => (m + 1) * n)
        tendsto_id (show 0 < (m : ℝ) + 1 by positivity) ?_).recur
    exact Eventually.of_forall fun n =>
      ⟨Nat.le_mul_of_pos_left _ (Nat.succ_pos _), by simp⟩
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (he j)] with ω hw j hj
  exact hw ⟨j, hj⟩

/-- Any itinerary of visible phases, with arbitrary relative lengths.
The same dates work for **all** adaptive supercritical temperatures
and positive prior weights. The approximation error goes to zero
uniformly over the dates in each chosen interval. -/
theorem vertex_itinerary (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ a : ℕ → I, (∀ k, Visible H (a k)) → ∀ m : ℕ → ℕ,
      ∃ t : ℕ → ℕ, (∀ k, (m k + 1) * t k < t (k + 1)) ∧
        ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ (u : Pay) (r : ℝ), PowerCalendar u r → 1 / 2 < r →
          ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ n ∈ Icc (t k) ((m k + 1) * t k), ∀ i,
            |share H i v Xs ω u n - vertexMass H (a k) v i| < ε := by
  let := Fintype.ofFinite X
  filter_upwards [tame hiid, ae_all_iff.mpr fun i => (H i).power_path hiid, long_leads H hiid]
    with ω hw hp hh a ha m
  choose f hf hg using fun k N => frequently_atTop'.mp (hh (a k) (ha k).2 (m k)) N
  let t : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f 0 0)
    (fun k n => f (k + 1) ((m k + 1) * n))
  have ht (k : ℕ) : (m k + 1) * t k < t (k + 1) := hf (k + 1) _
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun k =>
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt (ht k)
  have hlead (k : ℕ) : ∀ n ∈ Icc (t k) ((m k + 1) * t k), leads H (a k) Xs ω n := by
    cases k
    · exact hg 0 0
    · exact hg _ _
  refine ⟨t, ht, fun v hv u r hu hr ε hε => ?_⟩
  have he (j : {j // Visible H j}) (i : I) :
      ∀ᶠ n in atTop, leads H j Xs ω n → |share H i v Xs ω u n - vertexMass H j v i| < ε := by
    let l := (atTop : Filter ℕ) ⊓ 𝓟 {n | leads H j Xs ω n}
    have hd : ∀ᶠ n in l, leads H j Xs ω n :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
    have hl := j.property.shares hw hp hu hr inf_le_left hd hv i
    have hd' := eventually_inf_principal.mp (Metric.tendsto_nhds.mp hl ε hε)
    simpa only [Real.dist_eq, mem_ofPred_eq] using hd'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.mpr fun j => eventually_all.mpr (he j))
  filter_upwards [hmono.tendsto_atTop.eventually_ge_atTop N] with k hk n hn i
  exact hN n (hk.trans hn.1) ⟨a k, ha k⟩ i (hlead k n hn)

/-- The recurrent obstruction is simultaneous even over the power r.
It needs no hypothesis about vertices other than the one being tested. -/
theorem visible_obstruction (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ i, Visible H i → ∀ v : I → ℝ, (∀ j, 0 < v j) →
      ∀ (u : Pay) (r : ℝ), PowerCalendar u r → 1 / 2 < r →
      ¬ Tendsto (share H i v Xs ω u) atTop (𝓝 0) := by
  filter_upwards [vertex_itinerary H hiid] with ω hw i hi v hv u r hu hr h
  obtain ⟨t, ht, he⟩ := hw (fun _ => i) (fun _ => hi) (fun _ => 0)
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun k => by simpa using ht k
  refine (div_pos (vertexWeight_pos (H := H) i hv) (vertex_total (H := H) i hv)).ne'
    (tendsto_nhds_unique ?_ (h.comp hmono.tendsto_atTop))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he v hv u r hu hr ε hε] with k hk
  rw [Real.dist_eq]
  exact hk (t k) (by simp) i

theorem vertex_no_delay (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ i, Visible H i → ∀ v : I → ℝ, (∀ j, 0 < v j) →
      ∀ (u : Pay) (r : ℝ), PowerCalendar u r → 1 / 2 < r →
      ∀ τ : ℕ → ℕ, (∀ n, n ≤ τ n) → ∀ R : Pay,
        ¬ IsBidAskLogicalInductor (live τ) payoff (buyers ℕ)
          (book τ (share H i v Xs ω u) R) := by
  filter_upwards [visible_obstruction H hiid] with ω hw i hi v hv u r hu hr τ hτ
  exact no_delay hτ (fun n => (share_mem H hv i Xs ω u n).1) (hw i hi v hv u r hu hr)

/-- With unrestricted disclosure latency the sharp condition on a
vertex is that *some* component defeats it in population loss or
in the penalty order with identical reference. -/
theorem vertex_delay_iff [Nonempty I] (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ i, Vertex H i → ∀ v : I → ℝ, (∀ j, 0 < v j) →
      ∀ (u : Pay) (r : ℝ), PowerCalendar u r → 1 / 2 < r → ∀ R : Pay, PositiveReserve R →
      ((∃ τ : ℕ → ℕ, (∀ n, n ≤ τ n) ∧ Monotone τ ∧ (∀ n, τ (τ n) = τ n) ∧
        IsBidAskLogicalInductor (live τ) payoff Set.univ (book τ (share H i v Xs ω u) R)) ↔
        ∃ j, (H j).Wins (H i)) := by
  let := Fintype.ofFinite X
  filter_upwards [visible_obstruction H hiid, tame hiid, ae_share H hiid,
    ae_all_iff.mpr fun j => (H j).power_path hiid] with ω hw ht hs hp i hi v hv u r hu hr R hR
  rw [some_delay_iff (fun n => (share_mem H hv i Xs ω u n).1) hR]
  constructor
  · intro h
    by_contra! hno
    exact hw i ⟨hno, hi⟩ v hv u r hu hr h
  rintro ⟨j, hj⟩
  let F (n : ℕ) := energies H (u n) Xs (n, ω) + fun k => -log (v k)
  have hg : Tendsto (fun n => F n i - F n j) atTop atTop := by
    refine (tendsto_atTop_add_const_right _ (log (v j) - log (v i))
      ((hp j).wins (hp i) ht hu hj)).congr fun n => ?_
    simp only [F, Pi.add_apply, energies]
    ring
  exact (posterior_tendsto_zero hg).congr fun n => (hs v hv u n i).symm

/-- Reported unions classify by the pole data of their own reference
champions. This checks all events simultaneously. -/
theorem vertex_report_ae (hiid : IsIIDSample q Xs P) (hr : 1 / 2 < r)
    (hj : ∀ i, (∀ k, (H i).loss ≤ (H k).loss) → Vertex H i) :
    ∀ᵐ ω ∂P, ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ u : Pay, PowerCalendar u r →
      ∀ (τ : ℕ → ℕ) (x y : ℝ), Schedule τ r x y → ∀ R : Pay, PositiveReserve R → ∀ S : Finset I,
      IsBidAskLogicalInductor (live τ) payoff Set.univ
        (book τ (fun n => ∑ i ∈ S, share H i v Xs ω u n) R) ↔
        ∀ i ∈ S, ∀ j, Visible H j → (H i).reference =ᵐ[q] (H j).reference →
          (H j).lam + x < (H i).lam ∨
          (H j).lam + x = (H i).lam ∧ ((H i).m : ℝ) < (H j).m - 1 + y := by
  classical
  let f := fun (i k : I) => if k = i then (1 : C(Fin (H k).d → ℝ, ℝ)) else 0
  have ht := ae_all_iff.mpr fun i => vertex_review_ae H (fun k => Sublevel.Region.square (f i k))
    hiid hr (fun k => (H k).sublevelRegion.cost (f i k)) hj
  filter_upwards [ht] with ω hw v hv u hu τ x y hτ R hR S
  rw [book_report H S hτ.late hv hR]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [share_indicator]
  refine (hw i v hv u hu τ x y hτ R).trans ((and_iff_left hR).trans ?_)
  constructor
  · intro he j hv' hi
    rw [← (H i).sublevelRegion.top_threshold (H i).exponents, Ideal.eq_top_iff_one,
      (H i).sublevelRegion.mem_iff]
    simpa only [f, ite_true] using he j hv' i hi
  intro he j hv' k hk
  rw [← (H k).sublevelRegion.mem_iff]
  by_cases h : k = i
  · subst k
    have hh := he j hv' hk
    rw [← (H i).sublevelRegion.top_threshold (H i).exponents, Ideal.eq_top_iff_one] at hh
    simpa only [f, ite_true] using hh
  simp only [f, h, ite_false, Ideal.zero_mem]

end Basin
end Rati.SLT.Phase
