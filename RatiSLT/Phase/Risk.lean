/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Visibility

/-!
# Posterior risk from two competitions on the same data

Multiplying a prior by a nonnegative cost changes which basins dominate
the numerator of a posterior expectation. In particular, taking the
within-basin rate at a posterior mode need not give the global rate.

We compare two finite sums of evidences. Only pairs that can lead
simultaneously need a tight log odds expansion. Such a pair can have
different learning coefficients, multiplicities and even dimensions.
For empirical SLT we will pair by equality of reference log likelihoods,
allowing distinct references at equal loss. The Gaussian fluctuations
then determine *which* rate applies. A single deterministic two-sided
rate exists exactly when the rates agree across all visible pairs.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Topology Real Set SingularLearningTheory
open scoped ENNReal

variable {Ω I J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Power of the sample size times power of its logarithm. The
exponents here are signed, so a negative power describes decay. -/
def powerLog (a b : ℝ) (n : ℕ) := (n : ℝ) ^ a * log n ^ b

theorem powerLog_eq (a b : ℝ) :
    ∀ᶠ n in atTop, powerLog a b n = exp ((Profile.mk 0 a (-b)).score n) := by
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  rw [powerLog, Real.rpow_def_of_pos (one_pos.trans hn'), Real.rpow_def_of_pos (log_pos hn'),
    ← exp_add, Profile.score]
  ring_nf

theorem powerLog_zero_iff (a b : ℝ) :
    Tendsto (powerLog a b) atTop (𝓝 0) ↔ a < 0 ∨ a = 0 ∧ b < 0 := by
  let d := Profile.mk 0 a (-b)
  let o := Profile.mk 0 0 0
  have hs : (fun n => o.score n - d.score n) = fun n => -d.score n := by
    funext n
    simp [o, Profile.score]
  have hd : d.Ahead o ↔ a < 0 ∨ a = 0 ∧ b < 0 := by simp [d, o, Profile.Ahead]
  rw [tendsto_congr' (powerLog_eq a b), ← hd, ← Profile.gap_iff, hs]
  constructor
  · intro ht
    have hu := tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun _ => exp_pos _⟩)
    simpa only [Function.comp_def, log_exp] using tendsto_neg_atBot_atTop.comp hu
  · intro ht
    simpa only [Function.comp_def, neg_neg] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)

omit [IsProbabilityMeasure P] in
theorem rate_powerLog_iff {Y : ℕ → Ω → ℝ} {a b : ℝ} :
    HasRateInProbability P Y (powerLog a b) ↔
      HasRateInProbability P Y (fun n => exp ((Profile.mk 0 a (-b)).score n)) := by
  constructor <;> intro h
  · exact h.of_comparable one_pos one_pos ((powerLog_eq a b).mono fun n hn => by simp [hn])
  · exact h.of_comparable one_pos one_pos ((powerLog_eq a b).mono fun n hn => by simp [hn])

/-- A leading basin at a given realization of the data. -/
def Leads (F : I → ℝ) (i : I) : Prop := ∀ j, F i ≤ F j

omit [Fintype I] in
theorem exists_leader [Finite I] (F : I → ℝ) : ∃ i, Leads F i := by
  let := Fintype.ofFinite I
  obtain ⟨i, _, h⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  exact ⟨i, fun j => h j (Finset.mem_univ _)⟩

theorem log_posterior (F : I → ℝ) (i : I) :
    log (posterior F i) = totalEnergy F - F i := by
  rw [posterior_apply, log_div (exp_ne_zero _) (partition_pos F).ne', log_exp,
    totalEnergy, groupEnergy]
  ring

theorem totalEnergy_le (F : I → ℝ) (i : I) : totalEnergy F ≤ F i :=
  sub_nonpos.mp (by
    rw [← log_posterior]
    exact log_nonpos (posterior_pos F i).le ((posterior F).le_one i))

theorem Leads.bound {F : I → ℝ} {i : I} (hi : Leads F i) :
    F i ≤ totalEnergy F + log (Fintype.card I) := by
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : log (∑ j, exp (-F j)) ≤ log (Fintype.card I) - F i := by
    rw [log_le_iff_le_exp (partition_pos F), sub_eq_add_neg, exp_add, exp_log hc]
    exact (Finset.sum_le_sum (g := fun _ => exp (-F i)) fun j _ =>
      exp_le_exp.mpr (neg_le_neg (hi j))).trans_eq (by simp)
  unfold totalEnergy groupEnergy
  linarith

/-- Ratio of the second total evidence to the first. -/
def evidenceRatio (F : I → ℝ) (G : J → ℝ) := exp (totalEnergy F - totalEnergy G)

theorem evidenceRatio_eq (F : I → ℝ) (G : J → ℝ) :
    evidenceRatio F G = (∑ j, exp (-G j)) / (∑ i, exp (-F i)) := by
  rw [evidenceRatio, totalEnergy, totalEnergy, groupEnergy, groupEnergy, neg_sub_neg,
    exp_sub, exp_log (partition_pos G), exp_log (partition_pos F)]

/-- With the second prior equal to cost times the first, the ratio
is the posterior average of local costs. -/
theorem evidenceRatio_expect (F G : I → ℝ) :
    evidenceRatio F G = (posterior F).expect (fun i => exp (F i - G i)) := by
  rw [evidenceRatio_eq, Learning.ProbDist.expect, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [posterior_apply, div_mul_eq_mul_div, ← exp_add]
  ring_nf

/-- A component's share of total cost is its posterior under the
cost tilt. The two competitions can have different winners. -/
theorem evidenceRatio_contribution (F G : I → ℝ) (i : I) :
    posterior F i * exp (F i - G i) / evidenceRatio F G = posterior G i := by
  rw [posterior_apply, posterior_apply, evidenceRatio_eq, div_mul_eq_mul_div, ← exp_add,
    show -F i + (F i - G i) = -G i by ring, div_div_div_cancel_right₀ (partition_pos F).ne']

variable {F : ℕ × Ω → I → ℝ} {G : ℕ × Ω → J → ℝ}
  {U : I → Prop} {V : J → Prop} {R : I → J → Prop} {s : I → Profile} {t : J → Profile}

/-- A comparison factor for changing prior masses is the ratio of the
largest and smallest multipliers. It controls all cost tilts at once. -/
theorem evidenceRatio_shift (w : I → ℝ) {b : ℝ} (hb : ∀ i j, |w i - w j| ≤ b)
    (F G : I → ℝ) :
    evidenceRatio (F + w) (G + w) ≤ exp b * evidenceRatio F G ∧
    evidenceRatio F G ≤ exp b * evidenceRatio (F + w) (G + w) := by
  have hc := posterior_bounds (F := w) (G := 0) (d := b) (by simpa) F
    (fun i => exp (F i - G i)) (fun _ => (exp_pos _).le)
  rw [zero_add, add_comm w] at hc
  simpa only [evidenceRatio_expect, Pi.add_apply, add_sub_add_right_eq_sub] using hc

omit [IsProbabilityMeasure P] in
/-- Two-sided high-probability bounds are invariant under fixed bounded
positive changes of model weights. -/
theorem rate_shift_iff {H : ℕ × Ω → I → ℝ} (w : I → ℝ) (r : ℕ → ℝ) :
    HasRateInProbability P (fun n ω =>
      evidenceRatio (F (n, ω) + w) (H (n, ω) + w)) r ↔
    HasRateInProbability P (fun n ω => evidenceRatio (F (n, ω)) (H (n, ω))) r := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ
    (fun ij : I × I => |w ij.1 - w ij.2|) Finset.univ_nonempty
  let b := |w p.1 - w p.2|
  have h := evidenceRatio_shift w (b := b) fun i j => hp (i, j) (Finset.mem_univ _)
  have transfer (Y Z : ℕ → Ω → ℝ)
      (hy : ∀ n ω, Y n ω ≤ exp b * Z n ω ∧ Z n ω ≤ exp b * Y n ω)
      (hr : HasRateInProbability P Y r) : HasRateInProbability P Z r := by
    intro ε hε
    obtain ⟨c, hc, C, hC, he⟩ := hr ε hε
    refine ⟨c / exp b, by positivity, exp b * C, by positivity, ?_⟩
    filter_upwards [he] with n hn
    refine (measure_mono ?_).trans hn
    intro ω hz hy'
    apply hz
    rw [div_mul_eq_mul_div, div_le_iff₀ (exp_pos _), mul_comm (Z n ω), mul_assoc]
    exact ⟨hy'.1.trans (hy n ω).1,
      (hy n ω).2.trans (mul_le_mul_of_nonneg_left hy'.2 (exp_pos _).le)⟩
  exact ⟨transfer _ _ fun _ _ => h _ _, transfer _ _ fun _ _ => (h _ _).symm⟩

theorem vanish_shift_iff {H : ℕ × Ω → I → ℝ} (w : I → ℝ) :
    Tendsto (fun x => evidenceRatio (F x + w) (H x + w)) (inProbability P) (𝓝 0) ↔
    Tendsto (fun x => evidenceRatio (F x) (H x)) (inProbability P) (𝓝 0) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ
    (fun ij : I × I => |w ij.1 - w ij.2|) Finset.univ_nonempty
  let b := |w p.1 - w p.2|
  have h := evidenceRatio_shift w (b := b) fun i j => hp (i, j) (Finset.mem_univ _)
  constructor <;> intro ht
  · exact squeeze_zero (fun _ => (exp_pos _).le) (fun _ => (h _ _).2)
      (by simpa only [mul_zero] using ht.const_mul (exp b))
  · exact squeeze_zero (fun _ => (exp_pos _).le) (fun _ => (h _ _).1)
      (by simpa only [mul_zero] using ht.const_mul (exp b))

/-- An invisible basin has vanishing probability of leading, including
ties for the lead. -/
theorem SupportLaw.leaders (h : SupportLaw P F U) :
    ∀ᶠ x in inProbability P, ∀ i, Leads (F x) i → U i := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : U i
  · exact Eventually.of_forall fun _ _ => hi
  filter_upwards [(h.vanishes hi).eventually
    (gt_mem_nhds (exp_pos (-log (Fintype.card I))))] with x hx hl
  have he := (log_lt_iff_lt_exp (posterior_pos (F x) i)).mpr hx
  rw [log_posterior] at he
  linarith [hl.bound]

/-- Two competitions on one stream. The relation need neither be a
function nor a bijection. Unrelated leading pairs are negligible. -/
structure Paired (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ × Ω → I → ℝ) (G : ℕ × Ω → J → ℝ)
    (U : I → Prop) (V : J → Prop) (R : I → J → Prop)
    (s : I → Profile) (t : J → Profile) : Prop where
  left : SupportLaw P F U
  right : SupportLaw P G V
  align : ∀ᶠ x in inProbability P, ∀ i j, Leads (F x) i → Leads (G x) j → R i j
  gap : ∀ i j, U i → V j → R i j → Tight P (fun x =>
    F x i - G x j - ((s i).score x.1 - (t j).score x.1))

/-- Expansions around the same random reference suffice.
No independence of data or remainders is required. -/
theorem Expansion.paired {A : ℕ × Ω → ℝ} (h : Expansion P F s A)
    (h' : Expansion P G t A) :
    Paired P F G (Optimal s) (Optimal t) (fun _ _ => True) s t where
  left := h.phaseLaw.supportLaw
  right := h'.phaseLaw.supportLaw
  align := Eventually.of_forall fun _ _ _ _ _ => trivial
  gap i j _ _ _ := ((h i).sub (h' j)).congr (Eventually.of_forall fun _ => by ring)

/-- Bounded log error is exactly a two-sided order in probability,
including for arbitrarily fast or slow deterministic scales. -/
theorem tight_iff_exp_rate {L : ℕ × Ω → ℝ} {u : ℕ → ℝ} :
    Tight P (fun x => L x - u x.1) ↔
      HasRateInProbability P (fun n ω => exp (L (n, ω))) (fun n => exp (u n)) := by
  constructor
  · intro h
    simpa only [add_sub_cancel] using h.exp_rate u
  intro h ε hε
  obtain ⟨a, ha, b, hb, he⟩ := h ε hε
  refine ⟨max (-log a) (log b), ?_⟩
  filter_upwards [he] with n hn
  refine (measureReal_mono ?_).trans (ENNReal.toReal_le_of_le_ofReal hε.le hn)
  intro ω hω hbound
  rw [← exp_log ha, ← exp_log hb, ← exp_add, ← exp_add, exp_le_exp, exp_le_exp] at hbound
  simp only [mem_ofPred_eq] at hω
  refine hω.not_ge ?_
  rw [abs_le]
  constructor <;> linarith [le_max_left (-log a) (log b), le_max_right (-log a) (log b)]

/-- Equality off a negligible exceptional set preserves two-sided rates. -/
theorem rate_congr {Y Z : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (h : ∀ᶠ x in inProbability P, Y x.1 x.2 = Z x.1 x.2) :
    HasRateInProbability P Y r ↔ HasRateInProbability P Z r := by
  suffices ∀ A B : ℕ → Ω → ℝ, (∀ᶠ x in inProbability P, A x.1 x.2 = B x.1 x.2) →
      HasRateInProbability P A r → HasRateInProbability P B r from
    ⟨this Y Z h, this Z Y (h.mono fun _ he => he.symm)⟩
  intro A B he hA ε hε
  obtain ⟨a, ha, b, hb, hh⟩ := hA _ (half_pos hε)
  refine ⟨a, ha, b, hb, ?_⟩
  filter_upwards [hh, eventually_inProbability.mp he _ (half_pos hε)] with n hn hn'
  have hu := (measureReal_union_le _ _).trans
    ((add_le_add (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hn) hn').trans_eq (add_halves ε))
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans hu)
  intro ω hω
  exact or_iff_not_imp_right.mpr fun h' => by simpa [not_not.mp h'] using hω

/-- Log of a rate ratio in the same three coordinates as a free energy. -/
def Profile.difference (s t : Profile) : Profile :=
  ⟨s.linear - t.linear, s.logCoeff - t.logCoeff, s.logLogCoeff - t.logLogCoeff⟩

theorem Profile.difference_score (s t : Profile) (n : ℕ) :
    (s.difference t).score n = s.score n - t.score n := by
  unfold score difference
  ring

private theorem eq_of_bounded_gap {s t : Profile}
    {u : ℕ → ℝ} (h : ∃ a : ℝ, ∀ᶠ n in atTop, |s.score n - u n| ≤ a)
    (h' : ∃ b : ℝ, ∀ᶠ n in atTop, |t.score n - u n| ≤ b) :
    s = t := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  rcases s.trichotomy t with he | he | he
  · obtain ⟨n, hn, hn', hn''⟩ := (ha.and (hb.and (he.gap.eventually_gt_atTop (a + b)))).exists
    linarith [abs_le.mp hn, abs_le.mp hn']
  · exact he
  · obtain ⟨n, hn, hn', hn''⟩ := (ha.and (hb.and (he.gap.eventually_gt_atTop (a + b)))).exists
    linarith [abs_le.mp hn, abs_le.mp hn']

namespace Paired

variable (h : Paired P F G U V R s t)
include h

theorem symm : Paired P G F V U (fun j i => R i j) t s where
  left := h.right
  right := h.left
  align := h.align.mono fun _ hx j i hj hi => hx i j hi hj
  gap j i hj hi hr := by
    intro ε hε
    obtain ⟨b, hb⟩ := h.gap i j hi hj hr ε hε
    refine ⟨b, ?_⟩
    filter_upwards [hb] with n hn
    refine (measureReal_mono ?_).trans hn
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rwa [← abs_neg, show -(F (n, ω) i - G (n, ω) j - ((s i).score n - (t j).score n)) =
      G (n, ω) j - F (n, ω) i - ((t j).score n - (s i).score n) by ring]

theorem leaders :
    ∀ᶠ x in inProbability P, ∃ i j, U i ∧ V j ∧ R i j ∧ Leads (F x) i ∧ Leads (G x) j := by
  filter_upwards [h.left.leaders, h.right.leaders, h.align] with x hx hy hz
  obtain ⟨i, hi⟩ := exists_leader (F x)
  obtain ⟨j, hj⟩ := exists_leader (G x)
  exact ⟨i, j, hx i hi, hy j hj, hz i j hi hj, hi, hj⟩

theorem exists_pair : ∃ i j, U i ∧ V j ∧ R i j := by
  obtain ⟨_, i, j, hi, hj, hr, _⟩ := h.leaders.exists
  exact ⟨i, j, hi, hj, hr⟩

/-- With high probability the log ratio lies within a fixed distance
of one of the matched deterministic gaps. -/
theorem envelope {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ n in atTop, P.real {ω | ¬ ∃ i j, U i ∧ V j ∧ R i j ∧
      |totalEnergy (F (n, ω)) - totalEnergy (G (n, ω)) -
        ((s i).score n - (t j).score n)| ≤ B} ≤ ε := by
  let K := {p : I × J // U p.1 ∧ V p.2 ∧ R p.1 p.2}
  obtain ⟨i, j, hi, hj, hr⟩ := h.exists_pair
  have : Nonempty K := ⟨⟨(i, j), hi, hj, hr⟩⟩
  classical
  let L (k : K) (x : ℕ × Ω) := F x k.val.1 - G x k.val.2 -
    ((s k.val.1).score x.1 - (t k.val.2).score x.1)
  have hl (k : K) : Tight P (L k) := h.gap _ _ k.property.1 k.property.2.1 k.property.2.2
  obtain ⟨b, hb⟩ := Tight.uniform hl (half_pos hε)
  refine ⟨b + max (log (Fintype.card I)) (log (Fintype.card J)), ?_⟩
  filter_upwards [hb, eventually_inProbability.mp h.leaders _ (half_pos hε)] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves ε)))
  intro ω hω
  by_contra he
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at he
  obtain ⟨i, j, hu, hv, hr, hf, hg⟩ := he.2
  have hb' := abs_le.mp (he.1 (⟨(i, j), hu, hv, hr⟩ : K))
  dsimp only [L] at hb'
  apply hω
  refine ⟨i, j, hu, hv, hr, abs_le.mpr ?_⟩
  constructor
  · linarith [hf.bound, totalEnergy_le (G (n, ω)) j,
      le_max_left (log (Fintype.card I)) (log (Fintype.card J))]
  · linarith [hg.bound, totalEnergy_le (F (n, ω)) i,
      le_max_right (log (Fintype.card I)) (log (Fintype.card J))]


/-- Each matched gap is a lower bound up to a fixed error on events
of nonvanishing probability. Thus no deterministic upper rate can
ignore even an infrequent winner. -/
theorem floor_bound {i : I} {j : J} (hi : U i) (hj : V j) (hr : R i j) :
    ∃ B : ℝ, ∃ δ < (1 : ℝ), ∀ᶠ n in atTop,
      P.real {ω | totalEnergy (F (n, ω)) - totalEnergy (G (n, ω)) <
        (s i).score n - (t j).score n - B} ≤ δ := by
  obtain ⟨c, hc, δ, hδ, hp⟩ := h.left.persists hi
  obtain ⟨b, hb⟩ := h.gap i j hi hj hr _ (half_pos (sub_pos.mpr hδ))
  refine ⟨b - log c, δ + (1 - δ) / 2, by linarith, ?_⟩
  filter_upwards [hp, hb] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hn hn'))
  intro ω hω
  by_contra he
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at he
  have hl := log_le_log hc he.1
  rw [log_posterior] at hl
  simp only [mem_ofPred_eq] at hω
  linarith [(abs_le.mp he.2).1, totalEnergy_le (G (n, ω)) j]

omit h in
private theorem intersect {p q : Ω → Prop} {a b : ℝ}
    (hp : P.real {ω | p ω} ≤ a) (hq : P.real {ω | q ω} ≤ b) (hab : a + b < 1) :
    ∃ ω, ¬p ω ∧ ¬q ω := by
  by_contra! he
  have hu : {ω | p ω} ∪ {ω | q ω} = univ :=
    eq_univ_of_forall fun ω => or_iff_not_imp_left.mpr (he ω)
  have hl := (measureReal_union_le _ _).trans (add_le_add hp hq)
  rw [hu, probReal_univ] at hl
  exact hab.not_ge hl

private theorem upper {i : I} {j : J} (hi : U i) (hj : V j) (hr : R i j)
    {u : ℕ → ℝ} (ht : Tight P (fun x => totalEnergy (F x) - totalEnergy (G x) - u x.1)) :
    ∃ b : ℝ, ∀ᶠ n in atTop, (s i).score n - (t j).score n - u n ≤ b := by
  obtain ⟨B, δ, hδ, hf⟩ := h.floor_bound hi hj hr
  obtain ⟨b, hb⟩ := ht _ (half_pos (sub_pos.mpr hδ))
  refine ⟨B + b, ?_⟩
  filter_upwards [hf, hb] with n hn hn'
  obtain ⟨ω, hl, hu⟩ := intersect hn hn' (by linarith)
  linarith [(abs_le.mp (le_of_not_gt hu)).2]

/-- The deterministic scale may be completely arbitrary. Its log must
track every surviving gap within bounded error, and this suffices. -/
theorem tight_iff (u : ℕ → ℝ) :
    Tight P (fun x => totalEnergy (F x) - totalEnergy (G x) - u x.1) ↔
    ∀ i j, U i → V j → R i j → ∃ b : ℝ, ∀ᶠ n in atTop,
      |(s i).score n - (t j).score n - u n| ≤ b := by
  constructor
  · intro ht i j hi hj hr
    obtain ⟨b, hb⟩ := h.upper hi hj hr ht
    have ht' : Tight P (fun x => totalEnergy (G x) - totalEnergy (F x) - -u x.1) := by
      intro ε hε
      obtain ⟨c, hc⟩ := ht ε hε
      refine ⟨c, ?_⟩
      filter_upwards [hc] with n hn
      refine (measureReal_mono ?_).trans hn
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      rwa [← abs_neg, show -(totalEnergy (F (n, ω)) - totalEnergy (G (n, ω)) - u n) =
        totalEnergy (G (n, ω)) - totalEnergy (F (n, ω)) - -u n by ring]
    obtain ⟨a, ha⟩ := h.symm.upper hj hi hr (u := fun n => -u n) ht'
    refine ⟨max a b, ?_⟩
    filter_upwards [ha, hb] with n hn hn'
    rw [abs_le]
    constructor <;> linarith [le_max_left a b, le_max_right a b]
  intro he ε hε
  classical
  let K := {p : I × J // U p.1 ∧ V p.2 ∧ R p.1 p.2}
  obtain ⟨i, j, hi, hj, hr⟩ := h.exists_pair
  have : Nonempty K := ⟨⟨(i, j), hi, hj, hr⟩⟩
  choose b hb using fun k : K => he _ _ k.property.1 k.property.2.1 k.property.2.2
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  obtain ⟨B, hB⟩ := h.envelope hε
  refine ⟨B + b k, ?_⟩
  filter_upwards [hB, eventually_all.mpr hb] with n hn hn'
  refine (measureReal_mono ?_).trans hn
  rintro ω hω ⟨i, j, hi, hj, hr, hgap⟩
  let l : K := ⟨(i, j), hi, hj, hr⟩
  have hl := (hn' l).trans (hk l (Finset.mem_univ _))
  dsimp only [l] at hl
  simp only [mem_ofPred_eq] at hω
  exact hω.not_ge ((abs_sub_le _ _ _).trans (add_le_add hgap hl))

/-- Exact rate test for the ratio of sums of evidences. -/
theorem rate_iff (u : ℕ → ℝ) :
    HasRateInProbability P (fun n ω => evidenceRatio (F (n, ω)) (G (n, ω)))
      (fun n => exp (u n)) ↔
    ∀ i j, U i → V j → R i j → ∃ b : ℝ, ∀ᶠ n in atTop,
      |(s i).score n - (t j).score n - u n| ≤ b :=
  (tight_iff_exp_rate (L := fun x => totalEnergy (F x) - totalEnergy (G x))).symm.trans
    (h.tight_iff u)

/-- A deterministic two-sided rate of *any* form exists iff all
matched pairs have the same three coefficient differences. -/
theorem exists_rate_iff :
    (∃ r, HasRateInProbability P (fun n ω => evidenceRatio (F (n, ω)) (G (n, ω))) r) ↔
      ∃ d : Profile, ∀ i j, U i → V j → R i j → (s i).difference (t j) = d := by
  constructor
  · rintro ⟨r, hr⟩
    have hp : ∀ᶠ n in atTop, 0 < r n := by
      obtain ⟨_, _, b, hb, he⟩ := hr (1/2) (by norm_num)
      filter_upwards [he] with n hn
      by_contra! hneg
      have hbad := ENNReal.toReal_le_of_le_ofReal (by norm_num) hn
      have hfull : P.real univ ≤ 1 / 2 := by
        refine (measureReal_mono ?_).trans hbad
        intro ω _ hw
        exact (exp_pos _).not_ge (hw.2.trans (mul_nonpos_of_nonneg_of_nonpos hb.le hneg))
      rw [probReal_univ] at hfull
      norm_num at hfull
    have he := (h.rate_iff (fun n => log (r n))).mp
      (hr.of_comparable one_pos one_pos (hp.mono fun n hn => by simp [exp_log hn]))
    simp_rw [← Profile.difference_score] at he
    obtain ⟨i, j, hi, hj, hm⟩ := h.exists_pair
    exact ⟨(s i).difference (t j), fun k l hk hl hkl =>
      eq_of_bounded_gap (he k l hk hl hkl) (he i j hi hj hm)⟩
  rintro ⟨d, hd⟩
  refine ⟨_, (h.rate_iff d.score).mpr fun i j hi hj hr => ⟨0, ?_⟩⟩
  simp [← Profile.difference_score, hd i j hi hj hr]

/-- All matches have a prescribed scale exactly when the coefficient
differences equal its profile. -/
theorem profile_rate_iff (d : Profile) :
    HasRateInProbability P (fun n ω => evidenceRatio (F (n, ω)) (G (n, ω)))
      (fun n => exp (d.score n)) ↔
    ∀ i j, U i → V j → R i j → (s i).difference (t j) = d := by
  rw [h.rate_iff]
  constructor
  · intro he i j hi hj hr
    have hb := he i j hi hj hr
    simp_rw [← Profile.difference_score (s i) (t j)] at hb
    exact eq_of_bounded_gap (u := d.score) hb ⟨0, by simp⟩
  intro he i j hi hj hr
  exact ⟨0, by simp [← Profile.difference_score (s i) (t j), he i j hi hj hr]⟩

/-- Even in the absence of a common rate, consistency of posterior
risk is decidable by strict comparison within every matched pair. -/
theorem vanishes_iff :
    TendstoInMeasure P (fun n ω => evidenceRatio (F (n, ω)) (G (n, ω))) atTop (fun _ => 0) ↔
      ∀ i j, U i → V j → R i j → (s i).Ahead (t j) := by
  rw [← tendsto_inProbability_iff (f := fun x => evidenceRatio (F x) (G x))]
  constructor
  · intro ht i j hi hj hr
    obtain ⟨B, δ, hδ, hf⟩ := h.floor_bound hi hj hr
    rw [← Profile.gap_iff]
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hf, eventually_inProbability.mp (ht.eventually
      (gt_mem_nhds (exp_pos (-b - B)))) _ (half_pos (sub_pos.mpr hδ))] with n hn hn'
    obtain ⟨ω, hl, hu⟩ := intersect hn hn' (by linarith)
    have he := exp_lt_exp.mp (not_not.mp hu)
    linarith
  intro he
  refine tendsto_order.mpr ⟨fun _ ht => Eventually.of_forall fun _ => ht.trans (exp_pos _),
    fun c hc => eventually_inProbability.mpr fun ε hε => ?_⟩
  obtain ⟨B, hB⟩ := h.envelope hε
  have hall : ∀ᶠ n in atTop, ∀ i j, U i → V j → R i j →
      B - log c < (t j).score n - (s i).score n := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hm : U i ∧ V j ∧ R i j
    · exact ((he i j hm.1 hm.2.1 hm.2.2).gap.eventually_gt_atTop _).mono fun _ hn _ _ _ => hn
    · exact Eventually.of_forall fun _ hi hj hr => (hm ⟨hi, hj, hr⟩).elim
  filter_upwards [hB, hall] with n hn hn'
  refine (measureReal_mono ?_).trans hn
  rintro ω hω ⟨i, j, hi, hj, hr, hgap⟩
  apply hω
  exact (lt_log_iff_exp_lt hc).mp (by linarith [hn' i j hi hj hr, (abs_le.mp hgap).2])

end Paired

namespace Basin

variable {X : Type*} [MeasurableSpace X] {q : Measure X} {Xs : ℕ → Ω → X} {β : ℝ}
  (B C : Basin q)

/-- Evidence pooled over a finite mixture, allowing varying dimensions. -/
def pooledEvidence (D : I → Basin q) (v : I → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∑ i, v i * evidence (D i).p (D i).W (D i).φ β Xs n ω

/-- A cost admitting a second SLT calculation on the same parameter
region. No lower bound on the cost at an optimum is required. -/
structure Tilt (B : Basin q) where
  cost : (Fin B.d → ℝ) → ℝ
  nonneg : ∀ w ∈ B.W, 0 ≤ cost w
  lam : ℝ
  m : ℕ
  prior : FundamentalConditionII (cost * B.φ) B.W
  zeroSet : ZeroSetConditions (excessLoss q B.p B.w₀) (cost * B.φ) B.W
  exponents : HasLLCExponentsOn (priorMeasure (cost * B.φ) univ) B.W
    (excessLoss q B.p B.w₀) lam m

/-- The tilted problem uses the original likelihood and minimizer. -/
def Tilt.basin {B : Basin q} (T : B.Tilt) : Basin q where
  d := B.d
  p := B.p
  W := B.W
  φ := T.cost * B.φ
  w₀ := B.w₀
  lam := T.lam
  m := T.m
  standing := B.standing
  prior := T.prior
  zeroSet := T.zeroSet
  exponents := T.exponents

/-- The unchanged prior is admissible, for instance on a wholly
misaligned basin where the cost is one throughout. -/
def unitTilt : B.Tilt where
  cost := 1
  nonneg _ _ := zero_le_one
  lam := B.lam
  m := B.m
  prior := by rw [one_mul]; exact B.prior
  zeroSet := by rw [one_mul]; exact B.zeroSet
  exponents := by rw [one_mul]; exact B.exponents

theorem loss_eq_of_reference (he : B.reference =ᵐ[q] C.reference) :
    B.loss = C.loss :=
  congrArg Neg.neg (integral_congr_ae he)

theorem penalty_gap (he : B.reference =ᵐ[q] C.reference) (β : ℝ) (n : ℕ) :
    (B.profile β).score n - (C.profile β).score n = B.penalty n - C.penalty n := by
  unfold profile Profile.basin Profile.score penalty
  rw [B.loss_eq_of_reference C he]
  ring

/-- Within a reference class a slowly diverging margin above the
deterministic penalty difference suffices. -/
theorem near_of_reference (hiid : IsIIDSample q Xs P) (he : B.reference =ᵐ[q] C.reference)
    (hB : Tight P (B.residual β Xs)) (hC : Tight P (C.residual β Xs)) :
    ∀ᶠ x in inProbability P,
      |B.energy β Xs x - C.energy β Xs x| <
        |B.penalty x.1 - C.penalty x.1| + log x.1 := by
  have hg := B.gap_tight C hB hC (B.noise_sub_tight C hiid he β)
  have he' := (hg.div_tendsto_zero Profile.log_top).abs
  rw [abs_zero] at he'
  filter_upwards [he'.eventually (gt_mem_nhds one_pos),
    (Profile.log_top.comp horizon).eventually_gt_atTop 0] with x hx hn
  change 0 < log x.1 at hn
  rw [abs_div, abs_of_pos hn, div_lt_iff₀ hn, one_mul, B.penalty_gap C he] at hx
  exact (abs_sub_abs_le_abs_sub _ _).trans_lt hx |> sub_lt_iff_lt_add'.mp

variable [IsProbabilityMeasure q]

/-- Conversely, the empirical free energies at distinct references
of equal loss separate on every scale below the central limit scale.
No independence between the competing likelihoods is required. -/
theorem far_of_distinct (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hB : Tight P (B.residual β Xs)) (hC : Tight P (C.residual β Xs))
    (he : B.loss = C.loss) (hne : ¬ B.reference =ᵐ[q] C.reference)
    {r : ℕ → ℝ} (hr : Tendsto (fun n => r n / √n) atTop (𝓝 0)) :
    ∀ᶠ x in inProbability P, r x.1 < |C.energy β Xs x - B.energy β Xs x| := by
  let A (n : ℕ) := {ω | |r n| < C.energy β Xs (n, ω) - B.energy β Xs (n, ω)}
  let D (n : ℕ) := {ω | |r n| < B.energy β Xs (n, ω) - C.energy β Xs (n, ω)}
  have ht : Tendsto (fun n => |r n| / √n) atTop (𝓝 0) := by
    simpa only [abs_div, abs_of_nonneg (sqrt_nonneg _), abs_zero] using hr.abs
  have h₂' : MemLp (C.contrast B) 2 q := by
    simpa only [contrast, neg_sub] using h₂.neg
  have hlim : Tendsto (fun n => P.real (A n) + P.real (D n)) atTop (𝓝 1) := by
    rw [← add_halves (1 : ℝ)]
    exact (B.half_of_tight C hb hc h₂ hβ hiid hB hC he hne ht).add
      (C.half_of_tight B hc hb h₂' hβ hiid hC hB he.symm (fun h => hne h.symm) ht)
  refine eventually_inProbability.mpr fun ε hε => ?_
  filter_upwards [hlim.eventually_const_lt (sub_lt_self _ hε)] with n hn
  have mB := B.measurable_energy hiid β n
  have mC := C.measurable_energy hiid β n
  have ma : NullMeasurableSet (A n) P := nullMeasurableSet_lt aemeasurable_const (mC.sub mB)
  have md : NullMeasurableSet (D n) P := nullMeasurableSet_lt aemeasurable_const (mB.sub mC)
  have hd : Disjoint (A n) (D n) := by
    intro s ha hb ω hω
    have h₁ := ha hω
    have h₂ := hb hω
    simp only [A, D, mem_ofPred_eq] at h₁ h₂
    exact (lt_asymm (sub_pos.mp ((abs_nonneg _).trans_lt h₁))
      (sub_pos.mp ((abs_nonneg _).trans_lt h₂))).elim
  refine (measureReal_mono (μ := P) (s₂ := (A n ∪ D n)ᶜ) ?_).trans ?_
  · rintro ω hω (ha | hd)
    · exact hω ((le_abs_self _).trans_lt (lt_of_lt_of_le ha (le_abs_self _)))
    · apply hω
      rw [abs_sub_comm]
      exact (le_abs_self _).trans_lt (lt_of_lt_of_le hd (le_abs_self _))
  rw [measureReal_compl₀ (ma.union md), probReal_univ, measureReal_union₀ md hd.aedisjoint]
  linarith

omit [IsProbabilityMeasure q] in
private theorem abs_penalty_sub :
    Tendsto (fun n => |B.penalty n - C.penalty n| / √n) atTop (𝓝 0) := by
  simpa only [← sub_div, abs_div, abs_of_nonneg (sqrt_nonneg _), sub_zero, abs_zero]
    using (B.penalty_div_sqrt.sub C.penalty_div_sqrt).abs


variable (D : I → Basin q) (H : J → Basin q)

/-- For cost-weighted and ordinary priors carried by the same basins
the cover conditions are automatic. More generally, a reference can
have many representatives and only visible references need to occur
on the opposite side. -/
theorem paired_of_tight (a : I) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hr : ∀ i, Tight P ((D i).residual β Xs))
    (hr' : ∀ j, Tight P ((H j).residual β Xs))
    (hs : SupportLaw P (energies D β Xs) (Visible D))
    (hs' : SupportLaw P (energies H β Xs) (Visible H))
    (hd : ∀ i, Visible D i → ∃ j, (D i).reference =ᵐ[q] (H j).reference)
    (hc : ∀ j, Visible H j → ∃ i, (H j).reference =ᵐ[q] (D i).reference) :
    Paired P (energies D β Xs) (energies H β Xs) (Visible D) (Visible H)
      (fun i j => (D i).reference =ᵐ[q] (H j).reference) (profiles D β) (profiles H β) where
  left := hs
  right := hs'
  gap i j _ _ he := (D i).gap_tight (H j) (hr i) (hr' j)
    ((D i).noise_sub_tight (H j) hiid he β)
  align := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hi : Visible D i
    · by_cases hj : Visible H j
      · by_cases he : (D i).reference =ᵐ[q] (H j).reference
        · exact Eventually.of_forall fun _ _ _ => he
        obtain ⟨k, hk⟩ := hd i hi
        obtain ⟨l, hl⟩ := hc j hj
        have hmin := ((visible_iff D i).mp hi).1 l
        have hmin' := ((visible_iff H j).mp hj).1 k
        rw [← (H j).loss_eq_of_reference (D l) hl] at hmin
        rw [← (D i).loss_eq_of_reference (H k) hk] at hmin'
        have hm : MemLp ((D i).contrast (H j)) 2 q :=
          (contrast_memLp D a i l h₂).ae_eq (EventuallyEq.rfl.sub hl.symm)
        let r (n : ℕ) := |(D i).penalty n - (H k).penalty n| +
          |(H j).penalty n - (D l).penalty n| + log n
        have hu : Tendsto (fun n => r n / √n) atTop (𝓝 0) := by
          simp only [r, add_div]
          simpa only [add_zero] using (((D i).abs_penalty_sub (H k)).add
            ((H j).abs_penalty_sub (D l))).add log_div_sqrt
        have hfar := (D i).far_of_distinct (H j) (hint i) ((hint l).congr hl.symm)
          hm hβ hiid (hr i) (hr' j) (le_antisymm hmin hmin') he hu
        filter_upwards [hfar, (D i).near_of_reference (H k) hiid hk (hr i) (hr' k),
          (H j).near_of_reference (D l) hiid hl (hr' j) (hr l)] with x hx hu hv hF hG
        have hf := hF l
        have hg := hG k
        simp only [energies] at hf hg
        simp only [r] at hx
        rcases lt_abs.mp hx with h | h
        · linarith [(abs_lt.mp hu).1, abs_nonneg ((H j).penalty x.1 - (D l).penalty x.1)]
        · linarith [(abs_lt.mp hv).1, abs_nonneg ((D i).penalty x.1 - (H k).penalty x.1)]
      · exact hs'.leaders.mono fun _ hx _ hg => (hj (hx j hg)).elim
    · exact hs.leaders.mono fun _ hx hf _ => (hi (hx i hf)).elim

end Basin


/-! ## Overlapping localizations

For a partition of unity the posterior of a phase is the expectation
of its membership weight. Counting the mass of each overlapping set
would count some parameters more than once. We retain all normalization
constants as in Chen et al., equations (6)–(8).
-/

variable {d : ℕ} {X : Type*} [MeasurableSpace X] {q : Measure X}
  {Xs : ℕ → Ω → X} {p : (Fin d → ℝ) → X → ℝ}
  {W : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ}
  {U : I → Set (Fin d → ℝ)} {ψ ρ : I → (Fin d → ℝ) → ℝ} {v : I → ℝ}

/-- A decomposition into local densities with positive weights.
It need only hold almost everywhere, and the weights may be unnormalized. -/
structure Localization (W : Set (Fin d → ℝ)) (φ : (Fin d → ℝ) → ℝ)
    (U : I → Set (Fin d → ℝ)) (ψ : I → (Fin d → ℝ) → ℝ) (v : I → ℝ) : Prop where
  subset : ∀ i, U i ⊆ W
  measurable : ∀ i, MeasurableSet (U i)
  pos : ∀ i, 0 < v i
  decompose : ∀ᵐ w ∂volume.restrict W, (∑ i, v i * (U i).indicator (ψ i) w) = φ w

namespace Localization

def localMass (φ : (Fin d → ℝ) → ℝ) (U : I → Set (Fin d → ℝ))
    (ρ : I → (Fin d → ℝ) → ℝ) (i : I) := ∫ w in U i, ρ i w * φ w

def localPrior (φ : (Fin d → ℝ) → ℝ) (U : I → Set (Fin d → ℝ))
    (ρ : I → (Fin d → ℝ) → ℝ) (i : I) (w : Fin d → ℝ) :=
  ρ i w * φ w / localMass φ U ρ i

omit [Fintype I] [Nonempty I] in
theorem normalized {i : I} (h : 0 < localMass φ U ρ i) :
    ∫ w in U i, localPrior φ U ρ i w = 1 := by
  unfold localPrior
  rw [integral_div]
  exact div_self h.ne'

omit [Nonempty I] in
theorem of_partition (hs : ∀ i, U i ⊆ W) (hm : ∀ i, MeasurableSet (U i))
    (hp : ∀ i, 0 < localMass φ U ρ i)
    (h : ∀ᵐ w ∂volume.restrict W, (∑ i, (U i).indicator (ρ i) w) = 1) :
    Localization W φ U (localPrior φ U ρ) (localMass φ U ρ) where
  subset := hs
  measurable := hm
  pos := hp
  decompose := by
    filter_upwards [h] with w hw
    refine (Finset.sum_congr rfl ?_).trans ((Finset.sum_mul _
      (fun i => (U i).indicator (ρ i) w) (φ w)).symm.trans ?_)
    · intro i _
      by_cases hi : w ∈ U i
      · simp only [indicator_of_mem hi, localPrior, mul_div_cancel₀ _ (hp i).ne']
      · simp [indicator_of_notMem hi]
    · rw [hw, one_mul]

variable (h : Localization W φ U ψ v)
include h

omit [Nonempty I] in
theorem tilt (g : (Fin d → ℝ) → ℝ) :
    Localization W (g * φ) U (fun i => g * ψ i) v where
  subset := h.subset
  measurable := h.measurable
  pos := h.pos
  decompose := by
    filter_upwards [h.decompose] with w hw
    rw [Pi.mul_apply, ← hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w ∈ U i
    · rw [indicator_of_mem hi, indicator_of_mem hi, Pi.mul_apply]
      ring
    · simp [indicator_of_notMem hi]

omit [Nonempty I] in
theorem integral (f : (Fin d → ℝ) → ℝ)
    (hint : ∀ i, IntegrableOn (fun w => f w * ψ i w) (U i)) :
    ∫ w in W, f w * φ w = ∑ i, v i * ∫ w in U i, f w * ψ i w := by
  let g i := (U i).indicator (fun w => f w * ψ i w)
  have hi (i) : Integrable (g i) (volume.restrict W) := by
    unfold g
    rw [integrable_indicator_iff (h.measurable i), IntegrableOn,
      Measure.restrict_restrict_of_subset (h.subset i)]
    exact hint i
  calc
    _ = ∫ w in W, ∑ i, v i * g i w := by
      refine integral_congr_ae ?_
      filter_upwards [h.decompose] with w hw
      rw [← hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [g]
      by_cases hu : w ∈ U i
      · rw [indicator_of_mem hu, indicator_of_mem hu]
        ring
      · simp [indicator_of_notMem hu]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (v i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [g]
      rw [integral_const_mul, setIntegral_indicator (h.measurable i),
        inter_eq_self_of_subset_right (h.subset i)]

omit [Nonempty I] [MeasurableSpace Ω] [MeasurableSpace X] in
theorem evidence_sum {β : ℝ} {n : ℕ} {ω : Ω}
    (hint : ∀ i, IntegrableOn (integrand p (ψ i) β Xs n ω) (U i)) :
    evidence p W φ β Xs n ω = ∑ i, v i * evidence p (U i) (ψ i) β Xs n ω :=
  h.integral (fun w => exp (-(n * β * empiricalNegativeLogLikelihood p Xs n ω w))) hint

omit [IsProbabilityMeasure P] in
/-- The local prior mass enters the free energy with a minus sign.
The posterior formula and the total free energy hold simultaneously. -/
theorem posterior_formula {w₀ : I → Fin d → ℝ}
    (hiid : IsIIDSample q Xs P)
    (hA : ∀ i, StandingAssumptions 2 q p (U i) (w₀ i))
    (hφ : ∀ i, FundamentalConditionII (ψ i) (U i))
    (hZ : ∀ i, ZeroSetConditions (excessLoss q p (w₀ i)) (ψ i) (U i))
    (β : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, let F := fun i => freeEnergy p (U i) (ψ i) β Xs n ω - log (v i)
             freeEnergy p W φ β Xs n ω = totalEnergy F ∧
             ∀ i, posterior F i =
               v i * evidence p (U i) (ψ i) β Xs n ω / evidence p W φ β Xs n ω := by
  have hc := ae_all_iff.mpr fun i => ae_regular (hA i) (hφ i) (hZ i) hiid n
  filter_upwards [hc] with ω hω
  have he := h.evidence_sum fun i => (hω i β).1
  have hl (i : I) : exp (-(freeEnergy p (U i) (ψ i) β Xs n ω - log (v i))) =
      v i * evidence p (U i) (ψ i) β Xs n ω := by
    rw [freeEnergy, neg_sub, sub_neg_eq_add, exp_add, exp_log (h.pos i),
      exp_log (hω i β).2]
  simp only [posterior_apply, totalEnergy, groupEnergy, hl, he]
  simp [freeEnergy, he]

end Localization

end Rati.SLT.Phase
