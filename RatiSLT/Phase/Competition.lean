/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Channel
import SLT.VolumeScaling.Laplace.Scale

/-!
# Competition between local free energies

The posterior is the normalized exponential of the negative *local free
energies*. These can already include basin prior masses. All identities in
the first section hold at one sample and one temperature. The convergence
criterion works over any filter, including convergence in probability.

A profile records the coefficients of `n`, `log n` and `-log log n`.
Allowing real coefficients also covers shrinking misspecification gaps
and changing prior masses. We keep the remainder in finite-sample
thresholds. Dropping it gives the crossing of the leading scores only.
-/

noncomputable section

namespace Rati.SLT.Phase

open Rati.Learning Filter Topology Real

section Posterior

variable {I α : Type*} [Fintype I] [Nonempty I] {l : Filter α}

theorem partition_pos (F : I → ℝ) : 0 < ∑ i, exp (-F i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

/-- A draw of the basin index conditional on the data. -/
def posterior (F : I → ℝ) : ProbDist I ℝ :=
  ProbDist.ofNonnegWeights (fun i => exp (-F i)) (fun _ => (exp_pos _).le) (partition_pos F)

theorem posterior_apply (F : I → ℝ) (i : I) :
    posterior F i = exp (-F i) / ∑ j, exp (-F j) := rfl

theorem posterior_pos (F : I → ℝ) (i : I) : 0 < posterior F i :=
  div_pos (exp_pos _) (partition_pos F)

/-- Exact posterior odds, independent of the number and energies of all
other basins. -/
theorem odds (F : I → ℝ) (i j : I) :
    posterior F i / posterior F j = exp (F j - F i) := by
  rw [posterior_apply, posterior_apply, div_div_div_cancel_right₀ (partition_pos F).ne',
    ← exp_sub]
  ring_nf

theorem log_odds (F : I → ℝ) (i j : I) :
    log (posterior F i / posterior F j) = F j - F i := by
  rw [odds, log_exp]

theorem preferred_iff (F : I → ℝ) (i j : I) :
    posterior F j < posterior F i ↔ F i < F j := by
  rw [posterior_apply, posterior_apply, div_lt_div_iff_of_pos_right (partition_pos F),
    exp_lt_exp, neg_lt_neg_iff]

theorem posterior_eq_inv_sum (F : I → ℝ) (i : I) :
    posterior F i = (∑ j, exp (F i - F j))⁻¹ := by
  simp_rw [← odds, ← Finset.sum_div, (posterior F).sum_eq_one, one_div, inv_inv]

theorem posterior_le_odds (F : I → ℝ) (i j : I) :
    posterior F i ≤ exp (F j - F i) := by
  rw [← odds]
  exact le_div_self ((posterior F).nonneg i) (posterior_pos F j) ((posterior F).le_one j)

/-- One comparison constant for all additive energy shifts `w` and
all nonnegative observables `g`. Indicators give arbitrary basin unions.
The shifts can encode any positive prior odds. -/
def PosteriorBounds (C : ℝ) (F G : I → ℝ) : Prop :=
  ∀ w g : I → ℝ, (∀ i, 0 ≤ g i) →
    (posterior (F + w)).expect g ≤ C * (posterior (G + w)).expect g ∧
    (posterior (G + w)).expect g ≤ C * (posterior (F + w)).expect g

/-- Bounded errors in energy differences suffice for multiplicative
control of expectations. The bound is independent of the number of basins. -/
theorem posterior_bounds {F G : I → ℝ} {d : ℝ}
    (h : ∀ i j, |F i - F j - (G i - G j)| ≤ d) : PosteriorBounds (exp d) F G := by
  intro w g hg
  have H (U V : I → ℝ) (he : ∀ i j, V i - V j - (U i - U j) ≤ d) :
      (posterior (U + w)).expect g ≤ exp d * (posterior (V + w)).expect g := by
    rw [ProbDist.expect, ProbDist.expect, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hg i)
    rw [posterior_eq_inv_sum, posterior_eq_inv_sum, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)
        (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty),
      one_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← exp_add, exp_le_exp, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    linarith [he i j]
  exact ⟨H F G fun i j => by linarith [(abs_le.mp (h i j)).1],
    H G F fun i j => (abs_le.mp (h i j)).2⟩

/-- A log margin against every rival bounds the entire escaping mass.
The factor is the number of rivals. -/
theorem escape_le [DecidableEq I] (F : I → ℝ) (i : I) {b : ℝ}
    (h : ∀ j, j ≠ i → b ≤ F j - F i) :
    1 - posterior F i ≤ (Finset.univ.erase i).card * exp (-b) := by
  have e := Finset.sum_erase_add Finset.univ (posterior F).prob (Finset.mem_univ i)
  rw [(posterior F).sum_eq_one] at e
  rw [← eq_sub_of_add_eq e]
  refine (Finset.sum_le_sum (g := fun _ => exp (-b)) fun j hj =>
    (posterior_le_odds F j i).trans (exp_le_exp.mpr ?_)).trans_eq (by simp)
  linarith [h j (Finset.mem_erase.mp hj).1]

/-- A divergent gap kills a rival, even when there is no unique winner. -/
theorem posterior_tendsto_zero {F : α → I → ℝ} {i j : I}
    (h : Tendsto (fun x => F x j - F x i) l atTop) :
    Tendsto (fun x => posterior (F x) j) l (𝓝 0) := by
  have hu : Tendsto (fun x => exp (F x i - F x j)) l (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun x => (posterior (F x)).nonneg j) (fun x => posterior_le_odds (F x) j i)

/-- For finite competition, concentration is *equivalent* to divergence
of every competing free-energy gap. No assumptions on fluctuations. -/
theorem posterior_tendsto_one_iff (F : α → I → ℝ) (i : I) :
    Tendsto (fun x => posterior (F x) i) l (𝓝 1) ↔
      ∀ j, j ≠ i → Tendsto (fun x => F x j - F x i) l atTop := by
  classical
  constructor
  · intro hi j hji
    have hz : Tendsto (fun x => posterior (F x) j) l (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
      rw [sub_self] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun x => (posterior (F x)).nonneg j) fun x => ?_
      rw [le_sub_iff_add_le]
      have e := Finset.sum_erase_add Finset.univ (posterior (F x)).prob (Finset.mem_univ i)
      rw [(posterior (F x)).sum_eq_one] at e
      exact (add_le_add_left (Finset.single_le_sum
        (f := (posterior (F x)).prob) (fun k _ => (posterior (F x)).nonneg k)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)) _).trans_eq e
    have hd := hz.div hi one_ne_zero
    rw [zero_div] at hd
    have ho := tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hd, Eventually.of_forall fun x =>
        div_pos (posterior_pos (F x) j) (posterior_pos (F x) i)⟩)
    simpa only [Function.comp_def, Pi.div_apply, log_odds, neg_sub] using
      tendsto_neg_atBot_atTop.comp ho
  · intro h
    have hz := tendsto_finsetSum (a := fun _ => (0 : ℝ)) (Finset.univ.erase i)
      (fun j hj => posterior_tendsto_zero (h j (Finset.mem_erase.mp hj).1))
    rw [Finset.sum_const_zero] at hz
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    rw [sub_zero] at ht
    refine ht.congr (fun x => ?_)
    have e := Finset.sum_erase_add Finset.univ (posterior (F x)).prob (Finset.mem_univ i)
    rw [(posterior (F x)).sum_eq_one] at e
    exact sub_eq_of_eq_add' e.symm

/-- Coexistence with limiting gaps. Any number of basins may survive.
The normalizer can be computed relative to the chosen basin. -/
theorem posterior_tendsto_of_ratios (F : α → I → ℝ) (i : I) (r : I → ℝ)
    (h : ∀ j, Tendsto (fun x => exp (F x i - F x j)) l (𝓝 (r j)))
    (hr : 0 < ∑ j, r j) :
    Tendsto (fun x => posterior (F x) i) l (𝓝 (∑ j, r j)⁻¹) := by
  simp_rw [posterior_eq_inv_sum]
  exact (tendsto_finsetSum _ fun j _ => h j).inv₀ hr.ne'

end Posterior

/-- Coefficients in `linear * n + logCoeff * log n - logLogCoeff * log log n`. -/
@[ext] structure Profile where
  linear : ℝ
  logCoeff : ℝ
  logLogCoeff : ℝ

namespace Profile

/-- Fixed inverse temperature and a local loss minimum of type `(λ,m)`. -/
def basin (β L lam : ℝ) (m : ℕ) : Profile := ⟨β * L, lam, m - 1⟩

def score (a : Profile) (n : ℕ) : ℝ :=
  a.linear * n + a.logCoeff * log n - a.logLogCoeff * log (log n)

/-- Smaller extensive cost, then smaller learning coefficient, then
*larger* multiplicity. -/
def Ahead (a b : Profile) : Prop :=
  a.linear < b.linear ∨ a.linear = b.linear ∧
    (a.logCoeff < b.logCoeff ∨ a.logCoeff = b.logCoeff ∧ b.logLogCoeff < a.logLogCoeff)

/-- Recover the vendored volume-scaling normalization, including its sign
and multiplicity convention. -/
theorem exp_neg_score (β L lam : ℝ) (m n : ℕ) (hn : 1 < (n : ℝ)) :
    exp (-(basin β L lam m).score n) =
      exp (-(n * β * L)) * SingularLearningTheory.laplaceScale lam m n := by
  have hn' := one_pos.trans hn
  rw [SingularLearningTheory.laplaceScale, Real.rpow_def_of_pos hn',
    Real.rpow_def_of_pos (log_pos hn), ← exp_add, ← exp_add]
  unfold score basin
  congr 1
  ring

theorem basin_ahead_iff {β L L' lam lam' : ℝ} {m m' : ℕ} (hβ : 0 < β) :
    (basin β L lam m).Ahead (basin β L' lam' m') ↔
      L < L' ∨ L = L' ∧ (lam < lam' ∨ lam = lam' ∧ m' < m) := by
  simp [Ahead, basin, mul_lt_mul_iff_right₀ hβ, mul_right_inj' hβ.ne']

theorem trichotomy (a b : Profile) : a.Ahead b ∨ a = b ∨ b.Ahead a := by
  rcases lt_trichotomy a.linear b.linear with h | h | h
  · exact .inl (.inl h)
  · rcases lt_trichotomy a.logCoeff b.logCoeff with u | u | u
    · exact .inl (.inr ⟨h, .inl u⟩)
    · rcases lt_trichotomy a.logLogCoeff b.logLogCoeff with v | v | v
      · exact .inr (.inr (.inr ⟨h.symm, .inr ⟨u.symm, v⟩⟩))
      · exact .inr (.inl (Profile.ext h u v))
      · exact .inl (.inr ⟨h, .inr ⟨u, v⟩⟩)
    · exact .inr (.inr (.inr ⟨h.symm, .inl u⟩))
  · exact .inr (.inr (.inl h))

theorem not_ahead_self (a : Profile) : ¬ a.Ahead a := by simp [Ahead]

theorem log_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_div : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem logLog_div_log :
    Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) :=
  log_div.comp log_top

/-- Continuous effective sample size, for instance n times an adaptive
inverse temperature. On natural arguments this is definitionally score. -/
def realScore (a : Profile) (s : ℝ) : ℝ :=
  a.linear * s + a.logCoeff * log s - a.logLogCoeff * log (log s)

theorem realPenalty_div (b c : ℝ) :
    Tendsto (fun s : ℝ => (b * log s - c * log (log s)) / s) atTop (𝓝 0) := by
  have h := (log_div.const_mul b).sub
    (((log_div.comp tendsto_log_atTop).mul log_div).const_mul c)
  simp only [mul_zero, sub_zero, Function.comp_def] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0] with s hs
  rw [div_mul_div_cancel₀ hs.ne']
  ring

theorem penalty_div (b c : ℝ) :
    Tendsto (fun n : ℕ => (b * log n - c * log (log n)) / (n : ℝ)) atTop (𝓝 0) :=
  (realPenalty_div b c).comp tendsto_natCast_atTop_atTop

theorem realScore_div (a : Profile) :
    Tendsto (fun s => a.realScore s / s) atTop (𝓝 a.linear) := by
  have h := (tendsto_const_nhds (x := a.linear)).add (realPenalty_div a.logCoeff a.logLogCoeff)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  unfold realScore
  field_simp
  ring

theorem score_div (a : Profile) :
    Tendsto (fun n : ℕ => a.score n / (n : ℝ)) atTop (𝓝 a.linear) :=
  a.realScore_div.comp tendsto_natCast_atTop_atTop

theorem gap_of_linear {α : Type*} {l : Filter α} {f g : α → ℝ} {a : ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto (fun x => g x / f x) l (𝓝 a))
    (ha : 0 < a) : Tendsto g l atTop := by
  refine (hf.atTop_mul_pos ha hg).congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0] with x hx
  exact mul_div_cancel₀ _ hx.ne'

theorem Ahead.realGap {a b : Profile} (h : a.Ahead b) :
    Tendsto (fun s => b.realScore s - a.realScore s) atTop atTop := by
  rcases h with h | ⟨he, h | ⟨hl, h⟩⟩
  · apply gap_of_linear (tendsto_id (α := ℝ)) _ (sub_pos.mpr h)
    simpa only [sub_div, id_eq] using b.realScore_div.sub a.realScore_div
  · apply gap_of_linear tendsto_log_atTop _ (sub_pos.mpr h)
    have ht := (tendsto_const_nhds (x := b.logCoeff - a.logCoeff)).add
      ((log_div.comp tendsto_log_atTop).const_mul (a.logLogCoeff - b.logLogCoeff))
    rw [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0] with n hn
    simp only [realScore, he, Function.comp_apply]
    field_simp
    ring
  · refine ((tendsto_log_atTop.comp tendsto_log_atTop).const_mul_atTop
      (sub_pos.mpr h)).congr fun n => ?_
    simp only [realScore, he, hl, Function.comp_apply]
    ring

theorem Ahead.gap {a b : Profile} (h : a.Ahead b) :
    Tendsto (fun n : ℕ => b.score n - a.score n) atTop atTop :=
  h.realGap.comp tendsto_natCast_atTop_atTop

theorem gap_iff (a b : Profile) :
    Tendsto (fun n => b.score n - a.score n) atTop atTop ↔ a.Ahead b := by
  refine ⟨fun h => ?_, Ahead.gap⟩
  rcases trichotomy a b with h' | rfl | h'
  · exact h'
  · obtain ⟨n, hn⟩ := (h.eventually_gt_atTop 0).exists
    exact (lt_irrefl _ (sub_pos.mp hn)).elim
  · obtain ⟨n, hn, hn'⟩ := ((h.eventually_gt_atTop 0).and
      (h'.gap.eventually_gt_atTop 0)).exists
    exact (lt_asymm (sub_pos.mp hn) (sub_pos.mp hn')).elim

end Profile

section Candidates

variable {I : Type*}

/-- All basins on the best stratum, including exact ties. -/
def Optimal (s : I → Profile) (i : I) : Prop := ∀ j, ¬ (s j).Ahead (s i)

theorem Optimal.eq_or_ahead {s : I → Profile} {i : I} (hi : Optimal s i) (j : I) :
    s i = s j ∨ (s i).Ahead (s j) := by
  rcases Profile.trichotomy (s i) (s j) with h | h | h
  · exact Or.inr h
  · exact Or.inl h
  · exact (hi j h).elim

theorem Optimal.eq_of_optimal {s : I → Profile} {i j : I} (hi : Optimal s i)
    (hj : Optimal s j) : s i = s j :=
  (hi.eq_or_ahead j).resolve_right (hj i)

theorem exists_optimal [Finite I] [Nonempty I] (s : I → Profile) : ∃ i, Optimal s i := by
  let := Fintype.ofFinite I
  have h : ∀ᶠ n in atTop, ∀ i j, (s j).Ahead (s i) → (s j).score n < (s i).score n := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : (s j).Ahead (s i)
    · exact (h.gap.eventually_gt_atTop 0).mono fun _ hn _ => sub_pos.mp hn
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => (s i).score n)
    Finset.univ_nonempty
  exact ⟨i, fun j hj => (hi j (Finset.mem_univ _)).not_gt (hn i j hj)⟩

end Candidates

section Threshold

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Exact inverse-temperature crossing for log odds `r` when the
non-extensive contributions are `u` and `v`. In applications these can
depend on the temperature, in which case this is a pointwise test. -/
def criticalBeta (n L L' u v r : ℝ) : ℝ := (u - v + r) / (n * (L' - L))

/-- Exact temperature threshold for any target odds. -/
theorem odds_threshold {F : I → ℝ} {i j : I} {n β L L' u v r : ℝ}
    (hn : 0 < n) (hL : L < L') (hi : F i = n * β * L + u) (hj : F j = n * β * L' + v) :
    exp r < posterior F i / posterior F j ↔ criticalBeta n L L' u v r < β := by
  rw [odds, exp_lt_exp, hi, hj, criticalBeta, div_lt_iff₀ (mul_pos hn (sub_pos.mpr hL))]
  constructor <;> intro h <;> linarith

theorem odds_at_threshold {F : I → ℝ} {i j : I} {n β L L' u v r : ℝ}
    (hn : 0 < n) (hL : L < L') (hi : F i = n * β * L + u) (hj : F j = n * β * L' + v) :
    posterior F i / posterior F j = exp r ↔ β = criticalBeta n L L' u v r := by
  rw [odds, exp_eq_exp, hi, hj, criticalBeta, eq_div_iff (mul_pos hn (sub_pos.mpr hL)).ne']
  constructor <;> intro h <;> linarith

/-- A guaranteed margin from two interval estimates on local free
energies, valid simultaneously for every configuration of the other basins. -/
theorem odds_bounds {F : I → ℝ} {i j : I} {u v a b : ℝ}
    (hi : |F i - u| ≤ a) (hj : |F j - v| ≤ b) :
    exp (v - u - (a + b)) ≤ posterior F i / posterior F j ∧
      posterior F i / posterior F j ≤ exp (v - u + (a + b)) := by
  rw [odds, exp_le_exp, exp_le_exp]
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  obtain ⟨hl', hu'⟩ := abs_le.mp hj
  constructor <;> linarith

end Threshold

end Rati.SLT.Phase
