/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Probability

/-!
# Moving the loss gap through a singularity crossing

The parameter `δ i` adds a constant to the per-observation negative
log likelihood in basin `i` on the data support. Such a family is
realized by normalized models with an unobserved outcome. This makes
the free-energy comparison exact for *every* offset on the same data.

Three different statements are useful.

* The random indifference point has a tight error on the `1/(nβ)` scale.
* At offsets on the `log n/n` and `log log n/n` scales the leading
  coefficients can trade places. We keep β fixed in each use of SLT.
* For a whole interval of small **fixed** positive loss gaps, a single
  experiment switches winners between two sample sizes with arbitrarily
  high probability. This does not assert monotone sample paths.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Topology Real Set

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {β : ℝ} {F : (I → ℝ) → ℕ × Ω → I → ℝ} {s : I → Profile} {A : ℕ × Ω → ℝ}

/-- Additive excess reference loss on the support of the observations.
The exceptional event is independent of the choice of offsets. -/
def OffsetLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (F : (I → ℝ) → ℕ × Ω → I → ℝ) (β : ℝ) : Prop :=
  ∀ᶠ x in inProbability P, ∀ δ : I → ℝ, (∀ i, 0 ≤ δ i) →
    ∀ i, F δ x i = F 0 x i + x.1 * β * δ i

/-- The extra loss per observation that makes posterior odds of `j`
over `i` equal to `exp r`. -/
def criticalLoss (β : ℝ) (n : ℕ) (E : I → ℝ) (i j : I) (r : ℝ) :=
  (E j - E i + r) / (n * β)

namespace OffsetLaw

variable (law : OffsetLaw P F β)
include law

theorem odds_shift [Fintype I] [Nonempty I] (i j : I) :
    ∀ᶠ x in inProbability P, ∀ δ : I → ℝ, (∀ k, 0 ≤ δ k) →
      log (posterior (F δ x) j / posterior (F δ x) i) =
        F 0 x i - F 0 x j + x.1 * β * (δ i - δ j) := by
  filter_upwards [law] with x hx δ hδ
  rw [log_odds, hx δ hδ, hx δ hδ]
  ring

/-- An exact, sample-specific threshold for every target odds. This
comparison holds simultaneously for all nonnegative offset vectors. -/
theorem threshold [Fintype I] [Nonempty I] (hβ : 0 < β) (i j : I) :
    ∀ᶠ x in inProbability P, ∀ δ : I → ℝ, (∀ k, 0 ≤ δ k) → ∀ r : ℝ,
      (exp r < posterior (F δ x) j / posterior (F δ x) i ↔
        criticalLoss β x.1 (F 0 x) i j r < δ i - δ j) ∧
      (posterior (F δ x) j / posterior (F δ x) i = exp r ↔
        δ i - δ j = criticalLoss β x.1 (F 0 x) i j r) := by
  filter_upwards [law, horizon.eventually_gt_atTop 0] with x hx hn δ hδ r
  have hd : 0 < (x.1 : ℝ) * β := mul_pos (by exact_mod_cast hn) hβ
  rw [odds, exp_lt_exp, exp_eq_exp, hx δ hδ, hx δ hδ, criticalLoss, div_lt_iff₀ hd,
    eq_div_iff hd.ne']
  constructor <;> constructor <;> intro h <;> linarith

end OffsetLaw

namespace Expansion

variable (h : Expansion P (F 0) s A)
include h

/-- The random threshold differs from the score crossing by a tight
quantity divided by `nβ`, including at the multiplicity boundary. -/
theorem criticalLoss_tight (hβ : 0 < β) (i j : I) (r : ℝ) :
    Tight P (fun x => x.1 * β * (criticalLoss β x.1 (F 0 x) i j r -
      criticalLoss β x.1 (fun k => (s k).score x.1) i j r)) := by
  apply (h.gap i j).congr
  filter_upwards [horizon.eventually_gt_atTop 0] with x hx
  have hd : 0 < (x.1 : ℝ) * β := mul_pos (by exact_mod_cast hx) hβ
  simp only [criticalLoss, mul_sub, mul_div_cancel₀ _ hd.ne']
  ring

/-- First-order location of the transition for equal reference losses. -/
theorem criticalLoss_log (hβ : 0 < β) (i j : I) (he : (s i).linear = (s j).linear) :
    Tendsto (fun x => x.1 * β * criticalLoss β x.1 (F 0 x) i j 0 / log x.1)
      (inProbability P) (𝓝 ((s j).logCoeff - (s i).logCoeff)) := by
  have h₁ := (h.gap i j).div_tendsto_zero Profile.log_top
  have h₂ := (Profile.logLog_div_log.comp (horizon (P := P))).const_mul
    ((s i).logLogCoeff - (s j).logLogCoeff)
  have ht := (tendsto_const_nhds (x := (s j).logCoeff - (s i).logCoeff)).add (h₁.add h₂)
  rw [mul_zero, add_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [horizon.eventually_gt_atTop 0,
    (Profile.log_top.comp horizon).eventually_gt_atTop 0] with x hn hl
  have hx : 0 < (x.1 : ℝ) * β := mul_pos (by exact_mod_cast hn) hβ
  simp only [Function.comp_apply] at hl
  simp only [Function.comp_apply, criticalLoss, mul_div_cancel₀ _ hx.ne', Profile.score, he]
  field_simp
  ring

/-- Second-order location, even when the RLCTs agree. -/
theorem criticalLoss_logLog (hβ : 0 < β) (i j : I) (he : (s i).linear = (s j).linear) :
    Tendsto (fun x => (x.1 * β * criticalLoss β x.1 (F 0 x) i j 0 -
      ((s j).logCoeff - (s i).logCoeff) * log x.1) / log (log x.1))
      (inProbability P) (𝓝 ((s i).logLogCoeff - (s j).logLogCoeff)) := by
  have ht := (h.gap i j).div_tendsto_zero (tendsto_log_atTop.comp Profile.log_top)
  have hu := ht.add (tendsto_const_nhds (x := (s i).logLogCoeff - (s j).logLogCoeff))
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [horizon.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (Profile.log_top.comp horizon)).eventually_gt_atTop 0] with x hn hl
  have hx : 0 < (x.1 : ℝ) * β := mul_pos (by exact_mod_cast hn) hβ
  simp only [Function.comp_apply] at hl
  simp only [Function.comp_apply, criticalLoss, mul_div_cancel₀ _ hx.ne', Profile.score, he]
  field_simp
  ring

end Expansion

/-- A change in the per-sample loss of
`a + (b log n - d log log n)/n`, specified by a triple of real coefficients. -/
def schedule (v : I → Profile) (n : ℕ) (i : I) := (v i).score n / n

/-- Incorporating such a loss change at fixed β into a singular profile. -/
def Profile.shift (a : Profile) (β : ℝ) (v : Profile) : Profile :=
  ⟨a.linear + β * v.linear, a.logCoeff + β * v.logCoeff,
    a.logLogCoeff + β * v.logLogCoeff⟩

/-- The effective RLCT at the critical scale `a log n/n` is shifted
by `β a`. At equality a still smaller loss change can compete with the
multiplicity. The original model keeps its original RLCT. -/
theorem OffsetLaw.expansion (law : OffsetLaw P F β) (h : Expansion P (F 0) s A)
    (v : I → Profile) (hv : ∀ᶠ n in atTop, ∀ k, 0 ≤ schedule v n k) :
    Expansion P (fun x => F (schedule v x.1) x) (fun i => (s i).shift β (v i)) A := by
  intro i
  refine (h i).congr ?_
  filter_upwards [law, horizon.eventually hv, horizon.eventually_gt_atTop 0] with x hx hv' hn
  have hx' : (x.1 : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hx _ hv']
  unfold schedule Profile.shift Profile.score
  dsimp only
  field_simp
  ring

section Switch

variable [Fintype I] [Nonempty I] [DecidableEq I] {i j : I} {ρ η : ℝ}

/-- Every basin except `j` incurs the same extra loss. This leaves all
odds between the penalized basins unchanged. -/
def charge (j : I) (c : ℝ) (k : I) : ℝ := if k = j then 0 else c

omit [Fintype I] [Nonempty I] in
theorem charge_nonneg (j : I) {c : ℝ} (hc : 0 ≤ c) (k : I) : 0 ≤ charge j c k := by
  unfold charge
  split <;> simp [hc]

/-- A fraction `ρ` of the deterministic crossing, measured in units of
loss per observation. -/
def window (s : I → Profile) (β ρ : ℝ) (i j : I) (n : ℕ) :=
  ρ * ((s j).score n - (s i).score n) / (n * β)

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem window_pos (hβ : 0 < β) (hρ : 0 < ρ) (hij : (s i).Ahead (s j)) :
    ∀ᶠ n in atTop, 0 < window s β ρ i j n := by
  filter_upwards [eventually_gt_atTop 0, hij.gap.eventually_gt_atTop 0] with n hn he
  exact div_pos (mul_pos hρ he) (mul_pos (by exact_mod_cast hn) hβ)

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem window_zero (β ρ : ℝ) (he : (s i).linear = (s j).linear) :
    Tendsto (window s β ρ i j) atTop (𝓝 0) := by
  have h := (((s j).score_div.sub (s i).score_div).const_mul ρ).div_const β
  rw [he, sub_self, mul_zero, zero_div] at h
  refine h.congr fun n => ?_
  unfold window
  ring

omit [DecidableEq I] in
private theorem margin (i : I) (hη : 0 < η) :
    ∃ b : ℝ, ∀ E : I → ℝ, (∀ k, k ≠ i → b ≤ E k - E i) → 1 - η < posterior E i := by
  classical
  have ht := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
    ((Finset.univ.erase i).card : ℝ)
  rw [mul_zero] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  refine ⟨b, fun E he => ?_⟩
  have h := (escape_le E i he).trans_lt hb
  linarith

namespace OffsetLaw

variable (law : OffsetLaw P F β) (h : Expansion P (F 0) s A)
include law h

/-- Uniformly below a fixed fraction of the crossing, the simpler
basin wins. The good event works for the *whole interval* of offsets. -/
theorem below_window (hβ : 0 < β) (hρ : ρ < 1) (hη : 0 < η)
    (hi : ∀ k, k ≠ i → (s i).Ahead (s k)) (hij : i ≠ j) :
    ∀ᶠ x in inProbability P, ∀ c ∈ Icc 0 (window s β ρ i j x.1),
      1 - η < posterior (F (charge j c) x) i := by
  obtain ⟨b, hb⟩ := margin i hη
  have hall : ∀ᶠ x in inProbability P, ∀ k, k ≠ i → k ≠ j →
      b ≤ F 0 x k - F 0 x i := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k = i
    · exact Eventually.of_forall fun _ he => (he hk).elim
    exact ((h.phaseLaw.separate i k (hi k hk)).eventually_ge_atTop b).mono fun _ hx _ _ => hx
  have hj := (h.gap i j).add_atTop
    (((hi j hij.symm).gap.comp horizon).const_mul_atTop (sub_pos.mpr hρ))
  filter_upwards [law, horizon.eventually_gt_atTop 0, hall, hj.eventually_ge_atTop b]
    with x hx hn hu hl c hc
  apply hb
  intro k hk
  rw [hx _ (charge_nonneg j hc.1), hx _ (charge_nonneg j hc.1)]
  simp only [charge, ite_eq_right hij]
  by_cases e : k = j
  · subst k
    rw [ite_eq_left rfl]
    have hd : 0 < (x.1 : ℝ) * β := mul_pos (by exact_mod_cast hn) hβ
    have hc' := (le_div_iff₀ hd).mp hc.2
    dsimp only [Function.comp_apply] at hl
    linarith
  · rw [ite_eq_right e, add_sub_add_right_eq_sub]
    exact hu k hk e

/-- Uniformly above any factor greater than one times the crossing,
the more accurate basin wins. Other basins may tie each other. -/
theorem above_window (hβ : 0 < β) (hρ : 1 < ρ) (hη : 0 < η)
    (hi : ∀ k, k ≠ i → (s i).Ahead (s k)) (hij : i ≠ j) :
    ∀ᶠ x in inProbability P, ∀ c : ℝ, window s β ρ i j x.1 ≤ c →
      1 - η < posterior (F (charge j c) x) j := by
  obtain ⟨b, hb⟩ := margin j hη
  have hall : ∀ᶠ x in inProbability P, ∀ k, 0 ≤ F 0 x k - F 0 x i := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k = i
    · exact Eventually.of_forall fun _ => by simp [hk]
    exact (h.phaseLaw.separate i k (hi k hk)).eventually_ge_atTop 0
  have hj := (h.gap j i).add_atTop
    (((hi j hij.symm).gap.comp horizon).const_mul_atTop (sub_pos.mpr hρ))
  filter_upwards [law, horizon.eventually_gt_atTop 0, hall, hj.eventually_ge_atTop b,
    horizon.eventually (window_pos hβ (one_pos.trans hρ) (hi j hij.symm))]
    with x hx hn hu hl hw c hc
  apply hb
  intro k hk
  have h₀ := charge_nonneg j (hw.le.trans hc)
  rw [hx _ h₀, hx _ h₀]
  simp only [charge, ite_eq_right hk, ite_true]
  have hd : 0 < (x.1 : ℝ) * β := mul_pos (by exact_mod_cast hn) hβ
  have hc' := (div_le_iff₀ hd).mp hc
  dsimp only [Function.comp_apply] at hl
  linarith [hu k]

/-- At a fixed positive offset, equal base linear terms imply eventual
concentration on the accurate basin. -/
theorem fixed_gap (hβ : 0 < β) (he : (s i).linear = (s j).linear)
    (hi : ∀ k, k ≠ i → (s i).Ahead (s k)) (hij : i ≠ j) {c : ℝ} (hc : 0 < c) :
    TendstoInMeasure P (fun n ω => posterior (F (charge j c) (n, ω)) j)
      atTop (fun _ => 1) := by
  rw [← tendsto_inProbability_iff (f := fun x => posterior (F (charge j c) x) j)]
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun x => ((posterior _).le_one j).trans_lt ha⟩
  filter_upwards [law.above_window h hβ (by norm_num : (1 : ℝ) < 2)
    (sub_pos.mpr ha) hi hij, horizon.eventually ((window_zero β 2 he).eventually
      (gt_mem_nhds hc))] with x hx hx'
  simpa only [sub_sub_cancel] using hx c hx'.le

/-- **A switch on one data stream with the model held fixed.**
For every sufficiently large early horizon and every fixed positive
gap up to the displayed window, at every sufficiently late horizon
the two opposite high-confidence posterior decisions occur jointly.
The late horizon may depend on the gap. -/
theorem sample_size_switch (hβ : 0 < β) (he : (s i).linear = (s j).linear)
    (hi : ∀ k, k ≠ i → (s i).Ahead (s k)) (hij : i ≠ j)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < window s β ρ i j n ∧
      ∀ c ∈ Ioc 0 (window s β ρ i j n), ∀ᶠ m in atTop, n < m ∧
        P.real {ω | ¬ (1 - η < posterior (F (charge j c) (n, ω)) i ∧
          1 - η < posterior (F (charge j c) (m, ω)) j)} ≤ ε := by
  have h₁ := law.below_window h hβ hρ' hη hi hij
  filter_upwards [eventually_inProbability.mp h₁ _ (half_pos hε),
    window_pos hβ hρ (hi j hij.symm)] with n hn hw
  refine ⟨hw, fun c hc => ?_⟩
  have h₂ := (tendsto_inProbability_iff
    (f := fun x => posterior (F (charge j c) x) j)).mpr
    (law.fixed_gap h hβ he hi hij hc.1)
  filter_upwards [eventually_gt_atTop n, eventually_inProbability.mp
    (h₂.eventually (lt_mem_nhds (sub_lt_self 1 hη))) _ (half_pos hε)] with m hm hm'
  refine ⟨hm, (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hm').trans_eq (add_halves ε)))⟩
  intro ω hω
  exact or_iff_not_imp_right.mpr fun hlate hearly =>
    hω ⟨hearly c ⟨hc.1.le, hc.2⟩, not_not.mp hlate⟩

end OffsetLaw

end Switch

end Rati.SLT.Phase
