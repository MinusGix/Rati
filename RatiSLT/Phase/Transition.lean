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
  high probability. Inverting the penalty gives explicit early and late
  horizons including the log-log correction, without path monotonicity.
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

/-! ## Inverting the singularity penalty

At a fixed loss advantage `c` write `t = 1 / (β c)`. The leading
score crossing solves `n / t = a log n + b log log n`, where `a`
is the RLCT disadvantage and `b` the multiplicity disadvantage.
The following two-term location is accurate up to a bounded error
in log odds. It also covers a pure multiplicity crossing (`a = 0`).
-/

namespace SampleSize

variable {a b : ℝ}

/-- Center of the switch in units of `t` samples. -/
def center (a b t : ℝ) : ℝ :=
  a * log t + (a + b) * log (log t) + a * log a

/-- A horizon displaced by `x` units from the deterministic center. -/
def index (a b x t : ℝ) : ℕ := ⌊t * (center a b t + x)⌋₊

private theorem center_div (a b : ℝ) :
    Tendsto (fun t => center a b t / log t) atTop (𝓝 a) := by
  have h := ((tendsto_const_nhds (x := a)).add
    ((Profile.log_div.comp tendsto_log_atTop).const_mul (a + b))).add
    (tendsto_log_atTop.const_div_atTop (a * log a))
  simp only [mul_zero, add_zero, Function.comp_def] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0] with t ht
  unfold center
  field_simp

theorem center_top (h : 0 < a ∨ a = 0 ∧ 0 < b) :
    Tendsto (center a b) atTop atTop := by
  rcases h with ha | ⟨rfl, hb⟩
  · exact Profile.gap_of_linear tendsto_log_atTop (center_div a b) ha
  · unfold center
    simpa [Function.comp_def] using
      (tendsto_log_atTop.comp tendsto_log_atTop).const_mul_atTop hb

theorem index_top (h : 0 < a ∨ a = 0 ∧ 0 < b) (x : ℝ) :
    Tendsto (index a b x) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (tendsto_id.atTop_mul_atTop₀ ((center_top h).atTop_add (tendsto_const_nhds (x := x))))

private theorem rounded (h : 0 < a ∨ a = 0 ∧ 0 < b) (x : ℝ) :
    Tendsto (fun t => index a b x t / t - center a b t) atTop (𝓝 x) := by
  have hl := (tendsto_const_nhds (x := x)).sub (tendsto_id.const_div_atTop 1)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have he := Nat.lt_floor_add_one (t * (center a b t + x))
    change x - 1 / t ≤ _ / t - _
    unfold index
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0, (center_top h).eventually_gt_atTop (-x)] with t ht he
    rw [sub_le_iff_le_add, div_le_iff₀ ht, add_comm x, mul_comm]
    exact Nat.floor_le (mul_nonneg ht.le (by linarith))

theorem inversion (h : 0 < a ∨ a = 0 ∧ 0 < b) (x : ℝ) :
    Tendsto (fun t =>
      index a b x t / t - (a * log (index a b x t) + b * log (log (index a b x t))))
      atTop (𝓝 x) := by
  let n := index a b x
  have hr := rounded h x
  have ht : Tendsto (fun t => n t / t) atTop atTop := by
    refine ((center_top h).atTop_add hr).congr fun t => ?_
    dsimp [n]
    ring
  have hd : Tendsto (fun t => n t / t / log t) atTop (𝓝 a) := by
    have hh := (center_div a b).add (hr.div_atTop tendsto_log_atTop)
    rw [add_zero] at hh
    refine hh.congr fun t => ?_
    dsimp [n]
    ring
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (index_top h x)
  have hl : Tendsto (fun t => log (n t) / log t) atTop (𝓝 1) := by
    have h' := (((Profile.log_div.comp ht).mul hd).add_const 1)
    rw [zero_mul, zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [hp.eventually_gt_atTop 1, eventually_gt_atTop 1] with t hn h₁
    change 1 < (n t : ℝ) at hn
    have hn' := one_pos.trans hn
    have h₁' := one_pos.trans h₁
    have h₂ := log_pos h₁
    simp only [Function.comp_apply, Real.log_div hn'.ne' h₁'.ne']
    field_simp
    ring
  have hll : Tendsto (fun t => log (log (n t)) - log (log t)) atTop (𝓝 0) := by
    have hh := hl.log one_ne_zero
    rw [Real.log_one] at hh
    refine hh.congr' ?_
    filter_upwards [hp.eventually_gt_atTop 1, eventually_gt_atTop 1] with t hn h₁
    exact Real.log_div (log_pos hn).ne' (log_pos h₁).ne'
  have ha : Tendsto (fun t => a * (log (n t) - log t - log (log t) - log a))
      atTop (𝓝 0) := by
    by_cases he : a = 0
    · simp [he]
    have hh := ((hd.log he).sub_const (log a)).const_mul a
    rw [sub_self, mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hp.eventually_gt_atTop 1, eventually_gt_atTop 1] with t hn h₁
    change 1 < (n t : ℝ) at hn
    have hn' := one_pos.trans hn
    have h₁' := one_pos.trans h₁
    rw [Real.log_div (div_ne_zero hn'.ne' h₁'.ne') (log_pos h₁).ne',
      Real.log_div hn'.ne' h₁'.ne']
  have hf := (hr.sub ha).sub (hll.const_mul b)
  rw [mul_zero, sub_zero, sub_zero] at hf
  refine hf.congr fun t => ?_
  unfold center n
  ring

/-- Signed distance from the deterministic transition in log-odds units. -/
def advantage (a b β c : ℝ) (n : ℕ) :=
  n * β * c - (a * log n + b * log (log n))

/-- Inversion with a prescribed ambiguity width and any eventual
side condition on both horizons. Useful for transferring error bounds
on posterior decisions to error bounds on common observations. -/
theorem bracket (hab : 0 < a ∨ a = 0 ∧ 0 < b) (hβ : 0 < β)
    {d : ℝ} (hd : 0 < d) {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
    ∃ C > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      let n := index a b (-C) (β * c)⁻¹
      let m := index a b C (β * c)⁻¹
      0 < n ∧ n < m ∧ p n ∧ p m ∧ advantage a b β c n ≤ -d ∧ d ≤ advantage a b β c m := by
  let C := d + 1
  have ht : Tendsto (fun c : ℝ => (β * c)⁻¹) (𝓝[>] 0) atTop := by
    simp only [mul_inv_rev]
    exact tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hβ)
  have hg (x : ℝ) : Tendsto (fun c : ℝ => advantage a b β c (index a b x (β * c)⁻¹))
      (𝓝[>] 0) (𝓝 x) := by
    refine ((inversion hab x).comp ht).congr fun c => ?_
    simp only [Function.comp_apply, div_inv_eq_mul, advantage, mul_assoc]
  have h₁ := (index_top hab (-C)).comp ht
  have h₂ := (index_top hab C).comp ht
  have hC : d < C := lt_add_one _
  refine ⟨C, hd.trans hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h₁.eventually_gt_atTop 0, h₁.eventually hp,
    h₂.eventually hp, (hg (-C)).eventually (gt_mem_nhds (neg_lt_neg hC)),
    (hg C).eventually (lt_mem_nhds hC)] with c hc hn h₁' h₂' h₃ h₄
  have hc' : 0 < c := hc
  refine ⟨hn, ?_, h₁', h₂', h₃.le, h₄.le⟩
  have hm : index a b (-C) (β * c)⁻¹ ≤ index a b C (β * c)⁻¹ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left
      (add_le_add_right (neg_le_self (hd.trans hC).le) _) (by positivity))
  refine hm.lt_of_ne fun hne => ?_
  rw [hne] at h₃
  linarith

end SampleSize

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

/-- A single confidence bound controls every offset, on both sides
of an additive `O(1)` window in log odds. The center includes the
multiplicity term. No independence between the local evidences is needed. -/
theorem decision_window (hi : ∀ k, k ≠ i → (s i).Ahead (s k)) (hij : i ≠ j)
    (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ᶠ n in atTop, P.real {ω | ¬ (∀ c : ℝ, 0 ≤ c →
      (n * β * c - ((s j).score n - (s i).score n) ≤ -d →
        1 - η < posterior (F (charge j c) (n, ω)) i) ∧
      (d ≤ n * β * c - ((s j).score n - (s i).score n) →
        1 - η < posterior (F (charge j c) (n, ω)) j))} ≤ ε := by
  obtain ⟨u, hu⟩ := margin i hη
  obtain ⟨v, hv⟩ := margin j hη
  obtain ⟨B, hB⟩ := h.gap i j _ (half_pos hε)
  have hall : ∀ᶠ x in inProbability P, ∀ k, k ≠ i →
      max u 0 ≤ F 0 x k - F 0 x i := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k = i
    · exact Eventually.of_forall fun _ he => (he hk).elim
    exact ((h.phaseLaw.separate i k (hi k hk)).eventually_ge_atTop _).mono fun _ hx _ => hx
  refine ⟨|B| + |u| + |v| + 1, by positivity, ?_⟩
  filter_upwards [hB, eventually_inProbability.mp (law.and hall) _ (half_pos hε)] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves ε)))
  intro ω hω
  by_contra he
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_not] at he
  obtain ⟨hB', hx, hm⟩ := he
  obtain ⟨hl, hr⟩ := abs_le.mp hB'
  apply hω
  intro c hc
  have hs := hx _ (charge_nonneg j hc)
  constructor
  · intro hgap
    apply hu
    intro k hk
    rw [hs, hs]
    simp only [charge, ite_eq_right hij]
    by_cases e : k = j
    · subst k
      rw [ite_eq_left rfl]
      linarith [le_abs_self B, le_abs_self u, abs_nonneg v]
    · rw [ite_eq_right e, add_sub_add_right_eq_sub]
      exact (le_max_left _ _).trans (hm k hk)
  · intro hgap
    apply hv
    intro k hk
    have hl' : 0 ≤ F 0 (n, ω) k - F 0 (n, ω) i := by
      by_cases hki : k = i
      · simp [hki]
      exact (le_max_right _ _).trans (hm k hki)
    rw [hs, hs]
    simp only [charge, ite_eq_right hk, ite_true]
    linarith [le_abs_self B, abs_nonneg u, le_abs_self v]

/-- Uniformly below a fixed fraction of the crossing, the simpler
basin wins. The good event works for the *whole interval* of offsets. -/
theorem below_window (hβ : 0 < β) (hρ : ρ < 1) (hη : 0 < η)
    (hi : ∀ k, k ≠ i → (s i).Ahead (s k)) (hij : i ≠ j) :
    ∀ᶠ x in inProbability P, ∀ c ∈ Icc 0 (window s β ρ i j x.1),
      1 - η < posterior (F (charge j c) x) i := by
  refine eventually_inProbability.mpr fun ε hε => ?_
  obtain ⟨d, _, hd⟩ := law.decision_window h hi hij hη hε
  have hg := (hi j hij.symm).gap.const_mul_atTop (sub_pos.mpr hρ)
  filter_upwards [hd, eventually_gt_atTop 0, hg.eventually_ge_atTop d] with n hn hn' hg'
  refine (measureReal_mono ?_).trans hn
  intro ω hω hok
  apply hω
  intro c hc
  have hp : 0 < (n : ℝ) * β := mul_pos (by exact_mod_cast hn') hβ
  have hc' := (le_div_iff₀ hp).mp hc.2
  apply (hok c hc.1).1
  linarith

/-- Uniformly above any factor greater than one times the crossing,
the more accurate basin wins. Other basins may tie each other. -/
theorem above_window (hβ : 0 < β) (hρ : 1 < ρ) (hη : 0 < η)
    (hi : ∀ k, k ≠ i → (s i).Ahead (s k)) (hij : i ≠ j) :
    ∀ᶠ x in inProbability P, ∀ c : ℝ, window s β ρ i j x.1 ≤ c →
      1 - η < posterior (F (charge j c) x) j := by
  refine eventually_inProbability.mpr fun ε hε => ?_
  obtain ⟨d, _, hd⟩ := law.decision_window h hi hij hη hε
  have hg := (hi j hij.symm).gap.const_mul_atTop (sub_pos.mpr hρ)
  filter_upwards [hd, eventually_gt_atTop 0, hg.eventually_ge_atTop d,
    window_pos hβ (one_pos.trans hρ) (hi j hij.symm)] with n hn hn' hg' hw
  refine (measureReal_mono ?_).trans hn
  intro ω hω hok
  apply hω
  intro c hc
  have hp : 0 < (n : ℝ) * β := mul_pos (by exact_mod_cast hn') hβ
  have hc' := (div_le_iff₀ hp).mp hc
  apply (hok c (hw.le.trans hc)).2
  linarith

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

open SampleSize in
/-- **A two-term sample-size bracket at a fixed positive loss gap.**
For all sufficiently small gaps `c`, the two posteriors on one data
stream select opposite basins with arbitrarily high joint confidence.
The horizons differ by at most `2 C / (β c) + 1`. The same statement
applies when only the multiplicities differ. It makes no monotonicity
claim about the intervening samples. -/
theorem sample_size_bracket (hβ : 0 < β) (he : (s i).linear = (s j).linear)
    (hi : ∀ k, k ≠ i → (s i).Ahead (s k)) (hij : i ≠ j)
    (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    let a := (s j).logCoeff - (s i).logCoeff
    let b := (s i).logLogCoeff - (s j).logLogCoeff
    ∃ C > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      let n := index a b (-C) (β * c)⁻¹
      let m := index a b C (β * c)⁻¹
      0 < n ∧ n < m ∧ P.real {ω | ¬ (1 - η < posterior (F (charge j c) (n, ω)) i ∧
        1 - η < posterior (F (charge j c) (m, ω)) j)} ≤ ε := by
  intro a b
  have hab : 0 < a ∨ a = 0 ∧ 0 < b := by
    rcases hi j hij.symm with hl | ⟨_, hl | ⟨hl, hm⟩⟩
    · exact (he.not_lt hl).elim
    · exact .inl (sub_pos.mpr hl)
    · exact .inr ⟨sub_eq_zero.mpr hl.symm, sub_pos.mpr hm⟩
  obtain ⟨d, hd, hw⟩ := law.decision_window h hi hij hη (half_pos hε)
  obtain ⟨C, hC, hb⟩ := bracket hab hβ hd hw
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hb] with c hc h'
  obtain ⟨hn, hm, h₁, h₂, h₃, h₄⟩ := h'
  have hc' : 0 < c := hc
  have heq (k : ℕ) : advantage a b β c k =
      k * β * c - ((s j).score k - (s i).score k) := by
    simp only [advantage, Profile.score, he, a, b]
    ring
  rw [heq] at h₃ h₄
  refine ⟨hn, hm, (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (add_halves ε)))⟩
  intro ω hω
  exact or_iff_not_imp_right.mpr fun hlate hearly =>
    hω ⟨(hearly c hc'.le).1 h₃, ((not_not.mp hlate) c hc'.le).2 h₄⟩

end OffsetLaw

end Switch

end Rati.SLT.Phase
