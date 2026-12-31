/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Quarter

/-!
# Identifying the singularity and its response from posterior means

A small likelihood power b with t = nb large and √b log t small
resolves the multiplicity term in the population Gibbs slope. The
empirical fit can be eliminated by a second measurement at a larger
power. The RLCT is rational by resolution. A measurable search through
rational candidates recovers it exactly with probability tending to
one, without a bound on its denominator. Then the multiplicity can be
rounded to the correct integer.

Two readings in the logarithmic regime together with the recovered
type separate the linear influence and the intercept n fit − Q.
The same data and adaptive powers are allowed throughout.
-/

noncomputable section

namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open SingularLearningTheory Perturbation

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {b v : ℕ × Ω → ℝ} {B C : Basin q} {j k r : ℝ}

local notation "τ" => fun x : ℕ × Ω => (Nat.cast (Prod.fst x):ℝ) * b x


namespace Atlas

variable (A : B.Atlas)

/-- The entire first-order expansion is valid down to arbitrarily
slowly diverging effective sizes if the centering uses exact moments. -/
theorem raw_first (hiid : IsIIDSample q Xs P) (hb : Tendsto b (inProbability P) (𝓝 0))
    (hs : Tendsto (τ) (inProbability P) atTop) (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    Tendsto (fun x => (raw B Xs x (τ x) j k r -
      (j * B.moment 0 (τ x) 1 + k * B.moment 1 (τ x) (excessLoss q B.p B.w₀))) / √(b x) -
      (2*(j-r) + k*(2*B.lam+1)) * B.amplitude * A.score Xs x)
      (inProbability P) (𝓝 0) := by
  have h := A.quadratic_limit hiid hb hs (fun _ => rfl) hj hk hr
  obtain ⟨h₁, h₂⟩ := A.linear_errors hiid hs
  have hv := hb.sqrt
  rw [sqrt_zero] at hv
  have hl := (tendsto_log_atTop.comp hs).inv_tendsto_atTop
  have he := ((h.mul hv).add (((A.radialSquare_tight hiid).mul_vanishing hv).const_mul
    ((j + k*(B.lam+1) - 2*r) * B.amplitude))).add
      (((h₁.mul_vanishing hl).const_mul (j-r)).add ((h₂.mul_vanishing hl).const_mul k))
  simp only [mul_zero, add_zero] at he
  refine he.congr' ?_
  filter_upwards [(B.tempering hiid hb hs).pos, hs.eventually_gt_atTop 1] with x hx ht
  have hh := log_pos ht
  simp only [linear, Pi.inv_apply, Function.comp_apply]
  generalize hz : √(b x) = z
  have hp := sq_sqrt hx.le
  rw [hz] at hp
  have hp' : 0 < z := hz ▸ sqrt_pos.mpr hx
  rw [← hp] at hh ⊢
  field_simp
  ring

private theorem divide_first {z d u : ℝ} (hz : 0 < z) (hd : 0 < d) (hu : 0 < u)
    (N T l A H : ℝ) :
    (((N-T)/u - (2*l-1)*A*H) - T/z * ((d-z)/u - 2*A*H)
      - 2*A*(H*(T/z-l)) + H*(d-A)) / d = (N/d-T/z)/u + H := by
  field_simp
  ring

/-- No restriction on the rate of cooling beyond b → 0 and nb → ∞.
In the critical regime the score and the multiplicity are both visible. -/
theorem training_first (hiid : IsIIDSample q Xs P) (hb : Tendsto b (inProbability P) (𝓝 0))
    (hs : Tendsto (τ) (inProbability P) atTop) :
    Tendsto (fun x => (b x * B.training Xs x (b x) - B.populationSlope (τ x)) /
      √(b x) + A.score Xs x) (inProbability P) (𝓝 0) := by
  have hn := A.raw_first (j := 0) (k := 1) (r := 1) hiid hb hs
    (by norm_num) (by norm_num) (by norm_num)
  have hd := A.raw_first (j := 1) (k := 0) (r := 0) hiid hb hs
    (by norm_num) (by norm_num) (by norm_num)
  simp only [zero_mul, one_mul, mul_one, zero_add, add_zero, sub_zero,
    show 2*((0:ℝ)-1)+(2*B.lam+1) = 2*B.lam-1 by ring] at hn hd
  have hz : Tendsto (fun x => B.moment 0 (τ x) 1) (inProbability P) (𝓝 B.amplitude) := by
    simpa only [B.moment_zero, Function.comp_def] using B.amplitude_limit.comp hs
  have ht := B.slope_at_infinity.comp hs
  have hv := hb.sqrt
  rw [sqrt_zero] at hv
  have hu := ((hd.mul hv).add ((A.score_tight hiid).mul_vanishing hv |>.const_mul
    (2*B.amplitude))).add hz
  simp only [mul_zero, zero_add] at hu
  have hh : Tendsto (fun x => raw B Xs x (τ x) 1 0 0)
      (inProbability P) (𝓝 B.amplitude) := by
    refine hu.congr' ?_
    filter_upwards [(B.tempering hiid hb hs).pos] with x hp
    rw [sub_mul, div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne']
    ring
  have h₁ := ht.sub_const B.lam
  have h₂ := hh.sub_const B.amplitude
  rw [sub_self] at h₁ h₂
  have he := ((((hn.sub (ht.mul hd)).sub
    (((A.score_tight hiid).mul_vanishing h₁).const_mul (2*B.amplitude))).add
      ((A.score_tight hiid).mul_vanishing h₂)).div hh B.amplitude_pos.ne')
  simp only [mul_zero, sub_zero, add_zero, zero_div] at he
  refine he.congr' ?_
  filter_upwards [hz.eventually_const_lt B.amplitude_pos, hh.eventually_const_lt B.amplitude_pos,
    (B.tempering hiid hb hs).pos, hs.eventually_gt_atTop 1] with x hx hy hp ht'
  rw [← training_ratio B Xs x rfl ht']
  exact divide_first hx hy (sqrt_pos.mpr hp) _ _ _ _ _

end Atlas

/-- Two likelihood powers, both cooling, with the lower power b
small enough that sampling noise is negligible on the pole scale. -/
structure ProbeWindow (l : Filter (ℕ × Ω)) (b v : ℕ × Ω → ℝ) : Prop where
  effective : Tendsto (fun x => x.1*b x) l atTop
  small : Tendsto b l (𝓝 0)
  precision : Tendsto (fun x => √(b x) * log (x.1*b x)) l (𝓝 0)
  large : Tendsto (fun x => x.1*v x) l atTop
  cooling : Tendsto v l (𝓝 0)
  gap : Tendsto (fun x => b x * log (x.1*b x) / v x) l (𝓝 0)

/-- Difference of two posterior expectations, independent of the
choice of empirical reference and the unnormalized prior mass. -/
def probe (B : Basin q) (Xs : ℕ → Ω → X) (b v : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  b x * (B.wbic Xs x (b x) - B.wbic Xs x (v x))

theorem probe_limit (B : Basin q) (hiid : IsIIDSample q Xs P)
    (h : ProbeWindow (inProbability P) b v) :
    Tendsto (fun x => log (τ x) * (B.probe Xs b v x - B.lam))
      (inProbability P) (𝓝 (1 - (B.m:ℝ))) := by
  obtain ⟨A⟩ := B.has_atlas
  have ht := A.training_first hiid h.small h.effective
  have hs := (B.tempering hiid h.cooling h.large).training_limit
  have he := (((ht.mul h.precision).sub ((A.score_tight hiid).mul_vanishing h.precision)).add
    (B.populationSlope_limit.comp h.effective)).sub (hs.mul h.gap)
  simp only [mul_zero, sub_zero, zero_add] at he
  refine he.congr' ?_
  filter_upwards [(B.tempering hiid h.small h.effective).pos,
    (B.tempering hiid h.cooling h.large).pos] with x hx hy
  simp only [probe, wbic, Function.comp_apply]
  rw [add_mul, ← mul_assoc _ (√(b x)), div_mul_cancel₀ _ (sqrt_pos.mpr hx).ne']
  field_simp
  ring

/-- The rational spectrum used by the decoder comes directly from
the active faces of the resolution atlas. -/
theorem rational_type (B : Basin q) : ∃ r : ℚ, (r : ℝ) = B.lam := by
  obtain ⟨A⟩ := B.has_atlas
  rw [← A.exponents.1]
  exact A.R.toResolutionAtlas.rlct_rational

namespace Decoder

/-- A fixed enumeration. Repetitions do not affect identification. -/
def candidate (n : ℕ) : ℝ := ((Encodable.decode (α := ℚ) n).getD 0 : ℚ)

theorem covers (r : ℚ) : candidate (Encodable.encode r) = r := by
  simp [candidate]

private theorem exists_index (n : ℕ) (L z : ℝ) :
    ∃ k : ℕ, n ≤ k ∨ |z - candidate k| ≤ 1/√L := ⟨n, Or.inl le_rfl⟩

/-- Search only the first n candidates. At a fixed model the first
matching rational has a finite index. -/
def pole (n : ℕ) (L z : ℝ) := candidate (Nat.find (exists_index n L z))

def order (n : ℕ) (L z : ℝ) : ℤ := round (1 - L * (z - pole n L z))

theorem measurable_pole (n : ℕ) : Measurable (fun x : ℝ × ℝ => pole n x.1 x.2) := by
  apply (measurable_of_countable candidate).comp
  refine measurable_find (fun x : ℝ × ℝ => exists_index n x.1 x.2) (fun k => ?_)
  exact (MeasurableSet.const _).union (measurableSet_le
    (measurable_snd.sub_const _).abs (measurable_const.div measurable_fst.sqrt))

theorem measurable_order (n : ℕ) : Measurable (fun x : ℝ × ℝ => order n x.1 x.2) := by
  have hr : Measurable (round : ℝ → ℤ) := by
    refine measurable_to_countable fun y => ?_
    simp only [preimage, mem_singleton_iff, round_eq_iff]
    exact measurableSet_Ico
  exact hr.comp ((measurable_fst.mul (measurable_snd.sub (measurable_pole n))).const_sub _)

/-- Identification is pointwise over the countable model spectrum.
No separation or uniform rate over all rational targets is claimed. -/
theorem identify {J : Type*} {l : Filter J} {n : J → ℕ} {L z : J → ℝ}
    {a : ℝ} {m : ℕ} (hn : Tendsto n l atTop) (hL : Tendsto L l atTop)
    (ha : ∃ r : ℚ, (r : ℝ) = a)
    (h : Tendsto (fun x => L x * (z x - a)) l (𝓝 (1 - (m : ℝ)))) :
    ∀ᶠ x in l, pole (n x) (L x) (z x) = a ∧ order (n x) (L x) (z x) = m := by
  obtain ⟨r, hr⟩ := ha
  let i := Encodable.encode r
  have he : candidate i = a := (covers r).trans hr
  have ht := tendsto_sqrt_atTop.comp hL
  have hh := h.div_atTop ht
  have hv : ∀ᶠ x in l, |z x - a| ≤ 1/√(L x) := by
    filter_upwards [hL.eventually_gt_atTop 0, hh.abs.eventually_le_const
      (by norm_num : |(0:ℝ)| < 1)] with x hx hu
    have hp := sqrt_pos.mpr hx
    rw [abs_div, comp_apply, abs_of_pos hp, div_le_iff₀ hp, abs_mul, abs_of_pos hx] at hu
    rw [le_div_iff₀ hp, ← mul_le_mul_iff_right₀ hp, ← mul_assoc, mul_one,
      mul_comm (√(L x)) |z x-a|, mul_assoc, mul_self_sqrt hx.le]
    simpa only [one_mul, mul_comm] using hu
  have hz : Tendsto z l (𝓝 a) := by
    have hs := (h.div_atTop hL).add_const a
    rw [zero_add] at hs
    refine hs.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with x hx
    rw [mul_div_cancel_left₀ _ hx.ne', sub_add_cancel]
  have hd : ∀ᶠ x in l, ∀ k ∈ Finset.range (i+1),
      |z x - candidate k| ≤ 1/√(L x) → candidate k = a := by
    refine (eventually_all_finset _).mpr fun k _ => ?_
    by_cases hk : candidate k = a
    · exact .of_forall fun _ _ => hk
    have hp := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hk))
    have hu := (tendsto_const_nhds (x := (1:ℝ))).div_atTop ht
    exact (hu.eventually_lt (hz.sub_const _).abs hp).mono
      fun _ h₁ h₂ => False.elim (h₁.not_ge h₂)
  have hm := h.const_sub 1
  rw [sub_sub_cancel] at hm
  filter_upwards [hv, hd, hn.eventually_gt_atTop i, hm.eventually (Ioo_mem_nhds
    (sub_lt_self _ (by norm_num : (0:ℝ) < 1/2))
    (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/2)))] with x hx hy ht' hu
  have h₁ := exists_index (n x) (L x) (z x)
  have h₂ : Nat.find h₁ ≤ i := Nat.find_min' h₁ (Or.inr (by rw [he]; exact hx))
  have hp : pole (n x) (L x) (z x) = a :=
    hy _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h₂))
      ((Nat.find_spec h₁).resolve_left (not_le_of_gt (h₂.trans_lt ht')))
  refine ⟨hp, ?_⟩
  rw [order, hp, round_eq_iff, Int.cast_natCast]
  exact ⟨hu.1.le, hu.2⟩

end Decoder

/-- Measured singularity type. The second projection is an integer
by construction. -/
def measuredType (B : Basin q) (Xs : ℕ → Ω → X) (b v : ℕ × Ω → ℝ) (x : ℕ × Ω) : ℝ × ℤ :=
  let z := B.probe Xs b v x
  let L := log (x.1*b x)
  (Decoder.pole x.1 L z, Decoder.order x.1 L z)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem measurable_measuredType (B : Basin q) (hiid : IsIIDSample q Xs P) {n : ℕ}
    (hb : AEMeasurable (fun ω => b (n, ω)) P) (hv : AEMeasurable (fun ω => v (n, ω)) P) :
    AEMeasurable (fun ω => B.measuredType Xs b v (n, ω)) P := by
  have hz := hb.mul ((B.measurable_wbic hiid n hb).sub (B.measurable_wbic hiid n hv))
  have hh := (hb.const_mul (n:ℝ)).log.prodMk hz
  have he := ((Decoder.measurable_pole n).prodMk (Decoder.measurable_order n)).comp_aemeasurable hh
  simp only [Function.comp_def, Pi.mul_apply, Pi.sub_apply] at he
  simp only [measuredType, probe]
  exact he

/-- Two posterior means suffice for exact identification with
probability tending to one. Neither fitted loss nor local mass
nor any resolution data enter the statistic. -/
theorem two_readings (B : Basin q) (hiid : IsIIDSample q Xs P)
    (h : ProbeWindow (inProbability P) b v) :
    ∀ᶠ x in inProbability P, B.measuredType Xs b v x = (B.lam, (B.m:ℤ)) := by
  filter_upwards [Decoder.identify horizon (tendsto_log_atTop.comp h.effective)
    B.rational_type (B.probe_limit hiid h)] with x hx
  exact Prod.ext hx.1 hx.2

/-- First query at power n^(-α), for any fixed α strictly between
zero and one. -/
def polynomialPower (α : ℝ) (x : ℕ × Ω) := (x.1:ℝ) ^ (-α)

omit [MeasurableSpace Ω] in
theorem ProbeWindow.mixed {l : Filter (ℕ × Ω)} {α : ℝ} (ha : 0 < α) (ha' : α < 1)
    (h : WBICWindow l v) : ProbeWindow l (polynomialPower α) v := by
  have hn : Tendsto (fun x => (x.1:ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp h.horizon
  have ht : Tendsto (fun x => x.1 * polynomialPower α x) l atTop := by
    refine ((tendsto_rpow_atTop (sub_pos.mpr ha')).comp hn).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with x hx
    rw [comp_apply, rpow_sub hx, rpow_one, polynomialPower, rpow_neg hx.le, div_eq_mul_inv]
  have hh : Tendsto (fun x => √(polynomialPower α x) * log x.1) l (𝓝 0) := by
    refine ((isLittleO_log_rpow_atTop (half_pos ha)).tendsto_div_nhds_zero.comp hn).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with x hx
    rw [comp_apply, polynomialPower, sqrt_eq_rpow, ← rpow_mul hx.le,
      show -α * (1/2) = -(α/2) by ring, rpow_neg hx.le, div_eq_inv_mul]
  have hp : Tendsto (fun x => √(polynomialPower α x) * log (x.1 * polynomialPower α x))
      l (𝓝 0) := by
    have hg := hh.const_mul (1-α)
    rw [mul_zero] at hg
    refine hg.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with x hx
    rw [polynomialPower, log_mul hx.ne' (rpow_pos_of_pos hx _).ne', log_rpow hx]
    ring
  refine ⟨ht, (tendsto_rpow_neg_atTop ha).comp hn, hp, h.scale, h.zero, ?_⟩
  obtain ⟨c, hc, h₁⟩ := h.lower
  have hh' := (hp.mul hh).div_const c
  rw [mul_zero, zero_div] at hh'
  refine squeeze_zero' ?_ ?_ hh'
  · filter_upwards [ht.eventually_gt_atTop 1, h.pos] with x hx hv
    exact div_nonneg (mul_nonneg (pos_of_mul_pos_right (zero_lt_one.trans hx)
      (Nat.cast_nonneg _)).le (log_pos hx).le) hv.le
  filter_upwards [ht.eventually_gt_atTop 1, h.pos, h₁] with x hx hv h'
  have he := pos_of_mul_pos_right (zero_lt_one.trans hx) (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ hv hc]
  refine (mul_le_mul_of_nonneg_left h' (mul_pos he (log_pos hx)).le).trans_eq ?_
  rw [mul_mul_mul_comm (√_) (log _) (√_) _, mul_self_sqrt he.le]
  ring

/-- In particular an ordinary WBIC query and a polynomial-power
query suffice, for every exponent strictly between zero and one. -/
theorem wbic_type (B : Basin q) (hiid : IsIIDSample q Xs P) {α : ℝ}
    (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ x in inProbability P, B.measuredType Xs (polynomialPower α) (invLog 1) x =
      (B.lam, (B.m:ℤ)) :=
  B.two_readings hiid (.mixed ha ha' (.logarithmic horizon one_pos))

/-- Singular correction inferred at power v. -/
def measuredPenalty (B : Basin q) (Xs : ℕ → Ω → X) (b v : ℕ × Ω → ℝ)
    (x : ℕ × Ω) :=
  let e := B.measuredType Xs b v x
  e.1 / v x - ((e.2:ℝ)-1) / (v x * log x.1)

/-- Estimate H/√v by taking a third reading at v/r². -/
def measuredSignal (B : Basin q) (Xs : ℕ → Ω → X) (b v : ℕ × Ω → ℝ)
    (r : ℝ) (x : ℕ × Ω) :=
  (r+1)*B.measuredPenalty Xs b v x -
    (B.wbic Xs x (v x/r^2) - B.wbic Xs x (v x)) / (r-1)

/-- Estimate the intercept n fit − Q. Without an external reference
the quadratic score and the extensive loss enter together. -/
def measuredLevel (B : Basin q) (Xs : ℕ → Ω → X) (b v : ℕ × Ω → ℝ)
    (r : ℝ) (x : ℕ × Ω) :=
  B.wbic Xs x (v x) - B.measuredPenalty Xs b v x + B.measuredSignal Xs b v r x

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem measurable_readings (B : Basin q) (hiid : IsIIDSample q Xs P) {n : ℕ}
    (hb : AEMeasurable (fun ω => b (n, ω)) P) (hv : AEMeasurable (fun ω => v (n, ω)) P) (r : ℝ) :
    AEMeasurable (fun ω => B.measuredSignal Xs b v r (n, ω)) P ∧
    AEMeasurable (fun ω => B.measuredLevel Xs b v r (n, ω)) P := by
  have hm := B.measurable_measuredType hiid hb hv
  have hw := B.measurable_wbic hiid n hv
  have hc := B.measurable_wbic hiid n (hv.div_const (r^2))
  have hh : AEMeasurable (fun ω => B.measuredPenalty Xs b v (n, ω)) P :=
    (hm.fst.div hv).sub ((((measurable_of_countable (Int.cast : ℤ → ℝ)).comp_aemeasurable
      hm.snd).sub_const 1).div (hv.mul_const (log n)))
  have hs : AEMeasurable (fun ω => B.measuredSignal Xs b v r (n, ω)) P :=
    (hh.const_mul _).sub ((hc.sub hw).div_const _)
  exact ⟨hs, (hw.sub hh).add hs⟩

omit [MeasurableSpace Ω] in
theorem WBICWindow.divide {l : Filter (ℕ × Ω)} (h : WBICWindow l v) {c : ℝ} (hc : 0 < c) :
    WBICWindow l (fun x => v x/c) := by
  obtain ⟨d, hd, he⟩ := h.lower
  refine ⟨h.horizon, by simpa using h.zero.div_const c, d/c, div_pos hd hc, ?_⟩
  filter_upwards [he] with x hx
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hx hc.le

namespace Atlas

variable (A : B.Atlas) (F : C.Atlas)

private theorem reading (hiid : IsIIDSample q Xs P)
    (h : ProbeWindow (inProbability P) b v) (hv : WBICWindow (inProbability P) v) :
    Tendsto (fun x => B.wbic Xs x (v x) - B.measuredPenalty Xs b v x +
      A.score Xs x / √(v x) - (x.1 * B.fit Xs x - A.quadraticScore Xs x))
      (inProbability P) (𝓝 0) := by
  refine (A.wbic_limit hiid hv).congr' ?_
  filter_upwards [B.two_readings hiid h] with x hx
  simp only [measuredPenalty, hx, Int.cast_natCast]
  ring

/-- Varying the power changes the linear coefficient but leaves
the fitted loss and the entire quadratic correction unchanged. -/
theorem three_signal (hiid : IsIIDSample q Xs P)
    (h : ProbeWindow (inProbability P) b v) (hv : WBICWindow (inProbability P) v)
    (hr : 0 < r) (hne : r ≠ 1) :
    Tendsto (fun x => B.measuredSignal Xs b v r x - A.score Xs x / √(v x))
      (inProbability P) (𝓝 0) := by
  have ht := hv.divide (sq_pos_of_pos hr)
  have he := ((A.wbic_limit hiid hv).sub (A.wbic_limit hiid ht)).div_const (r-1)
  rw [sub_self, zero_div] at he
  refine he.congr' ?_
  filter_upwards [B.two_readings hiid h, hv.pos,
    (Profile.log_top.comp hv.horizon).eventually_gt_atTop 0] with x hx hp hn
  change 0 < log x.1 at hn
  have hh := sub_ne_zero.mpr hne
  simp only [measuredSignal, measuredPenalty, hx, Int.cast_natCast, sqrt_div hp.le,
    sqrt_sq hr.le]
  field_simp
  ring

/-- Three observations of the posterior mean identify the common
intercept through order one, including the quadratic correction. -/
theorem three_level (hiid : IsIIDSample q Xs P)
    (h : ProbeWindow (inProbability P) b v) (hv : WBICWindow (inProbability P) v)
    (hr : 0 < r) (hne : r ≠ 1) :
    Tendsto (fun x => B.measuredLevel Xs b v r x -
      (x.1 * B.fit Xs x - A.quadraticScore Xs x)) (inProbability P) (𝓝 0) := by
  have hh := (A.reading hiid h hv).add (A.three_signal hiid h hv hr hne)
  rw [add_zero] at hh
  exact hh.congr fun x => by rw [measuredLevel]; ring

/-- Consistent binary decision from a *single* data set at each n:
the threshold can be any fixed positive constant. Under the alternative
the contrast diverges in absolute value in probability. -/
theorem cancellation_test (hiid : IsIIDSample q Xs P)
    (h : ProbeWindow (inProbability P) b v) (hv : WBICWindow (inProbability P) v)
    (hr : 0 < r) (hne : r ≠ 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in inProbability P,
      |B.measuredSignal Xs b v r x - C.measuredSignal Xs b v r x| ≤ c ↔
        A.influence =ᵐ[q] F.influence := by
  have he := (A.three_signal hiid h hv hr hne).sub (F.three_signal hiid h hv hr hne)
  rw [sub_self] at he
  let W := fun x => B.measuredSignal Xs b v r x - C.measuredSignal Xs b v r x
  let Y := fun x => A.score Xs x - F.score Xs x
  have ht : Tendsto (fun x => W x - Y x / √(v x)) (inProbability P) (𝓝 0) :=
    he.congr fun x => by unfold W Y; ring
  have hh := ht.abs.eventually_le_const (by rwa [abs_zero] : |(0:ℝ)| < c)
  by_cases ha : A.influence =ᵐ[q] F.influence
  · filter_upwards [hh, A.same_scores F hiid ha] with x hx hy
    simp only [Y, hy, sub_self, zero_div, sub_zero] at hx
    exact iff_of_true hx ha
  obtain ⟨hp', hi⟩ := A.reciprocal_contrast F hiid ha
  have hu := hv.zero.sqrt.const_mul (2*c)
  rw [sqrt_zero, mul_zero] at hu
  have hs := hi.mul_vanishing hu
  filter_upwards [hh, hs.eventually_lt_const zero_lt_one, hp',
    hv.pos] with x hx ht' hy hp
  rw [inv_mul_lt_iff₀ hy, mul_one] at ht'
  have hm : 2*c < |Y x / √(v x)| := by
    rw [abs_div, abs_of_pos (sqrt_pos.mpr hp), lt_div_iff₀ (sqrt_pos.mpr hp)]
    exact ht'
  refine iff_of_false (fun he' => ?_) ha
  change |W x| ≤ c at he'
  linarith [(le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub (Y x / √(v x)) (W x)),
    abs_sub_comm (W x) (Y x / √(v x))]

end Atlas

/-- Advance the common data stream by one observation. -/
def advance (x : ℕ × Ω) : ℕ × Ω := (x.1+1, x.2)

theorem advance_tendsto : Tendsto advance (inProbability P) (inProbability P) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs =>
    eventually_inProbability.mpr fun ε he => ?_
  exact (tendsto_add_atTop_nat 1).eventually (eventually_inProbability.mp hs ε he)

private theorem latest {Y : X → ℝ} (hy : Measurable Y) (hiid : IsIIDSample q Xs P) :
    TendstoInDistribution (fun n ω => Y (Xs n ω)) atTop Y (fun _ => P) q := by
  refine ⟨fun n => (hy.comp (hiid.measurePreserving n).measurable).aemeasurable,
    hy.aemeasurable, tendsto_const_nhds.congr ?_⟩
  intro n
  apply Subtype.ext
  exact ((hiid.measurePreserving n).map_eq ▸
    (Measure.map_map hy (hiid.measurePreserving n).measurable) : q.map Y = _)

namespace Atlas

variable (A : B.Atlas) (F : C.Atlas)

local notation "E" => A.R.ChartFunctions

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
private theorem advance_field (Xs : ℕ → Ω → X) {x : ℕ × Ω} (hn : 0 < x.1) :
    A.field Xs (advance x) =
      (√(x.1+1:ℝ))⁻¹ • (√x.1 • A.field Xs x + A.innovation (Xs x.1 x.2)) := by
  simp only [field_eq, advance, Nat.cast_add, Nat.cast_one, Finset.sum_range_succ,
    smul_inv_smul₀ (by positivity : √(x.1:ℝ) ≠ 0)]

private theorem mixed (u z : E) :
    |2 * A.covarianceForm u z| ≤ A.varianceForm u + A.varianceForm z := by
  have h₁ := A.varianceForm_nonneg (u+z)
  have h₂ := A.varianceForm_nonneg (u-z)
  simp only [← covarianceForm_self, map_add, map_sub, _root_.add_apply,
    _root_.sub_apply, A.covarianceForm_symm z u] at h₁ h₂ ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [MeasurableSpace Ω] in
private theorem advance_value (Xs : ℕ → Ω → X) {x : ℕ × Ω} (hn : 0 < x.1) :
    let z := A.innovation (Xs x.1 x.2)
    A.quadraticScore Xs (advance x) - A.quadraticScore Xs x =
      (A.varianceForm z - A.quadraticScore Xs x) * (1/(x.1+1:ℝ)) +
      2 * A.covarianceForm (A.field Xs x) z * (√x.1/(x.1+1:ℝ)) := by
  simp only [quadraticScore, A.advance_field Xs hn, ← covarianceForm_self, map_smul, map_add,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    A.covarianceForm_symm (A.innovation _)]
  have he := sq_sqrt (by positivity : (0:ℝ) ≤ x.1+1)
  have hh := sq_sqrt (Nat.cast_nonneg (α := ℝ) x.1)
  field_simp
  rw [he]
  ring_nf
  simp only [hh]
  ring

/-- One extra sample changes the quadratic response by a quantity
converging to zero, with just the second moment in the foundation. -/
theorem quadratic_increment (hiid : IsIIDSample q Xs P) :
    Tendsto (fun x => A.quadraticScore Xs (advance x) - A.quadraticScore Xs x)
      (inProbability P) (𝓝 0) := by
  let z := fun x : ℕ × Ω => A.innovation (Xs x.1 x.2)
  have ht : Tight P (fun x => A.varianceForm (z x)) :=
    Tight.of_law (Z := A.varianceForm ∘ A.innovation) (Q := q)
      (latest (A.varianceForm_continuous.measurable.comp A.measurable_innovation) hiid)
  have hh := A.quadraticScore_tight hiid
  have hm : Tight P (fun x => 2 * A.covarianceForm (A.field Xs x) (z x)) :=
    (hh.add ht).dominate (.of_forall fun x => A.mixed _ _)
  have hn : Tendsto (fun x => (x.1:ℝ)) (inProbability P) atTop :=
    tendsto_natCast_atTop_atTop.comp horizon
  have hv := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (hn.atTop_add
    (tendsto_const_nhds (x := (1:ℝ))))
  have hs : Tendsto (fun x => √x.1/(x.1+1:ℝ)) (inProbability P) (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun x => ?_)
      ((tendsto_sqrt_atTop.comp hn).inv_tendsto_atTop)
    simp only [Function.comp_apply, Pi.inv_apply]
    by_cases hx : x.1 = 0
    · simp [hx]
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_self_sqrt (by positivity)]
    linarith
  have h := ((ht.sub hh).mul_vanishing hv).add (hm.mul_vanishing hs)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [horizon.eventually_gt_atTop 0] with x hx
  exact (A.advance_value Xs hx).symm

end Atlas

/-- The negative increment of the measured intercept reconstructs
the new reference log density. This uses two adjacent triples of
readings and no integrability of the reference log density. -/
theorem read_reference (B : Basin q) (hiid : IsIIDSample q Xs P)
    (h : ProbeWindow (inProbability P) b v) (hv : WBICWindow (inProbability P) v)
    (hr : 0 < r) (hne : r ≠ 1) :
    Tendsto (fun x => B.measuredLevel Xs b v r x - B.measuredLevel Xs b v r (advance x) -
      B.reference (Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  obtain ⟨A⟩ := B.has_atlas
  have hl := A.three_level hiid h hv hr hne
  have he := (hl.sub (hl.comp advance_tendsto)).add (A.quadratic_increment hiid)
  rw [sub_self, add_zero] at he
  refine he.congr' ?_
  filter_upwards [horizon.eventually_gt_atTop 0] with x hx
  change 0 < x.1 at hx
  simp only [comp_apply, fit, empiricalNegativeLogLikelihood, reference, advance,
    Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity : (x.1:ℝ)+1 ≠ 0),
    mul_div_cancel₀ _ (by positivity : (x.1:ℝ) ≠ 0)]
  ring

namespace Atlas

variable (A : B.Atlas) (F : C.Atlas)

/-- All deterministic limits of the difference of the two intercepts.
A common reference is forced even in the absence of any moments on
the reference contrast. The two quadratic responses must
agree on the shared observations. -/
theorem measuredLevel_iff (hiid : IsIIDSample q Xs P)
    (h : ProbeWindow (inProbability P) b v) (hv : WBICWindow (inProbability P) v)
    (hr : 0 < r) (hne : r ≠ 1) (a : ℝ) :
    Tendsto (fun x => C.measuredLevel Xs b v r x - B.measuredLevel Xs b v r x)
      (inProbability P) (𝓝 a) ↔ B.reference =ᵐ[q] C.reference ∧
        uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val ∧ a = 0 := by
  let Y := B.reference - C.reference
  have ht := (F.three_level hiid h hv hr hne).sub (A.three_level hiid h hv hr hne)
  rw [sub_self] at ht
  have eq (hc : B.reference =ᵐ[q] C.reference) :
      ∀ᶠ x in inProbability P, B.fit Xs x = C.fit Xs x := by
    refine eventually_of_ae (.of_forall fun n => ?_)
    filter_upwards [ae_all_iff.mpr fun i =>
      (hiid.measurePreserving i).quasiMeasurePreserving.ae hc] with ω hw
    exact congrArg (fun t : ℝ => -t / n) (Finset.sum_congr (s₁ := Finset.range n) rfl
      fun i _ => hw i)
  rw [← A.quadratic_difference_iff F hiid a]
  constructor
  · intro ha
    have hh := ((B.read_reference hiid h hv hr hne).sub
      (C.read_reference hiid h hv hr hne)).add (ha.sub (ha.comp advance_tendsto))
    rw [sub_self, sub_self, add_zero] at hh
    have hu : Tendsto (fun x => Y (Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
      have hh' := hh.neg
      rw [neg_zero] at hh'
      exact hh'.congr fun x => by simp only [comp_apply, Y, Pi.sub_apply]; ring
    have hm : Measurable Y := B.measurable_reference.sub C.measurable_reference
    have hx := latest hm hiid
    have he := tendstoInDistribution_unique _ hx
      ((tendsto_inProbability_iff.mp hu).tendstoInDistribution_of_aemeasurable
        hx.forall_aemeasurable aemeasurable_const)
    rw [Measure.map_const, measure_univ, one_smul] at he
    have hc : B.reference =ᵐ[q] C.reference := by
      have h₀ : ∀ᵐ y ∂q.map Y, y = 0 := by rw [he]; simp
      exact (ae_of_ae_map hm.aemeasurable h₀).mono fun _ h' => sub_eq_zero.mp h'
    refine ⟨hc, ?_⟩
    have hp := ha.sub ht
    rw [sub_zero] at hp
    refine hp.congr' ?_
    filter_upwards [eq hc] with x hx
    rw [hx]
    ring
  rintro ⟨hc, ha⟩
  have hp := ha.add ht
  rw [add_zero] at hp
  refine hp.congr' ?_
  filter_upwards [eq hc] with x hx
  rw [hx]
  ring

end Atlas

/-! ## Reusing the readings at a different power -/

/-- Prediction excluding the deterministic population excess. This
is all the information needed for odds at common population profiles. -/
def extrapolate (B : Basin q) (Xs : ℕ → Ω → X) (b v : ℕ × Ω → ℝ)
    (r : ℝ) (x : ℕ × Ω) (w : ℝ) :=
  w * (B.measuredLevel Xs b v r x - 2 * (√(v x)/√w) * B.measuredSignal Xs b v r x)

private theorem extrapolate_identity {w v : ℝ} (hw : 0 < w) (hv : 0 < v)
    (I L Q Y H R Z : ℝ) :
    I - (L - Q) - 2 * (√v/√w * (Y - H/√v)) + ((R - Z - 2*√w*H)/w - Q) =
      (w*(I-2*(√v/√w)*Y)-Z-(w*L-R))/w := by
  generalize he : √w = u
  have hi := sq_sqrt hw.le
  rw [he] at hi
  have hu : 0 < u := he ▸ sqrt_pos.mpr hw
  rw [← hi]
  field_simp
  ring

variable {w : ℕ × Ω → ℝ}

/-- The same three readings can be reused at *any* adaptive power
in the response regime for which the square-root ratio is tight. -/
theorem extrapolate_limit (B : Basin q) (hiid : IsIIDSample q Xs P)
    (h : ProbeWindow (inProbability P) b v) (hv : WBICWindow (inProbability P) v)
    (hr : 0 < r) (hne : r ≠ 1) (hw : ResponseWindow (inProbability P) w)
    (hu : Tight P (fun x => √(v x) / √(w x))) :
    Tendsto (fun x => (B.extrapolate Xs b v r x (w x) - log (B.population (x.1*w x)) -
      B.energy (w x) Xs x) / w x) (inProbability P) (𝓝 0) := by
  obtain ⟨A⟩ := B.has_atlas
  have ht := ((A.three_level hiid h hv hr hne).sub
    ((hu.mul_vanishing (A.three_signal hiid h hv hr hne)).const_mul 2)).add
      (A.evidence_response hiid hw)
  rw [mul_zero, sub_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hw.pos, hv.pos, (B.tempering hiid hw.zero hw.scale).valid] with x hp hq hx
  rw [hx.energy_identity, log_div (hx.positive _).ne' (B.population_pos _).ne']
  exact extrapolate_identity hp hq _ _ _ _ _ _ _

theorem root_ratio (hw : WBICWindow (inProbability P) w) :
    Tight P (fun x => √(invLog 1 x) / √(w x)) := by
  obtain ⟨c, hc, he⟩ := hw.lower
  refine Tight.bounded (K := √(1/c)) ?_
  filter_upwards [he, hw.pos, (Profile.log_top.comp hw.horizon).eventually_gt_atTop 0]
    with x hx hp hn
  change 0 < log x.1 at hn
  rw [abs_of_nonneg (by positivity : 0 ≤ √(invLog 1 x) / √(w x)),
    ← sqrt_div' _ hp.le, invLog, div_div]
  exact sqrt_le_sqrt (by rw [mul_comm]; exact one_div_le_one_div_of_le hc hx)

/-- For any family with common excess profile, three fixed powers
n^(-α), 1/log n and 1/(r² log n) suffice for adaptive posterior
prediction over the logarithmic window. No population quantity
enters the predicted costs. -/
theorem extrapolate_accurate {I : Type*} {D : I → Basin q}
    (hiid : IsIIDSample q Xs P) {α : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hr : 0 < r) (hne : r ≠ 1) (hw : WBICWindow (inProbability P) w)
    (hp : ∀ i j t, 1 < t → (D i).population t = (D j).population t) :
    Accurate P w
      (fun x i => (D i).extrapolate Xs (polynomialPower α) (invLog 1) r x (w x))
      (fun x => energies D (w x) Xs x) := by
  have hv : WBICWindow (inProbability P) (invLog 1) := .logarithmic horizon one_pos
  have ht (i : I) := (D i).extrapolate_limit hiid (.mixed ha ha' hv) hv hr hne
    (.of_wbic hw) (root_ratio hw)
  intro i j
  have hh := (ht i).sub (ht j)
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [hw.scale.eventually_gt_atTop 1] with x hx
  rw [hp i j _ hx]
  unfold energies
  ring

end Rati.SLT.Phase.Basin
