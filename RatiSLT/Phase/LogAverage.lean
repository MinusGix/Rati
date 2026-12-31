/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Prediction
import Mathlib.Probability.StrongLaw

/-!
# Logarithmic averaging for one-step forecasts

A weighted martingale argument controls the cumulative gap between
realized and conditional log scores. We only need a local envelope
on typical histories. In particular the next observation may cause
an arbitrarily large jump and the score need not have a second moment.

The clipping level is a function of the fresh observation. Only its
integrable squared envelope is common to the histories. This avoids a
uniform integrability assumption on powers of random history bounds.
-/

noncomputable section
namespace Rati.SLT.Phase.Sequential.LogAverage

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

/-- A deterministic form of summation by parts. -/
theorem negligible {w g : ℕ → ℝ} (ht : Tendsto w atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |g n| ≤ ε * (w (n+1) - w n)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n, g i) / w n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
  let c := |∑ i ∈ Finset.range N, g i| - ε / 2 * w N
  have hb (n : ℕ) (hn : N ≤ n) : |∑ i ∈ Finset.range n, g i| ≤ c + ε / 2 * w n := by
    induction n, hn using Nat.le_induction with
    | base => simp [c]
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      exact (abs_add_le _ _).trans (by linarith [hN n hn])
  have hc := (tendsto_const_nhds (x := c)).div_atTop ht
  filter_upwards [eventually_ge_atTop N, ht.eventually_gt_atTop 0,
    hc.eventually (gt_mem_nhds (half_pos hε))] with n hn hp he
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  linarith [hb n hn, (div_lt_iff₀ hp).mp he]

/-- Kronecker's lemma in the form needed for signed scores. -/
theorem kronecker {w g : ℕ → ℝ} (hw : Monotone w) (hp : ∀ n, 0 < w n)
    (ht : Tendsto w atTop atTop) {c : ℝ}
    (h : Tendsto (fun n => ∑ i ∈ Finset.range n, g i / w i) atTop (𝓝 c)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n, g i) / w n) atTop (𝓝 0) := by
  let A (n) := (∑ i ∈ Finset.range n, g i / w i) - c
  let u (i) := A (i+1) * (w (i+1) - w i)
  have ha : Tendsto A atTop (𝓝 0) := by simpa [A] using h.sub_const c
  have hu : Tendsto (fun n => (∑ i ∈ Finset.range n, u i) / w n) atTop (𝓝 0) := by
    apply negligible ht
    intro ε hε
    filter_upwards [(ha.comp (tendsto_add_atTop_nat 1)).eventually
      (Metric.ball_mem_nhds _ hε)] with n hn
    have hz := sub_nonneg.mpr (hw (Nat.le_succ n))
    unfold u
    rw [abs_mul, abs_of_nonneg hz]
    have hb : |A (n+1)| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hn
    exact mul_le_mul_of_nonneg_right hb.le hz
  have he (n) : ∑ i ∈ Finset.range n, g i = A n * w n + c*w 0 -
      ∑ i ∈ Finset.range n, u i := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      have hA : A (n+1) = A n + g n / w n := by
        simp only [A, Finset.sum_range_succ]
        ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      unfold u
      rw [hA]
      have := hp n
      field_simp
      ring
  have hl := (ha.add ((tendsto_const_nhds (x := c*w 0)).div_atTop ht)).sub hu
  simp only [add_zero, sub_zero] at hl
  refine hl.congr fun n => ?_
  rw [he, sub_div, add_div, mul_div_cancel_right₀ _ (hp n).ne']

variable {Ω X : Type*} {m : MeasurableSpace Ω} [mx : MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {q : Measure X} [IsProbabilityMeasure q]
  {ℱ : Filtration ℕ m} {Xs : ℕ → Ω → X}

private theorem energy {U V : Ω → ℝ} {n : ℕ} (hU : MemLp U 2 P)
    (hV : MemLp V 2 P) (hm : AEStronglyMeasurable[ℱ n] U P)
    (hz : P[V | ℱ n] =ᵐ[P] 0) :
    ∫ ω, (U ω + V ω)^2 ∂P = (∫ ω, U ω ^ 2 ∂P) + ∫ ω, V ω ^ 2 ∂P := by
  have hi := hU.integrable_mul hV
  have he : (∫ ω, (U * V) ω ∂P) = 0 := by
    rw [← integral_condExp (ℱ.le n)]
    apply integral_eq_zero_of_ae
    filter_upwards [condExp_mul_of_aestronglyMeasurable_left hm hi
      (hV.integrable (by norm_num)), hz] with ω hh hh'
    rw [hh, Pi.mul_apply, hh', Pi.zero_apply, mul_zero]
  have h (ω : Ω) : (U ω + V ω)^2 = U ω^2 + V ω^2 + 2 * (U * V) ω := by
    rw [Pi.mul_apply]; ring
  simp only [h]
  have hUV : Integrable (fun ω => U ω ^ 2 + V ω ^ 2) P :=
    hU.integrable_sq.add hV.integrable_sq
  rw [integral_add hUV (hi.const_mul 2),
    integral_add hU.integrable_sq hV.integrable_sq, integral_const_mul, he, mul_zero, add_zero]

private theorem convergent {V : ℕ → Ω → ℝ}
    (hm : ∀ i, StronglyMeasurable[ℱ (i + 1)] (V i)) (hi : ∀ i, MemLp (V i) 2 P)
    (hz : ∀ i, P[V i | ℱ i] =ᵐ[P] 0)
    (hb : Summable (fun i => ∫ ω, (V i ω) ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n => ∑ i ∈ Finset.range n, V i ω) atTop (𝓝 c) := by
  let S (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, V i ω
  have ha : StronglyAdapted ℱ S := fun n => Finset.stronglyMeasurable_fun_sum _
    fun i hi => (hm i).mono (ℱ.mono (Finset.mem_range.mp hi))
  have hs (n) : MemLp (S n) 2 P := memLp_finsetSum _ (fun i _ => hi i)
  have ht (n) := (hs n).integrable (by norm_num)
  have he (n) : S (n+1) = S n + V n := funext fun _ => Finset.sum_range_succ _ _
  have hM : Martingale S ℱ P := by
    refine martingale_nat ha ht fun n => ?_
    rw [he]
    have hd := condExp_add (ht n) ((hi n).integrable (by norm_num)) (ℱ n)
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (ha n) (ht n)] at hd
    filter_upwards [hd, hz n] with ω hω hh
    rw [hω, Pi.add_apply, hh, Pi.zero_apply, add_zero]
  have hE (n) : ∫ ω, S n ω ^ 2 ∂P = ∑ i ∈ Finset.range n, ∫ ω, V i ω ^ 2 ∂P := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [he, Finset.sum_range_succ, ← ih]
      exact energy (hs n) (hi n) (ha n).aestronglyMeasurable (hz n)
  apply hM.submartingale.exists_ae_tendsto_of_bdd
  refine lt_of_le_of_lt (iSup_le (fun n => ?_))
    (ENNReal.ofReal_lt_top (r := 1 + ∑' i, ∫ ω, V i ω ^ 2 ∂P))
  rw [eLpNorm_one_eq_lintegral_eNorm (ht n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (ht n)]
  apply ENNReal.ofReal_le_ofReal
  have hl : (∫ ω, ‖S n ω‖ ∂P) ≤ ∫ ω, (1 + S n ω ^ 2) ∂P := by
    refine integral_mono (ht n).norm ((integrable_const _).add (hs n).integrable_sq) fun ω => ?_
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (S n ω), sq_nonneg (|S n ω| - 1)]
  rw [integral_add (integrable_const _) (hs n).integrable_sq, hE, integral_const,
    probReal_univ, one_smul] at hl
  exact hl.trans (by gcongr; exact hb.sum_le_tsum _ (fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _))

/-- Sufficient second-moment test for a weighted prequential law.
The scores can depend on the full history at each date. -/
theorem weighted {Y : ℕ → Ω → ℝ} {w : ℕ → ℝ}
    (hm : ∀ i, StronglyMeasurable[ℱ (i + 1)] (Y i)) (hi : ∀ i, MemLp (Y i) 2 P)
    (hw : Monotone w) (hp : ∀ n, 0 < w n) (ht : Tendsto w atTop atTop)
    (hb : Summable (fun i => (∫ ω, Y i ω ^ 2 ∂P) / (w i) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (∑ i ∈ Finset.range n, (Y i ω - P[Y i | ℱ i] ω)) / w n) atTop (𝓝 0) := by
  let A (i) := P[Y i | ℱ i]
  let U (i) := Y i - A i
  have ha (i) : MemLp (A i) 2 P := (hi i).condExp (by norm_num)
  have hu (i) : MemLp (U i) 2 P := (hi i).sub (ha i)
  have hz (i) : P[U i | ℱ i] =ᵐ[P] 0 := by
    have hd := condExp_sub ((hi i).integrable (by norm_num))
      ((ha i).integrable (by norm_num)) (ℱ i)
    rw [condExp_of_stronglyMeasurable (ℱ.le i) stronglyMeasurable_condExp
      ((ha i).integrable (by norm_num))] at hd
    simpa [A, U] using hd
  let V (i) := (w i)⁻¹ • U i
  have hv (i) : MemLp (V i) 2 P := (hu i).const_mul _
  have hV (i) : StronglyMeasurable[ℱ (i + 1)] (V i) :=
    ((hm i).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ i)))).const_smul _
  have hc (i) : P[V i | ℱ i] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul (w i)⁻¹ (U i) (ℱ i) (μ := P), hz i] with ω he hh
    unfold V
    rw [he, Pi.smul_apply, hh, Pi.zero_apply, smul_zero]
  have hs : Summable (fun i => ∫ ω, V i ω ^ 2 ∂P) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => sq_nonneg _) ?_ hb
    intro i
    have he := energy (ha i) (hu i) stronglyMeasurable_condExp.aestronglyMeasurable (hz i)
    have ht : (∫ ω, U i ω ^ 2 ∂P) ≤ ∫ ω, Y i ω ^ 2 ∂P := by
      simp only [U, Pi.sub_apply, add_sub_cancel] at he ⊢
      rw [he]
      exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
    simp only [V, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, div_pow, integral_div]
    exact div_le_div_of_nonneg_right ht (sq_nonneg _)
  filter_upwards [convergent hV hv hc hs] with ω hω
  obtain ⟨c, ht'⟩ := hω
  refine kronecker hw hp ht (c := c) ?_
  simpa only [V, U, A, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul] using ht'

private theorem integrate {T : Type*} [mt : MeasurableSpace T] {Y : Ω → T} {Z : Ω → X}
    (hy : Measurable Y) (hz : MeasurePreserving Z P q)
    (hs : IndepFun Y Z P) {f : T → X → ℝ} (hm : Measurable (uncurry f))
    (hi : Integrable (fun ω => f (Y ω) (Z ω)) P) :
    P[fun ω => f (Y ω) (Z ω) | MeasurableSpace.comap Y mt] =ᵐ[P]
      fun ω => ∫ x, f (Y ω) x ∂q := by
  have he := hs.map_prod_eq_prod_map_map hy.aemeasurable hz.measurable.aemeasurable
  rw [hz.map_eq] at he
  have hG := hy.prodMk hz.measurable
  have hi' : Integrable (uncurry f) ((P.map Y).prod q) := by
    rw [← he]
    exact (integrable_map_measure hm.aestronglyMeasurable hG.aemeasurable).mpr hi
  have hn := hm.stronglyMeasurable.integral_prod_right (ν := q)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hy.comap_le hi (fun _ _ _ =>
    (hi'.integral_prod_left.comp_measurable hy).integrableOn) ?_
      (hn.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
  rintro _ ⟨s, hs, rfl⟩ _
  have he' := setIntegral_prod (uncurry f)
    (s := s) (t := (univ : Set X)) hi'.integrableOn
  rw [← he, setIntegral_map (hs.prod MeasurableSet.univ)
    hm.aestronglyMeasurable hG.aemeasurable] at he'
  have hh : (fun ω => (Y ω, Z ω)) ⁻¹' (s ×ˢ (univ : Set X)) = Y ⁻¹' s := by ext; simp
  rw [hh] at he'
  simp only [setIntegral_univ] at he'
  exact ((setIntegral_map hs hn.aestronglyMeasurable hy.aemeasurable).symm.trans he'.symm)

/-- Compute a conditional expectation by integrating only the fresh
observation. No standard Borel assumptions on observations or histories. -/
theorem fresh_mean (hiid : IsIIDSample q Xs P) (n : ℕ) {f : Ω → X → ℝ}
    (hm : Measurable[((past hiid) n).prod mx] (uncurry f))
    (hi : Integrable (fun ω => f ω (Xs n ω)) P) :
    P[fun ω => f ω (Xs n ω) | past hiid n] =ᵐ[P] fun ω => ∫ x, f ω x ∂q := by
  have hid : Measurable[m, past hiid n] (id : Ω → Ω) :=
    measurable_id.mono le_rfl ((past hiid).le n)
  have hi' : @IndepFun Ω Ω X m (past hiid n) mx id (Xs n) P := by
    change Indep (MeasurableSpace.comap id (past hiid n))
      (MeasurableSpace.comap (Xs n) mx) P
    rw [MeasurableSpace.comap_id]
    exact (fresh hiid n).symm
  have he := integrate (mt := past hiid n) (f := f) hid (hiid.measurePreserving n) hi' hm hi
  rwa [MeasurableSpace.comap_id] at he

/-- A clock strictly positive even before the first observation. -/
def clock (n : ℕ) := log (n + 2)

theorem clock_pos (n) : 0 < clock n := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem clock_mono : Monotone clock := fun i j h => log_le_log (by positivity) (by gcongr)

theorem clock_top : Tendsto clock atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem tick (n : ℕ) : ((n : ℝ)+3)⁻¹ ≤ clock (n+1) - clock n := by
  have h : (0:ℝ) < (n + 2) / (n + 3) := by positivity
  have he := log_le_sub_one_of_pos h
  rw [Real.log_div (by positivity) (by positivity)] at he
  have hh : ((n:ℝ)+2) / (n+3) - 1 = -((n:ℝ)+3)⁻¹ := by field_simp; ring
  rw [hh] at he
  simp only [clock, Nat.cast_add, Nat.cast_one, show (n:ℝ) + 1 + 2 = n + 3 by ring]
  linarith

private theorem root_step {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    (b-a) * √b / b^2 ≤ 2 / √a - 2 / √b := by
  have h : 0 < b := ha.trans_le hb
  have hp := sqrt_pos.mpr ha
  have hq := sqrt_pos.mpr h
  have he := sqrt_le_sqrt hb
  have ht : ((√b)^2 - (√a)^2) * √b / ((√b)^2)^2 ≤ 2 / √a - 2 / √b := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 2 * (√b)^2 - √a * (√b + √a) by nlinarith)]
  rwa [sq_sqrt ha.le, sq_sqrt h.le] at ht

theorem summable_clock :
    Summable (fun n : ℕ => ((n : ℝ) + 2)⁻¹ * √(clock n) / (clock n)^2) := by
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (fun n => by have := clock_pos (n+1); positivity)
    (c := 2 / √(clock 0)) fun n => ?_
  have h (i : ℕ) : ((↑(i+1):ℝ)+2)⁻¹ * √(clock (i+1)) / (clock (i+1))^2 ≤
      -(2 / √(clock (i+1))) - -(2 / √(clock i)) := by
    rw [neg_sub_neg, Nat.cast_add, Nat.cast_one, show (i:ℝ) + 1 + 2 = i + 3 by ring]
    apply le_trans _ (root_step (clock_pos i) (clock_mono (Nat.le_succ i)))
    gcongr
    exact tick i
  apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ => h i)).trans
  rw [Finset.sum_range_sub (fun i => -(2 / √(clock i)))]
  linarith [show 0 ≤ 2 / √(clock n) by positivity]

/-- One square-integrable scale for small jumps, one integrable
scale for extreme observations. The random coefficient absorbed by
the fourth root may for example be O(log log n). -/
def Fits (n : ℕ) (C u y : ℝ) :=
  |y| ≤ √√(clock n) / 2 * √(u / (n+2)) + C * (u / (n+2))

def cut (n : ℕ) (u y : ℝ) :=
  let a := √√(clock n) * √(u / (n+2))
  max (-a) (min a y)

theorem cut_sq (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    cut n u y ^ 2 ≤ ((n : ℝ) + 2)⁻¹ * √(clock n) * u := by
  let a := √√(clock n) * √(u / (n+2))
  have ha : 0 ≤ a := by unfold a; positivity
  have h : |cut n u y| ≤ a := abs_le.mpr
    ⟨le_max_left _ _, max_le (neg_le_self ha) (min_le_left _ _)⟩
  apply (sq_le_sq.mpr (h.trans (le_abs_self a))).trans
  unfold a
  rw [mul_pow, sq_sqrt (sqrt_nonneg _), sq_sqrt (by positivity)]
  exact le_of_eq (by rw [div_eq_inv_mul]; ring)

theorem cut_loss {n : ℕ} {C u y : ℝ} (hc : 0 ≤ C) (hn : 2 * C ≤ √√(clock n))
    (hu : 0 ≤ u) (hy : Fits n C u y) :
    |y - cut n u y| ≤ C / (n+2) * (if n < u then u else 0) := by
  let z := u / (n+2)
  let a := √√(clock n) * √z
  have hz : 0 ≤ z := by unfold z; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have h : |y| ≤ a/2 + C*z := by unfold Fits at hy; unfold a z; linarith
  rcases le_or_gt u n with hb | hb
  · rw [ite_eq_right hb.not_gt, mul_zero]
    have hl : z ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have he : z ≤ √z := (le_sqrt hz hz).mpr (by nlinarith)
    have hx : |y| ≤ a := by
      unfold a at h ⊢
      linarith [mul_le_mul_of_nonneg_right hn (sqrt_nonneg z),
        mul_le_mul_of_nonneg_left he hc]
    rw [show cut n u y = y from (by
      change max (-a) (min a y) = y
      rw [min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]), sub_self, abs_zero]
  · rw [ite_eq_left hb, div_mul_eq_mul_div, mul_div_assoc]
    change |y - max (-a) (min a y)| ≤ C*z
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rcases le_or_gt a y with he | he
    · rw [min_eq_left he, max_eq_right (neg_le_self ha), abs_of_nonneg (sub_nonneg.mpr he)]
      linarith
    rw [min_eq_right he.le, abs_le]
    exact ⟨by
      rcases le_total (-a) y with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; linarith,
      by linarith [le_max_right (-a) y, mul_nonneg hc hz]⟩

variable {U : X → ℝ}

omit [IsProbabilityMeasure P] in
private theorem rare (hiid : IsIIDSample q Xs P) (hm : Measurable U)
    (hu : ∀ x, 0 ≤ U x) (hi : Integrable U q) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, U (Xs n ω) ≤ n := by
  let E (n : ℕ) := {x | U x ∈ Ioi (n:ℝ)}
  have he (n) : P (Xs n ⁻¹' E n) = q (E n) :=
    (hiid.measurePreserving n).measure_preimage ((hm measurableSet_Ioi).nullMeasurableSet)
  have h : (∑' n, P (Xs n ⁻¹' E n)) < ⊤ := by
    simp_rw [he]
    let : MeasureSpace X := ⟨q⟩
    let : IsProbabilityMeasure (volume : Measure X) := inferInstanceAs (IsProbabilityMeasure q)
    exact tsum_prob_mem_Ioi_lt_top (X := U) hi hu
  filter_upwards [ae_eventually_notMem h.ne] with ω hω
  exact hω.mono fun _ hn => le_of_not_gt hn

omit [IsProbabilityMeasure q] in
private theorem tail (hm : Measurable U) (hu : ∀ x, 0 ≤ U x) (hi : Integrable U q) :
    Tendsto (fun n : ℕ => ∫ x, (if (n:ℝ) < U x then U x else 0) ∂q) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero X ℝ (μ := q)]
  refine tendsto_integral_of_dominated_convergence U (fun n =>
    (hm.ite (measurableSet_lt measurable_const hm) measurable_const).aestronglyMeasurable)
    hi (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs]
    split
    · exact (abs_of_nonneg (hu x)).le
    · rw [abs_zero]; exact hu x
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (U x)] with n hn
    exact (ite_eq_right hn.not_gt).symm

private theorem penalty {f : X → ℝ} {C : ℝ} {n : ℕ}
    (hm : Measurable U) (hu : ∀ x, 0 ≤ U x) (hi : Integrable U q)
    (hf : Measurable f) (hc : 0 ≤ C) (hn : 2 * C ≤ √√(clock n))
    (he : ∀ᵐ x ∂q, Fits n C (U x) (f x)) :
    |(∫ x, f x ∂q) - ∫ x, cut n (U x) (f x) ∂q| ≤
      C / (n+2) * ∫ x, (if (n:ℝ) < U x then U x else 0) ∂q := by
  let a (x : X) := cut n (U x) (f x)
  let t (x : X) := if (n:ℝ) < U x then U x else 0
  have ha : Measurable a := by unfold a cut; fun_prop
  have ht : Integrable t q := by
    refine hi.mono' ((hm.ite (measurableSet_lt measurable_const hm)
      measurable_const).aestronglyMeasurable) ?_
    filter_upwards with x
    dsimp [t]
    split
    · exact (abs_of_nonneg (hu x)).le
    · rw [abs_zero]; exact hu x
  have hs := ht.const_mul (C / (n+2))
  have h₁ : ∀ᵐ x ∂q, ‖(f - a) x‖ ≤ C / (n+2) * t x := by
    filter_upwards [he] with x hx
    rw [Real.norm_eq_abs]
    exact cut_loss hc hn (hu x) hx
  have h₂ : Integrable (f - a) q := hs.mono' (hf.sub ha).aestronglyMeasurable h₁
  have h₃ : MemLp a 2 q :=
    (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr
      ((hi.const_mul _).mono_nonneg (ha.pow_const 2).aestronglyMeasurable
        (.of_forall fun _ => sq_nonneg _) (.of_forall fun x => cut_sq n (hu x) _))
  have h₄ := h₃.integrable (by norm_num)
  have h₅ : Integrable f q := by simpa using h₂.add h₄
  have h := norm_integral_le_of_norm_le hs h₁
  rw [Real.norm_eq_abs, integral_sub' h₅ h₄, integral_const_mul] at h
  exact h

private theorem bounded (hiid : IsIIDSample q Xs P)
    {f : ℕ → Ω → X → ℝ}
    (hm : ∀ n, Measurable[(past hiid n).prod mx] (uncurry (f n)))
    (hU : Measurable U) (hi : Integrable U q)
    (hb : ∀ n ω x, f n ω x ^ 2 ≤ ((n : ℝ) + 2)⁻¹ * √(clock n) * U x) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n,
      (f i ω (Xs i ω) - ∫ x, f i ω x ∂q)) / clock n) atTop (𝓝 0) := by
  let Y (n) (ω) := f n ω (Xs n ω)
  let a (n : ℕ) := ((n : ℝ) + 2)⁻¹ * √(clock n)
  have ha (n) : StronglyMeasurable[past hiid (n+1)] (Y n) := by
    have hid : Measurable[past hiid (n+1), past hiid n] (id : Ω → Ω) :=
      measurable_iff_comap_le.mpr (by rw [MeasurableSpace.comap_id]
                                      exact (past hiid).mono (Nat.le_succ n))
    exact ((hm n).comp (hid.prodMk (observed hiid (Nat.lt_succ_self n)))).stronglyMeasurable
  have hg (n) := ((hiid.measurePreserving n).integrable_comp_of_integrable hi).const_mul (a n)
  have hl (n) : (fun ω => Y n ω ^ 2) ≤ᵐ[P] (fun ω => a n * U (Xs n ω)) :=
    .of_forall fun _ => hb _ _ _
  have h2 (n) : MemLp (Y n) 2 P := by
    have hh := ((ha n).mono ((past hiid).le _)).measurable
    exact (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr
      ((hg n).mono_nonneg (hh.pow_const 2).aestronglyMeasurable
        (.of_forall fun _ => sq_nonneg _) (hl n))
  have hs : Summable (fun i => (∫ ω, Y i ω ^ 2 ∂P) / (clock i) ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun i => div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)) ?_
        (summable_clock.mul_right (∫ x, U x ∂q))
    intro n
    have hx := hiid.measurePreserving n
    have he := integral_mono_ae (h2 n).integrable_sq (hg n) (hl n)
    rw [integral_const_mul, Function.comp_def,
      ← integral_map hx.measurable.aemeasurable hU.aestronglyMeasurable, hx.map_eq] at he
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right he (sq_nonneg _)
  filter_upwards [weighted ha h2 clock_mono clock_pos clock_top hs,
    ae_all_iff.mpr fun i => fresh_mean hiid i (hm i)
      ((h2 i).integrable (by norm_num))] with ω ht he
  refine ht.congr fun n => ?_
  exact congrArg (· / clock n) (Finset.sum_congr rfl fun i _ => congrArg (Y i ω - ·) (he i))

/-- The shift of the clock only avoids division by zero at startup. -/
theorem unshift {g : ℕ → ℝ} (h : Tendsto (fun n => g n / clock n) atTop (𝓝 0)) :
    Tendsto (fun n => g n / log n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 2, h.eventually (Metric.ball_mem_nhds _
    (half_pos hε))] with n hn he
  have hl : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < log n := log_pos (by linarith)
  have hb : clock n ≤ 2 * log n := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← log_pow]
    exact log_le_log (by positivity) (by nlinarith)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (clock_pos n),
    div_lt_iff₀ (clock_pos n)] at he
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog, div_lt_iff₀ hlog]
  nlinarith

/-- On a typical stream the accumulated conditional mean and realized
score differ by o(log n). One conull set of fresh observations works
for all sufficiently late dates along that stream. -/
theorem law (hiid : IsIIDSample q Xs P)
    {f : ℕ → Ω → X → ℝ} (hm : ∀ n, Measurable[(past hiid n).prod mx] (uncurry (f n)))
    (hU : Measurable U) (hu : ∀ x, 0 ≤ U x) (hi : Integrable U q)
    {s : Set X} (hs : ∀ᵐ x ∂q, x ∈ s)
    (h : ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ s, Fits n C (U x) (f n ω x)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n,
      (f i ω (Xs i ω) - ∫ x, f i ω x ∂q)) / log n) atTop (𝓝 0) := by
  let g (n : ℕ) (ω : Ω) (x : X) := cut n (U x) (f n ω x)
  have hg (n) : Measurable[(past hiid n).prod mx] (uncurry (g n)) := by
    let : MeasurableSpace Ω := past hiid n
    have hf : Measurable (uncurry (f n)) := hm n
    have hx : Measurable (fun z : Ω × X => U z.2) := hU.comp measurable_snd
    exact ((hx.div_const _).sqrt.const_mul _).neg.max
      (((hx.div_const _).sqrt.const_mul _).min hf)
  have ht := bounded (f := g) hiid hg hU hi (fun n ω x => cut_sq n (hu x) _)
  have ha := ae_all_iff.mpr fun n => (hiid.measurePreserving n).quasiMeasurePreserving.ae hs
  filter_upwards [ht, rare hiid hU hu hi, ha, h] with ω he hr hx hω
  obtain ⟨C, hc, hC⟩ := hω
  let d (i : ℕ) := (f i ω (Xs i ω) - ∫ x, f i ω x ∂q) -
    (g i ω (Xs i ω) - ∫ x, g i ω x ∂q)
  have hd : Tendsto (fun n => (∑ i ∈ Finset.range n, d i) / clock n) atTop (𝓝 0) := by
    apply negligible clock_top
    intro ε hε
    have ht' := (tail hU hu hi).const_mul (2*C)
    rw [mul_zero] at ht'
    filter_upwards [hr, hC, (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp
      clock_top)).eventually_ge_atTop (2*C), ht'.eventually (gt_mem_nhds hε)] with n hn hh hp hb
    have h₁ := cut_loss hc hp (hu _) (hh _ (hx n))
    rw [ite_eq_right hn.not_gt, mul_zero, abs_nonpos_iff, sub_eq_zero] at h₁
    have hm' : Measurable (f n ω) := by
      let : MeasurableSpace Ω := past hiid n
      exact (hm n).comp (measurable_const.prodMk measurable_id)
    have h₂ := penalty hU hu hi hm' hc hp (hs.mono (fun _ => hh _))
    unfold d g
    rw [← h₁, sub_sub_sub_cancel_left, abs_sub_comm]
    apply h₂.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (tick n) hε.le)
    rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hl := hd.add he
  simp only [add_zero] at hl
  apply unshift
  refine hl.congr fun n => ?_
  simp only [d, Finset.sum_sub_distrib, sub_div, sub_add_cancel]

section Transform

variable {w : ℕ → Ω → ℝ} {g : X → ℝ}

/-- Predictable weights may use completed histories, as occurs for
evidence integrals over priors specified only almost everywhere. -/
theorem isometry (hiid : IsIIDSample q Xs P)
    (hm : ∀ k, AEStronglyMeasurable[past hiid k] (w k) P)
    (hw : ∀ k ω, |w k ω| ≤ 1) (hg : Measurable g) (h₂ : MemLp g 2 q)
    (h₀ : ∫ x, g x ∂q = 0) (n : ℕ) :
    let S ω := ∑ k ∈ Finset.range n, w k ω * g (Xs k ω)
    MemLp S 2 P ∧ (∫ ω, S ω ^ 2 ∂P) =
      (∑ k ∈ Finset.range n, ∫ ω, w k ω ^ 2 ∂P) * ∫ x, g x ^ 2 ∂q := by
  let U (k : ℕ) ω := w k ω * g (Xs k ω)
  let S (n : ℕ) ω := ∑ k ∈ Finset.range n, U k ω
  have ha (k) : AEStronglyMeasurable[past hiid (k+1)] (U k) P :=
    ((hm k).mono ((past hiid).mono (Nat.le_succ k))).mul
      (hg.comp (observed hiid (Nat.lt_succ_self k))).aestronglyMeasurable
  have hv (k) := h₂.comp_measurePreserving (hiid.measurePreserving k)
  have hu (k) : MemLp (U k) 2 P := by
    refine (hv k).norm.mono' ((ha k).mono ((past hiid).le _)) (.of_forall fun ω => ?_)
    simp only [U, Real.norm_eq_abs, abs_mul, comp_apply]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw k ω)
  have hs (k) : MemLp (S k) 2 P := memLp_finsetSum _ fun i _ => hu i
  have ht (k) : AEStronglyMeasurable[past hiid k] (S k) P := by
    induction k with
    | zero => simp only [S, Finset.range_zero, Finset.sum_empty]; exact aestronglyMeasurable_const
    | succ k ih =>
      rw [show S (k+1) = S k + U k from funext fun _ => Finset.sum_range_succ _ _]
      exact (ih.mono ((past hiid).mono (Nat.le_succ k))).add (ha k)
  refine ⟨hs n, ?_⟩
  change (∫ ω, S n ω ^ 2 ∂P) = _
  induction n with
  | zero => simp [S]
  | succ k ih =>
    have hz : P[U k | past hiid k] =ᵐ[P] 0 := by
      have hi := (hv k).integrable (by norm_num)
      have hh := fresh_mean hiid k (f := fun _ => g) (hg.comp measurable_snd) hi
      refine (condExp_mul_of_aestronglyMeasurable_left (hm k)
        ((hu k).integrable (by norm_num)) hi).trans ?_
      filter_upwards [hh] with ω he
      rw [Pi.mul_apply,he,h₀,mul_zero,Pi.zero_apply]
    have hh : ∫ ω, U k ω ^ 2 ∂P = (∫ ω, w k ω ^ 2 ∂P) * ∫ x, g x ^ 2 ∂q := by
      let f (ω) := w k ω ^ 2
      let G (ω) := g (Xs k ω) ^ 2
      have hf : AEStronglyMeasurable[past hiid k] f P := by
        simp only [f, sq]
        exact (hm k).mul (hm k)
      have he : (fun ω => U k ω ^ 2) = f * G :=
        funext fun ω => mul_pow _ _ _
      have hi : Integrable G P := (hv k).integrable_sq
      have hh := fresh_mean hiid k (f := fun _ x => g x ^ 2)
        ((hg.pow_const (2:ℕ)).comp measurable_snd) hi
      have hfG : Integrable (f * G) P := he ▸ (hu k).integrable_sq
      rw [he, ← integral_condExp ((past hiid).le k), ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [hh,condExp_mul_of_aestronglyMeasurable_left hf hfG hi] with ω hω hω'
      rw [hω',Pi.mul_apply,hω]
    have he : S (k+1) = S k + U k := funext fun _ => Finset.sum_range_succ _ _
    rw [he,Finset.sum_range_succ,add_mul,← ih,← hh]
    exact energy (hs k) (hu k) (ht k) hz

end Transform

end Rati.SLT.Phase.Sequential.LogAverage
