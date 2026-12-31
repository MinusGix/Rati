/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.StreamControl
import RatiSLT.Analytic.Crossing

/-!
# Local stability of empirical evidence along a single sample path

Keep a prefix of length n and inspect every extension of length
k ≤ H(n), where H(n)/n tends to zero. After removing the empirical
reference likelihood, the change of free energy is uniformly small
in probability, even for an entire compact range of positive
inverse temperatures. Subtracting Watanabe's logarithmic penalty
gives the corresponding result for the order-one residual.

The proof compares the two **integrals** by a pair of changes of
temperature on the original prefix. No monotonicity in sample
size, optional stopping assumption or independent refit is used.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B : Basin q} {Xs : ℕ → Ω → X} {n H k : ℕ} {ω : Ω} {C β l u : ℝ}

/-- Relative error scale for the nearby-sample comparison. -/
def slack (n H : ℕ) := 4 * √((H:ℝ)/n)

/-- Free energy relative to the empirical reference, with both
logarithmic penalties retained. -/
def relativeEnergy (B : Basin q) (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  -log (B.relative β Xs x)

omit [IsProbabilityMeasure q] in
theorem Valid.relativeEnergy_eq {x : ℕ × Ω} (h : B.Valid Xs x) (β : ℝ) :
    B.relativeEnergy β Xs x = B.penalty x.1 + B.residual β Xs x := by
  unfold relativeEnergy
  linarith [B.energy_eq β Xs x, h.energy_identity β]

omit [IsProbabilityMeasure q] in
theorem fluctuation_statistic (B : Basin q) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω)
    (w : Fin B.d → ℝ) :
    B.statistic Xs (n,ω) w = -(n * excessLoss q B.p B.w₀ w) -
      B.fluctuation n (fun i => Xs i ω) w := by
  rw [B.fluctuation_eq, statistic]
  dsimp
  ring

private theorem comparison {t δ C f g h : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hf : |f| ≤ C * t) (hg : |g| ≤ C * (δ * t)) (hh : 0 ≤ h) (hh' : h ≤ (δ * t) ^ 2) :
    |-(h+g)| ≤ 4 * δ * (C^2 - (-t^2-f)) := by
  have he : 0 ≤ t^2 + C^2 + 2*f := by nlinarith [(abs_le.mp hf).1, sq_nonneg (t-C)]
  have h₁ : h ≤ δ * t^2 := by
    rw [mul_pow] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg t))
  have h₂ : C * (δ * t) ≤ δ*(t^2+C^2) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t-C)]) hd
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hh]
  nlinarith [mul_nonneg hd he, mul_nonneg hd (sq_nonneg C)]

omit [IsProbabilityMeasure q] in
/-- One pointwise envelope works for every temperature. -/
theorem increment (hn : 0 < n) (hk : k ≤ H) (hH : H ≤ n)
    (h₀ : B.Controlled n (C * √n) (fun j => Xs j ω))
    (h₁ : B.Controlled k (C * √H) (Blocks.data Xs n ω)) :
    ∀ᵐ w ∂priorMeasure B.φ B.W,
      |B.statistic Xs (n+k,ω) w - B.statistic Xs (n,ω) w| ≤
        slack n H * (C^2 - B.statistic Xs (n,ω) w) := by
  have hm : ∀ᵐ w ∂priorMeasure B.φ B.W, w ∈ B.W :=
    (ae_withDensity_iff' B.prior_integrable.aemeasurable.ennreal_ofReal).mpr
      ((ae_restrict_mem B.standing.compact.measurableSet).mono fun _ h _ => h)
  filter_upwards [h₀, h₁, hm] with w h₀ h₁ hw
  let K := excessLoss q B.p B.w₀ w
  have hK : 0 ≤ K := B.standing.rfv.excessLoss_nonneg w hw
  let t := √n * √K
  let δ := √((H:ℝ)/n)
  have hd : δ ≤ 1 :=
    sqrt_le_one.mpr (div_le_one_of_le₀ (by exact_mod_cast hH) (by positivity))
  have he : δ * t = √H * √K := by
    unfold δ t
    rw [← mul_assoc, sqrt_div (Nat.cast_nonneg _), div_mul_cancel₀ _ (by positivity : √n ≠ 0)]
  have ht : t^2 = n * K := by
    rw [show t = √n * √K from rfl, mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt hK]
  have h' : (k:ℝ)*K ≤ (δ * t) ^ 2 := by
    rw [he, mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt hK]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hK
  have hh := comparison (C := C) (t := t) (δ := δ)
    (sqrt_nonneg _) hd (by rw [← mul_assoc]; exact h₀)
    (by rw [he, ← mul_assoc]; exact h₁) (mul_nonneg (Nat.cast_nonneg _) hK) h'
  rw [ht] at hh
  rw [B.fluctuation_statistic, B.fluctuation_statistic,
    B.fluctuation_add (Nat.le_add_right n k), Nat.add_sub_cancel_left, Nat.cast_add]
  unfold slack
  convert hh using 2
  change -((n+k:ℝ) * K) - (_ + B.fluctuation k (Blocks.data Xs n ω) w) - _ = _
  ring

omit [IsProbabilityMeasure q] in
private theorem price {x y : ℕ × Ω} {a b d : ℝ} (hx : B.Valid Xs x) (hy : B.Valid Xs y)
    (h : ∀ᵐ w ∂priorMeasure B.φ B.W,
      a * B.statistic Xs x w ≤ d + b * B.statistic Xs y w) :
    B.relativeEnergy b Xs y ≤ d + B.relativeEnergy a Xs x := by
  have he : B.relative a Xs x ≤ exp d * B.relative b Xs y := by
    rw [← B.mgf_relative, ← B.mgf_relative, mgf, mgf, ← integral_const_mul]
    refine integral_mono_ae (hx.integrable _) ((hy.integrable _).const_mul _) ?_
    filter_upwards [h] with w hw
    rw [← exp_add, exp_le_exp]
    exact hw
  have hh := log_le_log (hx.positive _) he
  rw [log_mul (exp_pos _).ne' (hy.positive _).ne', log_exp] at hh
  unfold relativeEnergy
  linarith

omit [IsProbabilityMeasure q] in
theorem sandwich (hn : 0 < n) (hk : k ≤ H) (hH : H ≤ n)
    (h₀ : B.Controlled n (C * √n) (fun j => Xs j ω))
    (h₁ : B.Controlled k (C * √H) (Blocks.data Xs n ω))
    (hv : ∀ j, B.Valid Xs (j, ω)) (hβ : 0 ≤ β) :
    B.relativeEnergy β Xs (n+k,ω) ∈ Icc
      (B.relativeEnergy (β*(1-slack n H)) Xs (n,ω) - β * slack n H * C^2)
      (B.relativeEnergy (β*(1+slack n H)) Xs (n,ω) + β * slack n H * C^2) := by
  have h := increment hn hk hH h₀ h₁
  constructor
  · rw [sub_le_iff_le_add, add_comm]
    refine price (hv _) (hv _) ?_
    filter_upwards [h] with w hw
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hβ]
  rw [add_comm _ (β * slack n H * C^2)]
  refine price (hv _) (hv _) ?_
  filter_upwards [h] with w hw
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hw).1 hβ]


omit [IsProbabilityMeasure q] in
private theorem bound_extension {K : ℝ}
    (hn : 0 < n) (hk : k ≤ H) (hH : H ≤ n)
    (hs : slack n H ≤ 1 / 2) (hl : 0 < l) (hβ : β ∈ Icc l u)
    (h₀ : B.Controlled n (C * √n) (fun j => Xs j ω))
    (h₁ : B.Controlled k (C * √H) (Blocks.data Xs n ω))
    (hv : ∀ j, B.Valid Xs (j, ω))
    (hr : ∀ a ∈ Icc (l / 2) (2 * u), ∀ b ∈ Icc (l / 2) (2 * u),
      |B.residual b Xs (n, ω) - B.residual a Xs (n, ω)| ≤ K * |b - a|) :
    |B.relativeEnergy β Xs (n+k, ω) - B.relativeEnergy β Xs (n, ω)| ≤
      (K + C^2) * β * slack n H := by
  have hβ' := hl.trans_le hβ.1
  have hₛ : 0 ≤ slack n H := by unfold slack; positivity
  have h := sandwich hn hk hH h₀ h₁ hv hβ'.le
  have hu : β ∈ Icc (l / 2) (2 * u) := by
    constructor <;> linarith only [hl, hβ.1, hβ.2]
  have hsm : 0 ≤ β * slack n H := by positivity
  have hsb : β * slack n H ≤ β * (1 / 2) := mul_le_mul_of_nonneg_left hs hβ'.le
  have ha := hr β hu (β * (1 - slack n H)) (by constructor <;>
    linarith only [hl, hβ.1, hβ.2, hsm, hsb])
  have hb := hr β hu (β * (1 + slack n H)) (by constructor <;>
    linarith only [hl, hβ.1, hβ.2, hsm, hsb])
  rw [abs_of_nonpos (show β * (1 - slack n H) - β ≤ 0 by linarith only [hsm])] at ha
  rw [abs_of_nonneg (show 0 ≤ β * (1 + slack n H) - β by linarith only [hsm])] at hb
  rw [Set.mem_Icc, (hv n).relativeEnergy_eq, (hv n).relativeEnergy_eq] at h
  rw [abs_le, (hv n).relativeEnergy_eq]
  constructor
  · linarith only [h.1, (abs_le.mp ha).1]
  · linarith only [h.2, (abs_le.mp hb).2]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (B : Basin q)

/-- The maximum change over a deterministic block H has order
√(H/n) in probability. Constants at each confidence level work
for every start n large enough and every H with 4√(H/n) ≤ 1 / 2.
Only the confidence statement, not a single event, is uniform in H. -/
theorem local_modulus (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : l ≤ u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ H ≤ n, slack n H ≤ 1 / 2 →
      P.real {ω | ¬ ∀ k ≤ H, ∀ β ∈ Icc l u,
        |B.relativeEnergy β Xs (n+k, ω) - B.relativeEnergy β Xs (n, ω)| ≤
          M * √((H:ℝ)/n)} ≤ δ := by
  have hp := hl.trans_le hu
  have he : 0 < δ/4 := by positivity
  obtain ⟨K, hk, hr⟩ := (B.concaveRemainder hiid).lipschitz (half_pos hl)
    (show 0 < 2 * u by positivity)
  obtain ⟨D, hd⟩ := hk _ he
  obtain ⟨C, _, hc⟩ := B.maximal_fluctuation hiid he
  have hv : ∀ᶠ x in inProbability P, ∀ j, B.Valid Xs (j, x.2) :=
    eventually_of_ae (.of_forall fun _ => B.ae_valid hiid)
  refine ⟨(|D| + C^2) * u * 4, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hd,
    eventually_inProbability.mp (hr.and hv) _ he] with n hn hd' hv' H hH hs
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hd' hv'))
      ((measureReal_union_le _ _).trans (add_le_add (hc 0 n) (hc n H)))).trans_eq
        (by ring)))
  intro ω hω
  by_contra hnone
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_not] at hnone
  obtain ⟨⟨hk', hr', hv''⟩, h₀, h₁⟩ := hnone
  have hz : B.Controlled n (C * √n) (fun j => Xs j ω) := by
    rw [show (fun j => Xs j ω) = Blocks.data Xs 0 ω by ext; simp [Blocks.data]]
    exact h₀ n le_rfl
  apply hω
  intro k hk β hβ
  refine (bound_extension hn hk hH hs hl hβ hz (h₁ k hk) hv'' hr').trans ?_
  rw [slack, ← mul_assoc]
  have hD := (le_abs_self _).trans (hk'.trans (le_abs_self D))
  have hβ' := hl.trans_le hβ.1
  gcongr
  exact hβ.2


variable {H : ℕ → ℕ} {ε : ℝ}

/-- A simultaneous statement for all stopping rules inside any
sublinear block, with no measurability restriction on the rule. -/
theorem local_stability (hiid : IsIIDSample q Xs P)
    (hs : Tendsto (fun n => (H n : ℝ) / n) atTop (𝓝 0))
    (hl : 0 < l) (hu : l ≤ u) (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ k ≤ H x.1, ∀ β ∈ Icc l u,
      |B.relativeEnergy β Xs (x.1+k, x.2) - B.relativeEnergy β Xs x| < ε := by
  apply eventually_inProbability.mpr
  intro δ hδ
  obtain ⟨M, _, hm⟩ := B.local_modulus hiid hl hu hδ
  have ht : Tendsto (fun n => √((H n : ℝ) / n)) atTop (𝓝 0) := by
    simpa using hs.sqrt
  have ht' (D : ℝ) : Tendsto (fun n => D * √((H n : ℝ) / n)) atTop (𝓝 0) := by
    simpa using ht.const_mul D
  filter_upwards [hm, hs.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0,
    (ht' 4).eventually (gt_mem_nhds (half_pos one_pos)),
    (ht' M).eventually (gt_mem_nhds hε)] with n hn hN hp hH hM
  have hle : H n ≤ n := by
    have h := (div_lt_one (by positivity : 0 < (n:ℝ))).mp hN
    exact_mod_cast h.le
  refine (measureReal_mono ?_).trans (hn (H n) hle hH.le)
  exact fun _ hh h => hh fun k hk β hβ => (h k hk β hβ).trans_lt hM


private theorem log_step {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |log b - log a| ≤ (b-a)/a := by
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log ha hab)), ← log_div
    (ha.trans_le hab).ne' ha.ne', sub_div, div_self ha.ne']
  exact log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)

omit [IsProbabilityMeasure q] in
/-- Over the same block the change of the logarithmic penalties is of
smaller order, at most a constant times H/n. -/
theorem penalty_step {H : ℕ} (hn : 0 < (n : ℝ)) (hl : 1 ≤ log n) (hk : k ≤ H) :
    |B.penalty (n+k) - B.penalty n| ≤
      (|B.lam| + |(B.m : ℝ) - 1|) * (H / (n : ℝ)) := by
  have hp : (n : ℝ) ≤ (n+k : ℕ) := by exact_mod_cast Nat.le_add_right n k
  have h : |log (n+k : ℕ) - log n| ≤ (H : ℝ) / n := by
    refine (log_step hn hp).trans ?_
    rw [Nat.cast_add, add_sub_cancel_left]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk) hn.le
  have h' : |log (log (n+k : ℕ)) - log (log n)| ≤ (H : ℝ) / n := by
    refine (log_step (one_pos.trans_le hl) (log_le_log hn hp)).trans ?_
    exact (div_le_self (sub_nonneg.mpr (log_le_log hn hp)) hl).trans
      ((le_abs_self _).trans h)
  unfold penalty
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h' (abs_nonneg _))

/-- The order-one random term is common to all these sample sizes,
up to a uniformly vanishing error. -/
theorem residual_stability (hiid : IsIIDSample q Xs P)
    (hs : Tendsto (fun n => (H n : ℝ) / n) atTop (𝓝 0))
    (hl : 0 < l) (hu : l ≤ u) (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ k ≤ H x.1, ∀ β ∈ Icc l u,
      |B.residual β Xs (x.1+k, x.2) - B.residual β Xs x| < ε := by
  have ht : Tendsto (fun n => (|B.lam| + |(B.m : ℝ) - 1|) * ((H n : ℝ) / n)) atTop
      (𝓝 0) := by simpa using hs.const_mul (|B.lam| + |(B.m : ℝ) - 1|)
  have ha : ∀ᶠ x in inProbability P, ∀ j, B.Valid Xs (j, x.2) :=
    eventually_of_ae (.of_forall fun _ => B.ae_valid hiid)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ha, B.local_stability hiid hs hl hu (half_pos hε),
    horizon.eventually (ht.eventually (gt_mem_nhds (half_pos hε))),
    horizon.eventually (hn.eventually (eventually_gt_atTop 0)),
    horizon.eventually ((tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1))]
    with x hx he ht' hn' hl' k hk β hβ
  have h := he k hk β hβ
  rw [(hx _).relativeEnergy_eq, (hx _).relativeEnergy_eq, add_sub_add_comm] at h
  have h' := (B.penalty_step hn' hl' hk).trans_lt ht'
  rw [abs_lt] at h h' ⊢
  constructor <;> linarith only [h.1, h.2, h'.1, h'.2]

end Rati.SLT.Phase.Basin
