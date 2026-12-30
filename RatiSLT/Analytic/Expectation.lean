/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Margins
import RatiSLT.Analytic.Selection

/-!
# Expected free energies at the second moment endpoint

Use the uniformly integrable envelope of the squared empirical process
to take expectations in the phase law. A compact range of positive
temperatures can be searched on the same observations. No fourth
moments, Gaussian independence or distinct winning basins are assumed.

In a single basin the mean residual is the expected negative log of
the resolved stochastic integral. In a family the centering is the
minimum of the **empirical** leading energies. Replacing this random
minimum by the best expected score can miss a square-root correction.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory Real ProbabilityTheory Set SingularLearningTheory

variable {I X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {Xs : ℕ → Ω → X} (B : Basin q)
  {b : ℕ × Ω → ℝ} {l u β : ℝ}

/-- One bound for all powers in a compact positive interval. Its
tails are small uniformly over sample sizes. -/
theorem uniform_residual_bound (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u) :
    ∃ Y : ℕ → Ω → ℝ, UniformIntegrable Y 1 P ∧ (∀ n ω, 0 ≤ Y n ω) ∧
      ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ a ∈ Icc l u, |B.residual a Xs (n, ω)| ≤ Y n ω := by
  obtain ⟨D, -, hp, hD, hd⟩ := B.deviation_uniform hiid
  obtain ⟨C, T, hc⟩ := B.deviation_error_scaled (Xs := Xs) hl hu
  refine ⟨fun n ω => |C| + u / 2 * D (n, ω), Uniform.add
    (uniformIntegrable_const le_rfl (by simp) (memLp_const _)) (Uniform.mul hD _),
    fun n ω => add_nonneg (abs_nonneg _) (mul_nonneg (half_pos hu).le (hp _)), ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1:ℝ), eventually_gt_atTop 0]
    with n hn hn' hn''
  filter_upwards [hd, B.ae_valid hiid] with ω hw hv a ha
  have he := hc (n, ω) a _ n (hv n) (hw n hn'') (hp _) (hl.trans_le ha.1) hn
    (mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _))
  have eq : B.energy a Xs (n, ω) - B.approximation a n Xs (n, ω) =
      B.residual a Xs (n, ω) := by
    rw [energy_eq, approximation, B.log_scale hn']
    unfold profile Profile.basin Profile.realScore penalty
    dsimp
    ring
  rw [eq] at he
  exact he.trans (add_le_add (le_abs_self _) (by
    linarith only [mul_le_mul_of_nonneg_left ha.2 (hp (n, ω))]))

/-- Watanabe residuals can be averaged, even with a random temperature
and without integrability of the reference log likelihood. -/
theorem residual_aui (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u)
    (hr : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, b (n, ω) ∈ Icc l u) :
    AsympUnifIntegrable P (fun n ω => B.residual (b (n, ω)) Xs (n, ω)) := by
  obtain ⟨Y, hY, -, hy⟩ := B.uniform_residual_bound hiid hl hu
  refine (Uniform.asymptotic hY).of_abs_le ?_
  filter_upwards [hr, hy] with n hn hx
  filter_upwards [hn, hx] with ω hw hh
  exact hh _ hw

namespace Atlas

variable {B} (A : B.Atlas)

/-- The limiting mean is expressed on any chosen version of the
resolved process. Its integrability is a conclusion. -/
theorem mean_residual (hiid : IsIIDSample q Xs P)
    (E : EmpiricalProcessLimit q A.charts.f Xs P Q) (hβ : 0 < β)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hb : Tendsto b (inProbability P) (𝓝 β)) (hl : 0 < l) (hu : 0 < u)
    (hr : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, b (n, ω) ∈ Icc l u) :
    let W := fun z => -log (A.integralLimit β (E.Ψlim z))
    Integrable W Q ∧ Tendsto (fun n => ∫ ω, B.residual (b (n, ω)) Xs (n, ω) ∂P)
      atTop (𝓝 (∫ z, W z ∂Q)) := by
  let R := A.adaptive hiid hβ hm hb
  have hc : Continuous (fun z : C(A.charts.U, ℝ) => -log (A.integralLimit β z)) :=
    ((A.continuous_integralLimit hβ).log (fun z => (A.integralLimit_pos hβ z).ne')).neg
  have ht : TendstoInDistribution (fun n ω => B.residual (b (n, ω)) Xs (n, ω))
      atTop (fun z => -log (A.integralLimit β (E.Ψlim z))) (fun _ => P) Q := by
    have hy := E.tendsto.continuous_comp hc
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hy ?_ R.measurable
    exact tendsto_inProbability_iff.mp (R.error E.Ψ E.Ψ_ae_eq)
  have ha := B.residual_aui hiid hl hu hr
  exact ⟨ha.integrable_limit ht, ha.tendsto_integral ht⟩

end Atlas

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem fit_integral (hiid : IsIIDSample q Xs P) (hi : Integrable B.reference q)
    {n : ℕ} (hn : 0 < n) : Integrable (fun ω => B.fit Xs (n, ω)) P ∧
    (∫ ω, B.fit Xs (n, ω) ∂P) = B.loss := by
  have h (i) : Integrable (fun ω => B.reference (Xs i ω)) P :=
    (hiid.measurePreserving i).integrable_comp_of_integrable hi
  have he (i) : (∫ ω, B.reference (Xs i ω) ∂P) = ∫ z, B.reference z ∂q := by
    rw [← integral_map (hiid.measurePreserving i).measurable.aemeasurable
      B.measurable_reference.aestronglyMeasurable, (hiid.measurePreserving i).map_eq]
  refine ⟨(integrable_finsetSum (Finset.range n) fun i _ => h i).neg.div_const (n : ℝ), ?_⟩
  change (∫ ω, -(∑ i ∈ Finset.range n, B.reference (Xs i ω)) / n ∂P) =
    -∫ z, B.reference z ∂q
  rw [integral_div, integral_neg, integral_finsetSum _ (fun i _ => h i)]
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

omit [IsProbabilityMeasure q] in
/-- Subtracting the fitted reference before averaging is exact at a
deterministic power. -/
theorem expected_energy_eq (hiid : IsIIDSample q Xs P) (hi : Integrable B.reference q)
    {n : ℕ} (hn : 0 < n) {a : ℝ} (hr : Integrable (fun ω => B.residual a Xs (n, ω)) P) :
    Integrable (fun ω => B.energy a Xs (n, ω)) P ∧
      (∫ ω, B.energy a Xs (n, ω) ∂P) - (B.profile a).score n =
        ∫ ω, B.residual a Xs (n, ω) ∂P := by
  obtain ⟨hf, he⟩ := B.fit_integral hiid hi hn
  have hu := (hf.const_mul (n:ℝ)).const_mul a
  simp only [B.energy_eq]
  refine ⟨(hu.add (integrable_const _)).add hr, ?_⟩
  have hw : Integrable (fun ω => a * (n * B.fit Xs (n, ω)) + B.penalty n) P :=
    hu.add (integrable_const _)
  rw [integral_add hw hr, integral_add hu (integrable_const (B.penalty n)),
    integral_const_mul, integral_const_mul, he, integral_const, probReal_univ, one_smul]
  unfold profile Profile.basin Profile.score penalty
  dsimp
  ring

/-- Wat09 mean expansion under the same second-moment assumptions
as the distributional formula. Any deterministic sequence approaching
the same positive power has the same limiting constant. -/
theorem mean_expansion_two (hiid : IsIIDSample q Xs P) (hi : Integrable B.reference q)
    (hβ : 0 < β) :
    ∃ c : ℝ, ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝 β) →
      (∀ᶠ n in atTop, Integrable (fun ω => B.energy (a n) Xs (n, ω)) P) ∧
      Tendsto (fun n => (∫ ω, B.energy (a n) Xs (n, ω) ∂P) - (B.profile (a n)).score n)
        atTop (𝓝 c) := by
  obtain ⟨A⟩ := B.has_atlas
  obtain ⟨Q, hQ, ⟨E⟩⟩ := A.L.exists_empiricalProcessLimit_chart
    (fun i => (hiid.measurePreserving i).measurable)
    (fun i => (hiid.measurePreserving i).map_eq) hiid.indep
  refine ⟨∫ z, -log (A.integralLimit β (E.Ψlim z)) ∂Q, fun a ha => ?_⟩
  have hu := add_pos hβ one_pos
  have hr : ∀ᶠ n in atTop, ∀ᵐ _ ∂P, a n ∈ Icc (β/2) (β+1) :=
    (ha.eventually (Icc_mem_nhds (half_lt_self hβ) (lt_add_one _))).mono
      fun _ h => Eventually.of_forall fun _ => h
  have ht := (A.mean_residual hiid E hβ (b := fun x => a x.1)
    (fun n => aemeasurable_const (b := a n))
    (ha.comp horizon) (half_pos hβ) hu hr).2
  have hb := (B.residual_aui (b := fun x => a x.1) hiid (half_pos hβ) hu hr).eventually_integrable
    (fun n => (B.measurable_residual hiid (a n) n).aestronglyMeasurable)
  have hh := ((eventually_gt_atTop 0).and hb).mono fun _ h => B.expected_energy_eq hiid hi h.1 h.2
  exact ⟨hh.mono fun _ h => h.1, ht.congr' (hh.mono fun _ h => h.2.symm)⟩

variable [Fintype I] [Nonempty I] (D : I → Basin q)

/-- A moving prior or power can decide the ordering even at equal
population cost. Only the two reference logs need to be integrable. -/
theorem mean_odds_iff (hiid : IsIIDSample q Xs P) (i j : I)
    (hi : Integrable (D i).reference q) (hj : Integrable (D j).reference q)
    (hβ : 0 < β) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 β)) (v : ℕ → I → ℝ) :
    Tendsto (fun n => ∫ ω, log
      (posterior (energies D (a n) Xs (n, ω) + v n) i /
       posterior (energies D (a n) Xs (n, ω) + v n) j) ∂P) atTop atTop ↔
      Tendsto (fun n => (((D j).profile (a n)).score n + v n j) -
        (((D i).profile (a n)).score n + v n i)) atTop atTop := by
  obtain ⟨c, hc⟩ := (D i).mean_expansion_two hiid hi hβ
  obtain ⟨d, hd⟩ := (D j).mean_expansion_two hiid hj hβ
  have he : Tendsto (fun n => (∫ ω, log
      (posterior (energies D (a n) Xs (n, ω) + v n) i /
       posterior (energies D (a n) Xs (n, ω) + v n) j) ∂P) -
      ((((D j).profile (a n)).score n + v n j) - (((D i).profile (a n)).score n + v n i)))
      atTop (𝓝 (d - c)) := by
    refine ((hd a ha).2.sub (hc a ha).2).congr' ?_
    filter_upwards [(hc a ha).1, (hd a ha).1] with n hn hw
    simp only [log_odds, Pi.add_apply, energies]
    have h₁ : Integrable (fun ω => (D j).energy (a n) Xs (n, ω) + v n j) P :=
      hw.add (integrable_const _)
    have h₂ : Integrable (fun ω => (D i).energy (a n) Xs (n, ω) + v n i) P :=
      hn.add (integrable_const _)
    rw [integral_sub h₁ h₂,
      integral_add hw (integrable_const _), integral_add hn (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  exact ⟨fun h => (h.atTop_add he.neg).congr fun _ => by ring,
    fun h => (h.atTop_add he).congr fun _ => by ring⟩

omit [Fintype I] [Nonempty I] in
private theorem residuals [Finite I] (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u) :
    ∃ Y : ℕ → Ω → ℝ, UniformIntegrable Y 1 P ∧ (∀ n ω, 0 ≤ Y n ω) ∧
      ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ a ∈ Icc l u, ∀ i,
        |(D i).residual a Xs (n, ω)| ≤ Y n ω := by
  let := Fintype.ofFinite I
  choose R hR hp hr using fun i => (D i).uniform_residual_bound hiid hl hu
  refine ⟨_, Uniform.sum Finset.univ hR, fun n ω => Finset.sum_nonneg fun i _ => hp i n ω, ?_⟩
  filter_upwards [eventually_all.mpr hr] with n hn
  filter_upwards [ae_all_iff.mpr hn] with ω hw a ha i
  exact (hw i a ha).trans (Finset.single_le_sum
    (f := fun j => R j n ω) (fun j _ => hp j n ω) (Finset.mem_univ i))

omit [IsProbabilityMeasure q] in
private theorem total_bound (F G : I → ℝ) {r : ℝ} (h : ∀ i, |F i - G i| ≤ r) :
    |totalEnergy F - Finset.univ.inf' Finset.univ_nonempty G| ≤
      |log (Fintype.card I)| + r := by
  obtain ⟨i, hi⟩ := exists_leader F
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty G
  have h₀ := Finset.inf'_le G (Finset.mem_univ i)
  have h₁ := hi.bound
  have h₂ := totalEnergy_le F j
  have h₃ := le_abs_self (log (Fintype.card I : ℝ))
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (h i)).1, (abs_le.mp (h j)).2, abs_nonneg
    (log (Fintype.card I : ℝ))]

/-- A common uniformly integrable error for the free energy of
**every** positively reweighted family. Charges v and a bounded
perturbation w may be selected after seeing the sample. -/
theorem total_envelope (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u) (M : ℝ) :
    ∃ Y : ℕ → Ω → ℝ, UniformIntegrable Y 1 P ∧ (∀ n ω, 0 ≤ Y n ω) ∧
      ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ a ∈ Icc l u, ∀ v w : I → ℝ, (∀ i, |w i| ≤ M) →
        |totalEnergy (energies D a Xs (n, ω) + v + w) -
          Finset.univ.inf' Finset.univ_nonempty (empiricalScores D a Xs (n, ω) + v)| ≤ Y n ω := by
  obtain ⟨R, hR, hp, hr⟩ := residuals D hiid hl hu
  let c := |log (Fintype.card I : ℝ)| + |M|
  refine ⟨fun n ω => c + R n ω, Uniform.add
    (uniformIntegrable_const le_rfl (by simp) (memLp_const c)) hR,
    fun n ω => add_nonneg (by unfold c; positivity) (hp n ω), ?_⟩
  filter_upwards [hr] with n hn
  filter_upwards [hn] with ω hw a ha v w h
  rw [show c + R n ω = |log (Fintype.card I : ℝ)| + (R n ω + |M|) by unfold c; ring]
  apply total_bound
  intro i
  simp only [Pi.add_apply, energies, empiricalScores, energy_eq]
  convert (abs_add_le ((D i).residual a Xs (n, ω)) (w i)).trans
    (add_le_add (hw a ha i) ((h i).trans (le_abs_self M))) using 2
  ring

namespace TiltProfile
open Rati.Learning

variable (v : TiltProfile I)

/-- The nonlinear selection of the winner does not lose uniform
integrability once the minimum empirical benchmark is subtracted. -/
theorem correction_envelope (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u)
    (hr : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, b (n, ω) ∈ Icc l u) :
    ∃ Y : ℕ → Ω → ℝ, UniformIntegrable Y 1 P ∧
      ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |(v.result D b Xs n ω).2| ≤ Y n ω := by
  obtain ⟨Y, hY, -, hy⟩ := total_envelope D hiid hl hu (∑ i, |v.mass i|)
  refine ⟨Y, hY, ?_⟩
  filter_upwards [hr, hy] with n hn hh
  filter_upwards [hn, hh] with ω hw h
  have hv (i) : |(-v.mass) i| ≤ ∑ j, |v.mass j| := by
    rw [Pi.neg_apply, abs_neg]
    exact Finset.single_le_sum (f := fun j => |v.mass j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  let x := (n, ω)
  have hc : v.costs D b Xs x = energies D (b x) Xs x + -v.bonus n (b x) + -v.mass := by
    ext i
    simp only [costs, x, energies, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]
  have hb : v.benchmark D b Xs x = empiricalScores D (b x) Xs x + -v.bonus n (b x) := by
    ext i
    simp only [benchmark, x, empiricalScores, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]
  change |totalEnergy (v.costs D b Xs x) -
    Finset.univ.inf' Finset.univ_nonempty (v.benchmark D b Xs x)| ≤ _
  rw [hc, hb]
  exact h _ hw _ _ hv

/-- A continuous statistic may depend jointly on the selected weights
and the order-one term and grow linearly in that term. The limiting
law need not have independent coordinates. -/
theorem averages (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u)
    (hr : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, b (n, ω) ∈ Icc l u)
    {Z : Ω' → (I → ℝ) × ℝ}
    (h : TendstoInDistribution (v.result D b Xs) atTop Z (fun _ => P) Q)
    {g : (I → ℝ) × ℝ → ℝ} (hg : Continuous g)
    {K : ℝ} (hk : 0 ≤ K)
    (hG : ∀ (p : ProbDist I ℝ) (r : ℝ), |g (p.prob, r)| ≤ K * (1 + |r|)) :
    Integrable (g ∘ Z) Q ∧
      (∀ᶠ n in atTop, Integrable (fun ω => g (v.result D b Xs n ω)) P) ∧
      Tendsto (fun n => ∫ ω, g (v.result D b Xs n ω) ∂P) atTop (𝓝 (∫ z, g (Z z) ∂Q)) := by
  obtain ⟨Y, hY, hy⟩ := v.correction_envelope D hiid hl hu hr
  have h₁ : UniformIntegrable (fun _ : ℕ => fun _ => (1:ℝ)) 1 P :=
    uniformIntegrable_const le_rfl (by simp) (memLp_const _)
  have h₂ : AsympUnifIntegrable P (fun n ω => g (v.result D b Xs n ω)) := by
    refine (Uniform.asymptotic (Uniform.mul (Uniform.add h₁ hY) K)).of_abs_le ?_
    filter_upwards [hy] with n hn
    filter_upwards [hn] with ω hw
    exact (hG (posterior _) _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hw _) hk)
  have ht := h.continuous_comp hg
  exact ⟨h₂.integrable_limit ht,
    h₂.eventually_integrable (fun n => (ht.forall_aemeasurable n).aestronglyMeasurable),
    h₂.tendsto_integral ht⟩

end TiltProfile

open Rati.Learning

/-- The same resolved Gaussian field gives both the weak law and all
continuous observables of at most linear growth in the centered free
energy, simultaneously for every profile of prior tilts. This covers
mean posterior decisions and the mean global correction, including
their mixed moments with bounded continuous weight statistics. -/
theorem full_means (a : I) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hβ : 0 < β) (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hb : Tendsto b (inProbability P) (𝓝 β)) (hl : 0 < l) (hu : 0 < u)
    (hr : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, b (n, ω) ∈ Icc l u) (A : ∀ i, (D i).Atlas) :
    let R := responses D (fun i => (D i).contrast (D a)) (fun _ => b) A hiid
      (fun i => (D i).measurable_reference.sub (D a).measurable_reference)
      h₂ (fun _ => hβ) (fun _ => hm) (fun _ => hb)
    let F := fun k => (R k).block
    ∃ (Q : Measure C(LocalField.Domain F, ℝ)) (_ : IsProbabilityMeasure Q)
      (E : EmpiricalProcessLimit q (LocalField.observations F) Xs P Q),
      let Z := Response.evaluate R ∘ E.Ψlim
      ∀ v : TiltProfile I,
        TendstoInDistribution (v.result D b Xs) atTop (v.law D β ∘ Z) (fun _ => P) Q ∧
        ∀ g : (I → ℝ) × ℝ → ℝ, Continuous g → ∀ K ≥ (0:ℝ),
          (∀ (p : ProbDist I ℝ) (r : ℝ), |g (p.prob, r)| ≤ K * (1 + |r|)) →
          Integrable (fun z => g (v.law D β (Z z))) Q ∧
          (∀ᶠ n in atTop, Integrable (fun ω => g (v.result D b Xs n ω)) P) ∧
          Tendsto (fun n => ∫ ω, g (v.result D b Xs n ω) ∂P) atTop
            (𝓝 (∫ z, g (v.law D β (Z z)) ∂Q)) := by
  obtain ⟨Q, hQ, E, -, h⟩ := full_limit D a hiid hint h₂ hβ hm hb A
  exact ⟨Q, hQ, E, fun v => ⟨h v, fun _ hg _ hk hG =>
    v.averages D hiid hl hu hr (h v) hg hk hG⟩⟩

/-! ## The square-root gain in mean free energy -/

private theorem abs_ui {Y : ℕ → Ω → ℝ} (h : UniformIntegrable Y 2 P) :
    UniformIntegrable (fun n ω => |Y n ω|) 1 P := by
  have hh {n} (s : Set Ω) :
      eLpNorm (fun ω => |Y n ω|) 1 (P.restrict s) ≤ eLpNorm (Y n) 2 (P.restrict s) := by
    simp_rw [← Real.norm_eq_abs]
    rw [eLpNorm_norm _ (h.aestronglyMeasurable n).restrict]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
      (h.aestronglyMeasurable n).restrict).trans (mul_le_of_le_one_right zero_le ?_)
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_le_one (prob_le_one (μ := P)) (by norm_num)
  refine ⟨unifIntegrable_iff.mpr ?_, lt_of_le_of_lt (iSup_mono fun n => ?_)
    h.iSup_eLpNorm_lt⟩
  · intro ε hε
    obtain ⟨δ, hδ, hd⟩ := unifIntegrable_iff.mp h.unifIntegrable ε hε
    exact ⟨δ, hδ, fun n s hs => (hh s).trans (hd n s hs)⟩
  · simpa only [Measure.restrict_univ] using hh (n := n) univ

variable (a : I)

private theorem gain_error (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (hβ : 0 < β)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    AsympUnifIntegrable P (improvement D a β Xs) := by
  let f i := Response.statistic q Xs ((D i).contrast (D a))
  have hu (i) : UniformIntegrable (fun n ω => |f i n ω|) 1 P :=
    abs_ui (Uniform.statistic_ui hiid
      ((D i).measurable_reference.sub (D a).measurable_reference) (h₂ i))
  obtain ⟨Y, hY, hp, hy⟩ := total_envelope D hiid hβ hβ 0
  have hc : UniformIntegrable (fun _ : ℕ => fun _ => (1 : ℝ)) 1 P :=
    uniformIntegrable_const le_rfl (by simp) (memLp_const _)
  refine (Uniform.asymptotic (Uniform.add (Uniform.add hc hY)
    (Uniform.sum Finset.univ hu))).of_abs_le ?_
  have ht := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hβ
  have h₁ (i) : ∀ᶠ n : ℕ in atTop, |(D i).penalty n| ≤ β * √n := by
    filter_upwards [((D i).penalty_div_sqrt.abs).eventually_le_const (by simpa using hβ),
      eventually_gt_atTop 0] with n hn (hn' : 0 < n)
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_iff₀ (by positivity)] at hn
    exact hn
  filter_upwards [eventually_all.mpr h₁, ht.eventually_ge_atTop 1, hy]
    with n hn hn' hw
  filter_upwards [hw] with ω hw
  let G := empiricalScores D β Xs (n, ω)
  let m := Finset.univ.inf' Finset.univ_nonempty G
  let z := totalEnergy (energies D β Xs (n, ω))
  have hd : |z - m| ≤ Y n ω := by
    simpa only [add_zero] using hw β ⟨le_rfl, le_rfl⟩ 0 0 (by simp)
  have hf (i) : β * (n * (D a).fit Xs (n, ω)) - G i ≤
      β * √n * (1 + ∑ j, |f j n ω|) := by
    have hu := Finset.single_le_sum (f := fun j => |f j n ω|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have he := TiltProfile.scale_stat D a hint Xs n ω i
    change √n * f i n ω = _ at he
    unfold G empiricalScores
    dsimp only
    have hpos : 0 < β * √n := zero_lt_one.trans_le hn'
    linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) hpos.le,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ.le (Nat.cast_nonneg n))
        (sub_nonpos.mpr (ha i)), congrArg (β * ·) he, (abs_le.mp (hn i)).1]
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty G
  have htop := hf i
  rw [← hi] at htop
  have hlo : m ≤ β * (n * (D a).fit Xs (n, ω)) + (D a).penalty n :=
    Finset.inf'_le G (Finset.mem_univ a)
  change |(β * (n * (D a).fit Xs (n, ω)) - z) / (β * √n)| ≤
    1 + Y n ω + ∑ i, |f i n ω|
  have hpos : 0 < β * √n := zero_lt_one.trans_le hn'
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
  change 1 ≤ β * √n at hn'
  have hh := mul_le_mul_of_nonneg_right hn' (hp n ω)
  change _ - m ≤ _ at htop
  constructor <;> linarith only [htop, hlo, (abs_le.mp hd).1, (abs_le.mp hd).2,
    (abs_le.mp (hn a)).2, hh, mul_nonneg hpos.le (Finset.sum_nonneg
      (s := Finset.univ) fun i _ => abs_nonneg (f i n ω))]

variable {D a} {Z : Ω' → I → ℝ}

/-- The expected maximum of the Gaussian contrasts amongst the
optimal references. -/
def gain (D : I → Basin q) (a : I) (Z : Ω' → I → ℝ) (Q : Measure Ω') :=
  ∫ ω, (tied D a).sup' ⟨a, tied_self D a⟩ (Z ω) ∂Q

/-- Mean free energy over the union of basins through the
square-root scale, for the actual empirical learning problem. -/
theorem Joint.mean_total (h : Joint D a β Xs P Z Q) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (hβ : 0 < β)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    (∀ᶠ n in atTop, Integrable (fun ω => totalEnergy (energies D β Xs (n, ω))) P) ∧
    Tendsto (fun n : ℕ => (β * (n * (D a).loss) -
      ∫ ω, totalEnergy (energies D β Xs (n, ω)) ∂P) / (β * √n)) atTop (𝓝 (gain D a Z Q)) := by
  have ht := h.total_limit hβ hiid hint (fun i => (D i).residual_tight hβ hiid) ha
  have hu := gain_error D a hiid hint hβ ha h₂
  have he : ∀ᶠ n : ℕ in atTop, Integrable (fun ω => totalEnergy (energies D β Xs (n, ω))) P ∧
      (∫ ω, improvement D a β Xs n ω ∂P) =
      (β * (n * (D a).loss) - ∫ ω, totalEnergy (energies D β Xs (n, ω)) ∂P) / (β * √n) := by
    filter_upwards [eventually_gt_atTop 0, hu.eventually_integrable
      (fun n => (ht.forall_aemeasurable n).aestronglyMeasurable)] with n hn hw
    obtain ⟨hf, he⟩ := (D a).fit_integral hiid (hint a) hn
    have hh := (hf.const_mul (n:ℝ)).const_mul β
    have hz : Integrable (fun ω => totalEnergy (energies D β Xs (n, ω))) P := by
      refine (hh.sub (hw.mul_const (β * √n))).congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.sub_apply, improvement, div_mul_cancel₀ _ (by positivity : β * √n ≠ 0),
        sub_sub_cancel]
    refine ⟨hz, ?_⟩
    unfold improvement
    rw [integral_div, integral_sub hh hz, integral_const_mul, integral_const_mul, he]
  exact ⟨he.mono fun _ h => h.1, (hu.tendsto_integral ht).congr' (he.mono fun _ h => h.2)⟩

omit [IsProbabilityMeasure q] [Nonempty I] in
/-- The correction at order √n is strictly positive exactly when two
of the optimal reference distributions differ on a set of positive
observation probability. Tied RLCTs are not required. -/
theorem Joint.gain_pos_iff (h : Joint D a β Xs P Z Q) :
    0 < gain D a Z Q ↔ ∃ i, (D i).loss = (D a).loss ∧
      ¬ (D i).reference =ᵐ[q] (D a).reference := by
  let m ω := (tied D a).sup' ⟨a, tied_self D a⟩ (Z ω)
  have hm (i) := Gaussian.memLp_coordinate h.isGaussian h.limit.aemeasurable_limit i
  have hi (i) := (hm i).integrable (by norm_num)
  have h₀ (i) (he : (D i).reference =ᵐ[q] (D a).reference) : ∀ᵐ ω ∂Q, Z ω i = 0 := by
    have hz : (D i).contrast (D a) =ᵐ[q] 0 := he.mono fun _ hx => sub_eq_zero.mpr hx
    have hc := h.covariance i i
    rw [covariance_self (hm i).aemeasurable,
      covariance_self (X := (D i).contrast (D a))
      ((D i).measurable_reference.sub (D a).measurable_reference).aemeasurable,
      variance_congr hz, variance_zero] at hc
    simpa only [h.centered] using ae_eq_integral_of_variance_eq_zero (hm i) hc
  constructor
  · intro hu
    by_contra! hh
    have ha : ∀ᵐ ω ∂Q, m ω = 0 := by
      filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi : i ∈ tied D a =>
        h₀ i (hh i ((mem_tied D a i).mp hi))] with ω hw
      obtain ⟨i, hmem, hx⟩ := (tied D a).exists_mem_eq_sup' ⟨a, tied_self D a⟩ (Z ω)
      exact hx.trans (hw i hmem)
    apply hu.ne
    change 0 = ∫ ω, m ω ∂Q
    rw [integral_congr_ae (g := fun _ => 0) ha, integral_zero]
  rintro ⟨i, ht, hd⟩
  have hm' : Integrable m Q := by
    have hc : Continuous (fun z : I → ℝ => (tied D a).sup' ⟨a, tied_self D a⟩ z) :=
      Continuous.finset_sup'_apply _ fun j _ => continuous_apply _
    refine (integrable_finsetSum Finset.univ (fun j _ => (hi j).abs)).mono'
      (hc.measurable.comp_aemeasurable h.limit.aemeasurable_limit).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨j, _, hx⟩ := (tied D a).exists_mem_eq_sup' ⟨a, tied_self D a⟩ (Z ω)
    rw [Real.norm_eq_abs, show m ω = Z ω j from hx]
    exact Finset.single_le_sum (f := fun k => |Z ω k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  have hnn (j) (hj : j ∈ tied D a) : 0 ≤ᵐ[Q] fun ω => m ω - Z ω j :=
    Eventually.of_forall fun _ => sub_nonneg.mpr (Finset.le_sup' _ hj)
  have hge : 0 ≤ gain D a Z Q := by
    have hh := integral_nonneg_of_ae (hnn a (tied_self D a))
    rw [integral_sub hm' (hi a), h.centered, sub_zero] at hh
    exact hh
  refine lt_of_le_of_ne hge fun he => ?_
  have hb (j) (hj : j ∈ tied D a) : ∀ᵐ ω ∂Q, m ω = Z ω j := by
    refine ((integral_eq_zero_iff_of_nonneg_ae (hnn j hj) (hm'.sub (hi j))).mp
      ?_).mono fun _ hw => sub_eq_zero.mp hw
    rw [integral_sub hm' (hi j), h.centered, sub_zero]
    exact he.symm
  have hne : ∀ᵐ ω ∂Q, Z ω i ≠ Z ω a := by
    rw [ae_iff]
    simpa using h.no_ties i a ht hd
  obtain ⟨ω, hi', ha', hn⟩ :=
    ((hb i ((mem_tied D a i).mpr ht)).and ((hb a (tied_self D a)).and hne)).exists
  exact hn (hi'.symm.trans ha')

end Rati.SLT.Phase.Basin
