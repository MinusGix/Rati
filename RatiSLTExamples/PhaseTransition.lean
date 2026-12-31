/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Passage
import RatiSLT.Phase.Decisions
import RatiSLTExamples.NormalCrossing

/-!
# From a singular analytic model to a posterior phase transition

The number of factors, power and prior vanishing order can all vary.
This optional target imports resolution. The model, its data stream,
and the proofs of the SLT hypotheses are in `NormalCrossing`.
-/

noncomputable section

namespace Rati.SLT.NormalCrossing

open Phase Signal Filter MeasureTheory Real Set SingularLearningTheory Topology
open scoped ENNReal

namespace Shape

variable (s : Shape) {β c : ℝ}

/-- Each component with nonnegative loss offset is a normalized
statistical model. The zero-offset model realizes the data. All positive
offsets give genuinely misspecified models. -/
theorem statistical_model (hc : 0 ≤ c) :
    (∀ w ∈ s.model.W, (∀ x, 0 ≤ p s.model.u c w x) ∧ ∑ x, p s.model.u c w x = 1) ∧
    ((∃ w ∈ s.model.W, ∀ x, ENNReal.ofReal (p s.model.u c w x) = q {x}) ↔ c = 0) := by
  refine ⟨fun w hw => ⟨Signal.nonneg hc (s.model.geometry.bounded w hw), normalized _ _ _⟩,
    fun ⟨w, _, h⟩ => ?_, ?_⟩
  · exact le_antisymm (le_of_not_gt fun h' => misspecified h' _ _ h) hc
  · rintro rfl
    exact ⟨_, s.model.geometry.mem, realizes s.model.geometry.zero⟩

/-- **Singular free energy with explicit coefficients.** All statistical,
analytic, prior, volume and zero-set hypotheses have been discharged.
The empirical reference fit is exactly `log 2 + c`. Randomness resides
in the remainder (see `Shape.stochastic`). -/
theorem free_energy_formula (c : ℝ) (hβ : 0 < β) :
    ∃ R : ℕ → (ℕ → Bool) → ℝ, (∀ n ≥ 2, ∀ᵐ ω ∂P,
      freeEnergy (p s.model.u c) (cube s.d) s.model.φ β sample n ω =
        n * β * (log 2 + c) + s.lam * log n -
          ((s.d : ℝ) + 1) * log (log n) + R n ω) ∧
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (_ : IsProbabilityMeasure P') (Y : Ω' → ℝ),
        TendstoInDistribution R atTop Y (fun _ => P) P' := by
  obtain ⟨R, he, hY⟩ := free_energy_formula_of_exponents
    (s.model.geometry.standing c 2 le_rfl) s.model.prior (s.model.basin c).zeroSet
    (s.exponents c) hβ iid
  refine ⟨R, fun n hn => ?_, hY⟩
  filter_upwards [he n hn] with ω hω
  have hf := sample_loss s.model.geometry.zero c (show 0 < n by omega) ω
  rw [hf, Nat.cast_add, Nat.cast_ofNat,
    show (s.d : ℝ) + 2 - 1 = s.d + 1 by ring] at hω
  exact hω

/-- The posterior mean of the `2t`th power of the product coordinate
has a fractional rate for a powered signal. -/
theorem moment_rate (c : ℝ) (t : ℕ) (hβ : 0 < β) :
    HasRateInProbability P
      (temperedCost (p s.model.u c) (cube s.d) s.model.φ
        (weight (product s.d) t) β sample)
      (fun n => (n : ℝ) ^ (-(t : ℝ) / (s.k + 1 : ℝ))) :=
  (geometry s.d).tempered_moment_rate (m := s.d + 2) (volume_law s.d)
    (by norm_num) s.k s.r t c hβ

theorem waic_limit (c : ℝ) :
    Tendsto ((s.model.basin c).correctedTraining P 1 sample) atTop (𝓝 s.lam) :=
  s.model.waic c

end Shape

/-- One component per shape, with independently adjustable offsets. -/
def components {I : Type*} (s : I → Shape) (i : I) := (s i).model

section Competition

variable {I : Type*} [Fintype I] [Nonempty I] (s : I → Shape) {β : ℝ}

/-- Exact selection test for fixed offsets. Either the best fit wins,
or the learning coefficient and finally the number of crossing factors
break the tie. -/
theorem concentration_iff (hβ : 0 < β) (δ : I → ℝ) (i : I) :
    TendstoInMeasure P
      (fun n ω => posterior (Model.energies (components s) β δ (n, ω)) i) atTop (fun _ => 1) ↔
    ∀ j, j ≠ i → δ i < δ j ∨ δ i = δ j ∧
      ((s i).lam < (s j).lam ∨ (s i).lam = (s j).lam ∧ (s j).d < (s i).d) := by
  let D (k : I) := ((s k).model.basin (δ k))
  have he : Basin.Coherent D := by
    intro j k h
    have hl : δ j = δ k := by
      unfold D at h
      rwa [Model.loss, Model.loss, add_right_inj] at h
    filter_upwards [ae_first] with x hx
    obtain ⟨b, b'⟩ := x
    change b = true at hx
    subst b
    change log (p (s j).model.u (δ j) (s j).model.w₀ (true, b')) =
      log (p (s k).model.u (δ k) (s k).model.w₀ (true, b'))
    rw [Signal.reference (s j).model.geometry.zero, Signal.reference (s k).model.geometry.zero, hl]
  have hh := Basin.concentration_iff D hβ iid (fun _ => Integrable.of_finite) he i
  have hl (k) : (D k).loss = log 2 + δ k := Model.loss _ _
  have hm (k) : (D k).m = (s k).d + 2 := rfl
  simp only [hl, hm, add_lt_add_iff_left, add_right_inj, Nat.add_lt_add_iff_right] at hh
  exact hh


variable [DecidableEq I]

/-- Observe the actual posterior, with *all* parameters fixed from n onward.
The incumbent pays a loss differential d(n)/β. Any t > 0 makes the
challenger and all its competitors misspecified. -/
def futureOdds (i j : I) (β t : ℝ) (d : ℕ → ℝ) (x : ℕ × (ℕ → Bool)) (k : ℕ) :=
  let E := Model.energies (components s) β
    (fun a => charge j (d x.1 / β) a + t) (x.1+k, x.2)
  log (posterior E j / posterior E i)

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem common_reference (i j : I) :
    ((s i).model.basin 0).reference =ᵐ[q] ((s j).model.basin 0).reference := by
  filter_upwards [ae_first] with x hx
  obtain ⟨b, z⟩ := x
  change b = true at hx
  subst b
  change log (p (s i).model.u 0 (s i).model.w₀ (true, z)) =
    log (p (s j).model.u 0 (s j).model.w₀ (true, z))
  rw [Signal.reference (s i).model.geometry.zero, Signal.reference (s j).model.geometry.zero]

theorem futureOdds_eq {i j : I} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → ∀ β > (0:ℝ), ∀ (t : ℝ) (d : ℕ → ℝ),
      futureOdds s i j β t d (n, ω) =
        ((s i).model.basin 0).sweepPath ((s j).model.basin 0) β sample d (n, ω) := by
  have hh (a : I) : ∀ᵐ ω ∂P, ∀ m : ℕ, 0 < m → ∀ β c,
      ((s a).model.basin c).energy β sample (m, ω) =
        ((s a).model.basin 0).energy β sample (m, ω) + m * β * c :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun hm => (s a).model.shift m hm
  filter_upwards [hh i, hh j] with ω hi hj n hn β hp t d
  funext k
  have hm := hn.trans_le (Nat.le_add_right n k)
  simp only [futureOdds, log_odds, Model.energies, components, charge,
    ite_eq_right hij, ite_true, Basin.sweepPath, Basin.streamOdds]
  rw [hi _ hm, hj _ hm]
  field_simp
  ring

/-- A fixed-model crossing with both a first and a permanent date,
for arbitrary competing normal crossings. This includes equal
learning coefficients with a strict multiplicity advantage. -/
theorem sample_size_passage {i j : I} (hij : i ≠ j)
    (hc : (s i).lam < (s j).lam ∨ (s i).lam = (s j).lam ∧ (s j).d < (s i).d) :
    let B := (s i).model.basin 0
    let C := (s j).model.basin 0
    ∃ d H, B.Sweep C d H ∧ ∀ β > (0 : ℝ), ∀ (R : ℝ), ∀ ε > (0 : ℝ),
      ∀ᶠ x in inProbability P, 0 < d x.1 ∧ ∀ t ≥ (0 : ℝ), ∀ r ∈ Icc (-R) R,
        let f := futureOdds s i j β t d x
        Basin.Passage.Bracket r f (H x.1) ∧
        ∀ k ∈ Icc (Basin.Passage.first r f) (Basin.Passage.permanent r f),
          |k * d x.1 - B.remainingGap C β sample d x - r| < ε := by
  intro B C
  have ha : B.lam < C.lam ∨ B.lam = C.lam ∧ C.m < B.m := by
    change (s i).lam < (s j).lam ∨ (s i).lam = (s j).lam ∧ (s j).d + 2 < (s i).d + 2
    simpa using hc
  obtain ⟨d, H, hs⟩ := (Basin.Sweep.exists_iff B C).mpr ha
  refine ⟨d, H, hs, fun β hp R ε hε => ?_⟩
  have he : ∀ᶠ x in inProbability P, ∀ t, futureOdds s i j β t d x =
      B.sweepPath C β sample d x := by
    refine eventually_of_ae ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [futureOdds_eq s hij] with ω hw t
    exact hw n hn β hp t d
  filter_upwards [hs.passage iid (common_reference s i j) hp le_rfl R hε,
    horizon.eventually hs.positive, he] with x h hd he
  refine ⟨hd, fun t _ r hr => ?_⟩
  rw [he t]
  exact h β ⟨le_rfl, le_rfl⟩ r hr

end Competition

/-! ## A strict, entirely singular separation

The default (false) component has a squared product as its signal. The
target (true) component has the product itself. Their learning coefficients
are 1/4 and 1/2. Their dimensions vary independently, so either side of
the multiplicity boundary and full coexistence can be witnessed.
-/

def models (d e : ℕ) (b : Bool) : Model :=
  if b then (Shape.mk e 0 0).model else (Shape.mk d 1 0).model

variable (d e : ℕ)

theorem base_lam : (models d e false).lam = 1 / 4 := by
  change (1 / 2 + ((0 : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) + 1) = 1 / 4
  norm_num

theorem target_lam : (models d e true).lam = 1 / 2 := by
  change (1 / 2 + ((0 : ℕ) : ℝ)) / (((0 : ℕ) : ℝ) + 1) = 1 / 2
  norm_num

theorem base_m : (models d e false).m = d + 2 := rfl

theorem target_m : (models d e true).m = e + 2 := rfl

def twoBasins : Family Bool where
  models := models d e
  base := false
  scale _ := 1
  positive _ := one_pos
  first k hk := by
    cases k
    · exact (hk rfl).elim
    exact .inl (by rw [base_lam, target_lam]; norm_num)

theorem threshold : (twoBasins d e).threshold true = 1 / 4 := by
  change ((models d e true).lam - (models d e false).lam) / 1 = 1 / 4
  rw [base_lam, target_lam]
  norm_num

/-- The loss gap at the deterministic score crossing. The first
correction to the `log n` term has either sign. -/
def gap (β ρ : ℝ) (n : ℕ) :=
  ρ * (1 / 4 * log n + ((d : ℝ) - e) * log (log n)) / (n * β)

theorem window_eq (β ρ : ℝ) :
    window (Model.profiles (models d e) β) β ρ false true = gap d e β ρ := by
  funext n
  simp only [window, Model.profiles, Profile.score, Profile.basin, base_lam, target_lam,
    base_m, target_m, gap, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- The baseline has offset `c + t` and the target has offset `t`.
For `t > 0` neither of the two models can realize the data law. -/
def offsets (c t : ℝ) (b : Bool) := charge true c b + t

theorem both_misspecified {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (b : Bool) (w : Fin (models d e b).d → ℝ) :
    ¬ ∀ x, ENNReal.ofReal (p (models d e b).u (offsets c t b) w x) = q {x} :=
  misspecified (add_pos_of_nonneg_of_pos (charge_nonneg _ hc b) ht) _ _

/-- **Fixed-model sample-size switch.** The posterior first favors
the worse fit, then the better fit, on the same sequence of data.
All common nonnegative offsets work on the same high-probability event.
Choosing any strictly positive one gives a non-realizable transition. -/
theorem sample_size_switch {β ρ η ε : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < gap d e β ρ n ∧
      ∀ c ∈ Ioc 0 (gap d e β ρ n), ∀ᶠ m in atTop, n < m ∧
        P.real {ω | ¬ (∀ t ≥ 0,
          1 - η < posterior (Model.energies (models d e) β (offsets c t) (n, ω)) false ∧
          1 - η < posterior (Model.energies (models d e) β (offsets c t) (m, ω)) true)} ≤ ε := by
  have h := Model.sample_size_switch (models d e) (i := false) (j := true) hβ
    (twoBasins d e).first Bool.false_ne_true hρ hρ' hη hε
  rw [window_eq] at h
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
  refine ⟨hn.1, fun c hc => ?_⟩
  filter_upwards [hn.2 c hc] with m hm
  refine ⟨hm.1, le_trans ?_ hm.2⟩
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [Model.posterior_translation (models d e) hn',
    Model.posterior_translation (models d e) (hn'.trans hm.1)] with ω hi hj
  intro hbad hok
  apply hbad
  intro t _
  unfold offsets
  rw [hi, hj]
  exact hok

/-- In units of `t = 1 / (β c)` samples the center is
`log t / 4 + (1/4 + d - e) log log t + log (1/4) / 4`.
The two horizons lie a fixed distance either side in those units. -/
theorem sample_size_bracket {β η ε : ℝ} (hβ : 0 < β) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      let n := SampleSize.index (1 / 4) ((d : ℝ) - e) (-C) (β * c)⁻¹
      let m := SampleSize.index (1 / 4) ((d : ℝ) - e) C (β * c)⁻¹
      0 < n ∧ n < m ∧ P.real {ω | ¬ (∀ t ≥ 0,
        1 - η < posterior (Model.energies (models d e) β (offsets c t) (n, ω)) false ∧
        1 - η < posterior (Model.energies (models d e) β (offsets c t) (m, ω)) true)} ≤ ε := by
  have h := Model.sample_size_bracket (models d e) (i := false) (j := true) hβ
    (twoBasins d e).first Bool.false_ne_true hη hε
  simp only [base_lam, target_lam, base_m, target_m, Nat.cast_add,
    add_sub_add_right_eq_sub, show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] at h
  exact h

/-! ## Inverse temperature and the shared observable -/

/-- Penalize only the baseline, by `log n / n`. This is a sequence
of normalized models with changing misspecification. The same sequence
is used at every inverse temperature. -/
def curve := Model.curve (models d e) ((twoBasins d e).charges true)

theorem temperature_crossing (r : ℝ) {a b : ℝ} (ha : 0 < a) (hl : a < 1 / 4)
    (hr : 1 / 4 < b) :
    ∀ᶠ x in inProbability P, ∃ t, Crossing a b
      (fun β => log (posterior (curve d e β x) true / posterior (curve d e β x) false) - r) t :=
  (twoBasins d e).crossing (z := true) (Ne.symm Bool.false_ne_true) r ha
    (by rw [threshold]; exact ⟨hl, hr⟩)

/-- The finite-sample location converges to `1/4`. Centering on the
actual balance point reveals a width of `1 / log n`. -/
theorem logistic_transition {a b : ℝ} (ha : 0 < a) (hl : a < 1 / 4)
    (hr : 1 / 4 < b) (y : ℝ) :
    let t := TemperatureGap.root a b (oddsGap (curve d e) false true 0)
    Tendsto t (inProbability P) (𝓝 (1 / 4)) ∧
    Tendsto (fun x => posterior (curve d e (t x + y / log x.1) x) true)
      (inProbability P) (𝓝 (1 + exp (-y))⁻¹) := by
  have hc : (twoBasins d e).threshold true ∈ Ioo a b := by
    rw [threshold]
    exact ⟨hl, hr⟩
  have ht := ((twoBasins d e).temperatureGap (z := true)
    (Ne.symm Bool.false_ne_true) 0).root_tendsto
    ((twoBasins d e).advantage true) ((twoBasins d e).barrier_ratio true 0) ha hc
  rw [threshold] at ht
  have h := (twoBasins d e).logistic (z := true) (Ne.symm Bool.false_ne_true) ha hc y
  simp only [show (twoBasins d e).scale true = 1 from rfl, one_mul] at h
  exact ⟨ht, h⟩

attribute [local instance] Experiment.prob

/-- Selection at the limiting temperature itself depends on the
multiplicity. A tie of both coefficients leaves both basins alive. -/
theorem target_iff {β : ℝ} (hβ : 0 < β) :
    TendstoInMeasure P (fun n ω => posterior (curve d e β (n, ω)) true)
      atTop (fun _ => 1) ↔ 1 / 4 < β ∨ 1 / 4 = β ∧ d < e := by
  let F := twoBasins d e
  let D := F.competition hβ
  have he := (F.experiment_law hβ true).concentration_iff true
  rw [F.experiment_energy] at he
  refine he.trans ?_
  change (∀ k : Bool, k ≠ true → (D.adjusted β true true).Ahead (D.adjusted β true k)) ↔ _
  have h (g : Bool → Prop) : (∀ k : Bool, k ≠ true → g k) ↔ g false :=
    ⟨fun h => h false Bool.false_ne_true, fun h k hk => by
      cases k
      · exact h
      · exact (hk rfl).elim⟩
  rw [h, D.target, D.other β Bool.false_ne_true]
  change (F.competition hβ).switches β true ↔ _
  rw [Family.switches_iff, threshold]
  change (_ ∨ _ ∧ d + 2 < e + 2) ↔ _
  rw [Nat.add_lt_add_iff_right]

theorem coexistence {ε : ℝ} (hε : 0 < ε) (i : Bool) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, P.real
      {ω | posterior (curve d d (1 / 4) (n, ω)) i < c} ≤ ε := by
  have hb : (0 : ℝ) < 1 / 4 := by norm_num
  let F := twoBasins d d
  let D := F.competition hb
  have he : D.adjusted (1 / 4) true false = D.adjusted (1 / 4) true true := by
    rw [D.other _ Bool.false_ne_true, D.target]
    change (Profile.basin (1 / 4) (log 2) (models d d false).lam (models d d false).m).shift
      (1 / 4) ⟨0, 1, 0⟩ = Profile.basin (1 / 4) (log 2) (models d d true).lam (models d d true).m
    rw [base_lam, target_lam, base_m, target_m]
    ext <;> norm_num [Profile.shift, Profile.basin]
  have ho : Optimal (D.adjusted (1 / 4) true) i := by
    intro j
    cases i <;> cases j <;> simp only [he, Profile.not_ahead_self, not_false_eq_true]
  have hs := (F.experiment_law hb true).survives ho hε
  rw [F.experiment_energy] at hs
  exact hs

section Observables

open Rati.Condensation.CommonRecovery

variable {R Θ : Type} (S : Finset R) (l m : R → ℕ) (f : Θ → Bool) {β : ℝ}

/-- Each reader sees one posterior basin draw. Its dimensions may
differ from those of every other reader. -/
def readers (hβ : 0 < β) :=
  Competition.reports (fun r x => (twoBasins (l r) (m r)).experiment hβ (f x))

/-- A fixed penalty for the non-target, independent of the horizon. -/
def fixedReader (d e : ℕ) (hβ : 0 < β) :=
  Model.lossFamily (models d e) hβ false (twoBasins d e).first

theorem fixed_advantage (hβ : 0 < β) (c : ℝ) (n : ℕ) :
    (fixedReader d e hβ).advantage true c n =
      SampleSize.advantage (1 / 4) ((d : ℝ) - e) β c n := by
  change n * β * c - ((Model.profiles (models d e) β true).score n -
    (Model.profiles (models d e) β false).score n) = _
  simp only [Model.profiles, Profile.basin, Profile.score, target_lam, base_lam,
    target_m, base_m, Nat.cast_add, SampleSize.advantage]
  ring

private theorem reader_bracket (hS : S.Nonempty) (hβ : 0 < β)
    {v : ℝ} (hv : 0 < v) {early late : ℝ → ℕ → Prop}
    (hw : ∀ᶠ n in atTop, ∀ c : ℝ, 0 ≤ c →
      ((∃ r ∈ S, (fixedReader (l r) (m r) hβ).advantage true c n ≤ -v) → early c n) ∧
      ((∀ r ∈ S, v ≤ (fixedReader (l r) (m r) hβ).advantage true c n) → late c n)) :
    let b := S.sup' hS (fun r => (l r : ℝ) - m r)
    ∃ C > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      let n := SampleSize.index (1 / 4) b (-C) (β * c)⁻¹
      let k := SampleSize.index (1 / 4) b C (β * c)⁻¹
      0 < n ∧ n < k ∧ early c n ∧ late c k := by
  intro b
  have hlog := (tendsto_log_atTop.comp Profile.log_top).eventually_ge_atTop 0
  obtain ⟨C, hC, h⟩ := SampleSize.bracket (a := 1 / 4) (b := b)
    (.inl (by norm_num)) hβ hv (hw.and hlog)
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h] with c hc hc'
  have hc₀ : 0 < c := hc
  obtain ⟨hn, hnk, ⟨h₁, _⟩, ⟨h₂, hl⟩, hlow, hhigh⟩ := hc'
  refine ⟨hn, hnk, (h₁ c hc₀.le).1 ?_, (h₂ c hc₀.le).2 ?_⟩
  · obtain ⟨r, hr, he⟩ := S.exists_mem_eq_sup' hS (fun r => (l r : ℝ) - m r)
    change b = _ at he
    refine ⟨r, hr, ?_⟩
    rw [fixed_advantage, ← he]
    exact hlow
  · intro r hr
    rw [fixed_advantage]
    refine hhigh.trans (sub_le_sub_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ hl)) _)
    exact Finset.le_sup' (s := S) (fun r => (l r : ℝ) - m r) hr

/-- **The slowest reader controls sample-size emergence.** At every
fixed overlap tolerance strictly between zero and one, the shared
partition changes between two explicit horizons in the *same* model.
The second-order term uses the largest baseline-minus-target
multiplicity difference across the selected readers. Neither the
world space nor the ambient set of readers need be finite. -/
theorem partition_bracket (hS : S.Nonempty) (hβ : 0 < β)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let b := S.sup' hS (fun r => (l r : ℝ) - m r)
    let K := LossFamily.question (fun r => fixedReader (l r) (m r) hβ) (fun _ => true) f
    ∃ C > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      let n := SampleSize.index (1 / 4) b (-C) (β * c)⁻¹
      let k := SampleSize.index (1 / 4) b C (β * c)⁻¹
      0 < n ∧ n < k ∧
      partAt S (fun r => K c r n) t = (fun _ => univ) ∧
      partAt S (fun r => K c r k) t = (fun x => {y | f x = f y}) := by
  intro b K
  let H r := fixedReader (l r) (m r) hβ
  obtain ⟨v, hv, hw⟩ := LossFamily.question_window S H (fun _ => true) f hS
    (fun _ _ => Ne.symm Bool.false_ne_true) ht ht'
  exact reader_bracket S l m hS hβ hv
    (early := fun c n => partAt S (fun r => K c r n) t = (fun _ => univ))
    (late := fun c n => partAt S (fun r => K c r n) t = fun x => {y | f x = f y}) hw

section Value

open Rati.Values Rati.Condensation Rati.Learning

variable {A : Type} [Fintype Θ] [Fintype A] [Nonempty A]

/-- At the same two explicit horizons the common observation changes
and the lowest individual Bayes value tracks the corresponding
partition value. Both estimates hold for every prior and unit payoff. -/
theorem decision_bracket (hS : S.Nonempty) (hβ : 0 < β)
    {t η : ℝ} (ht : 0 < t) (ht' : t < 1) (hη : 0 < η) (hη' : η < 1) :
    let b := S.sup' hS (fun r => (l r : ℝ) - m r)
    let K := LossFamily.question (fun r => fixedReader (l r) (m r) hβ) (fun _ => true) f
    ∃ C > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      let n := SampleSize.index (1 / 4) b (-C) (β * c)⁻¹
      let k := SampleSize.index (1 / 4) b C (β * c)⁻¹
      0 < n ∧ n < k ∧
      (partAt S (fun r => K c r n) t = (fun _ => univ) ∧
        ∀ (μ : Law Θ) (u : Θ → A → ℝ), Channel.UnitPayoff u →
          |LossFamily.worst S hS (fun r => K c r n) μ u -
            Decision.value μ (fun _ => ()) u| ≤ η) ∧
      (partAt S (fun r => K c r k) t = (fun x => {y | f x = f y}) ∧
        ∀ (μ : Law Θ) (u : Θ → A → ℝ), Channel.UnitPayoff u →
          |LossFamily.worst S hS (fun r => K c r k) μ u - Decision.value μ f u| ≤ η) := by
  intro b K
  let H r := fixedReader (l r) (m r) hβ
  obtain ⟨v, hv, hw⟩ := LossFamily.question_values (B := A) S H (fun _ => true) f hS
    (fun _ _ => Ne.symm Bool.false_ne_true) ht ht' hη hη'
  let accurate (g : Θ → Bool) (c : ℝ) (n : ℕ) :=
    ∀ (μ : Law Θ) (u : Θ → A → ℝ), Channel.UnitPayoff u →
      |LossFamily.worst S hS (fun r => K c r n) μ u - Decision.value μ g u| ≤ η
  exact reader_bracket S l m hS hβ hv
    (early := fun c n => partAt S (fun r => K c r n) t = (fun _ => univ) ∧
      ∀ (μ : Law Θ) (u : Θ → A → ℝ), Channel.UnitPayoff u →
        |LossFamily.worst S hS (fun r => K c r n) μ u - Decision.value μ (fun _ => ()) u| ≤ η)
    (late := fun c n => partAt S (fun r => K c r n) t = (fun x => {y | f x = f y}) ∧
      accurate f c n) hw

/-- **Exactly when learning the label changes decisions.** For every
sufficiently small fixed positive gap, the guaranteed gain between the
displayed horizons can be bounded away from zero iff no single action
is optimal under both conditional beliefs. -/
theorem decision_gain_iff (hS : S.Nonempty) (hβ : 0 < β) (μ : Law Θ)
    {u : Θ → A → ℝ} (hu : Channel.UnitPayoff u) :
    let b := S.sup' hS (fun r => (l r : ℝ) - m r)
    let K := LossFamily.question (fun r => fixedReader (l r) (m r) hβ) (fun _ => true) f
    let V := fun c n => LossFamily.worst S hS (fun r => K c r n) μ u
    (∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      V c (SampleSize.index (1 / 4) b (-C) (β * c)⁻¹) + δ ≤
        V c (SampleSize.index (1 / 4) b C (β * c)⁻¹)) ↔
      ¬∃ a, ∀ e, Decision.Optimal μ f u e a := by
  intro b K V
  rw [← gain_iff μ u f]
  constructor
  · rintro ⟨δ, hd, C, _, h⟩
    obtain ⟨c, hc⟩ := h.exists
    have he (n) : Decision.value μ (fun _ => ()) u ≤ V c n ∧ V c n ≤ Decision.value μ f u :=
      LossFamily.question_sandwich S (fun r => fixedReader (l r) (m r) hβ)
        (fun _ => true) f hS c n μ u
    exact lt_of_le_of_lt (he _).1 ((lt_add_of_pos_right _ hd).trans_le (hc.trans (he _).2))
  · intro h
    let δ := min ((Decision.value μ f u - Decision.value μ (fun _ => ()) u) / 4) (1 / 2)
    have hd : 0 < δ := lt_min (div_pos (sub_pos.mpr h) (by norm_num)) (by norm_num)
    have hg : δ ≤ (Decision.value μ f u - Decision.value μ (fun _ => ()) u) / 4 :=
      min_le_left _ _
    obtain ⟨C, hC, hw⟩ := decision_bracket (A := A) S l m f hS hβ
      (t := 1/2) (by norm_num) (by norm_num) hd ((min_le_right _ _).trans_lt (by norm_num))
    refine ⟨δ, hd, C, hC, ?_⟩
    filter_upwards [hw] with c hc
    have hl := (abs_le.mp (hc.2.2.1.2 μ u hu)).2
    have hh := (abs_le.mp (hc.2.2.2.2 μ u hu)).1
    change V c (SampleSize.index (1 / 4) b (-C) (β * c)⁻¹) - _ ≤ δ at hl
    change -δ ≤ V c (SampleSize.index (1 / 4) b C (β * c)⁻¹) - _ at hh
    linarith

end Value

private theorem passes (hS : S.Nonempty) :
    Family.visible (fun r => twoBasins (l r) (m r)) S β true ↔
      1 / 4 < β ∨ 1 / 4 = β ∧ ∀ r ∈ S, l r < m r := by
  have he (r : R) :
      ((twoBasins (l r) (m r)).models (twoBasins (l r) (m r)).base).m <
        ((twoBasins (l r) (m r)).models true).m ↔ l r < m r := by
    change l r + 2 < m r + 2 ↔ _
    exact Nat.add_lt_add_iff_right
  simp only [Family.visible, threshold, he]
  obtain ⟨r, hr⟩ := hS
  by_cases h : 1 / 4 < β
  · exact iff_of_true (fun _ _ => .inl h) (.inl h)
  simp only [h, false_or]
  exact ⟨fun ht => ⟨(ht r hr).1, fun i hi => (ht i hi).2⟩,
    fun ht i hi => ⟨ht.1, ht.2 i hi⟩⟩

open scoped Classical in
/-- **An observable jumps.** Below the transition every state is
linked to every other. Above it the common part consists of the two
label fibers. At the boundary every reader must have greater target
multiplicity. This computes the partition on arbitrary state spaces. -/
theorem learnablePart_jump (hS : S.Nonempty) (hf : ∃ x, f x = false) (hβ : 0 < β) :
    learnablePart S (readers l m f hβ) = fun x =>
      if 1 / 4 < β ∨ 1 / 4 = β ∧ ∀ r ∈ S, l r < m r then {y | f x = f y} else univ := by
  let D (r : R) := twoBasins (l r) (m r)
  have he := Family.common_part S D hβ f hS (b := false) (fun _ _ => rfl) hf
  unfold readers
  rw [he]
  let o (k : Bool) := if Family.visible D S β k then k else false
  funext x
  change {y | o (f x) = o (f y)} = _
  split
  next h =>
    have ht : Family.visible D S β true := (passes S l m hS).mpr h
    have hn (k : Bool) : o k = k := by cases k <;> simp [o, ht]
    simp only [hn]
  next h =>
    have ht : ¬ Family.visible D S β true := mt (passes S l m hS).mp h
    have hn (k : Bool) : o k = false := by cases k <;> simp [o, ht]
    simp [hn]

/-- A nonconstant label is recoverable with
vanishing worst-state error by all readers at exactly these temperatures. -/
theorem learns_iff [Fintype Θ] [Nonempty Θ] (hS : S.Nonempty)
    (h₀ : ∃ x, f x = false) (h₁ : ∃ x, f x = true) (hβ : 0 < β) :
    Learns S (readers l m f hβ) f ↔
      1 / 4 < β ∨ 1 / 4 = β ∧ ∀ r ∈ S, l r < m r := by
  let D (r : R) := twoBasins (l r) (m r)
  refine (Family.learns_iff S D hβ f (fun _ _ => h₀)).trans ?_
  rw [← passes S l m hS]
  constructor
  · intro h r hr
    obtain ⟨x, hx⟩ := h₁
    have he := h r hr x (show f x ≠ false by rw [hx]; decide)
    rw [hx] at he
    exact he
  · intro h r hr x hx
    have he : f x = true := Bool.eq_true_of_not_eq_false hx
    rw [he]
    exact h r hr

open Rati.Values.Decision in
/-- One choice must work for every reader and every allowed completion
of the state's preference. Below the transition it must be a globally
valid action. At and above the transition the multiplicities decide
whether the two fibers can use separate actions. -/
theorem robust_choice_iff {A : Type} [Fintype Θ] [Nonempty Θ] [Fintype A]
    [Nonempty A] [DecidableEq A] (hS : S.Nonempty) (hf : ∃ x, f x = false)
    (hβ : 0 < β) (U : Θ → Set (A → ℝ)) :
    (∃ g, Learns S (readers l m f hβ) g ∧ ∀ x, Best U x (g x)) ↔
      (∃ a, ∀ x, Best U x a) ∨
      (1 / 4 < β ∨ 1 / 4 = β ∧ ∀ r ∈ S, l r < m r) ∧ Supports f (Best U) := by
  classical
  simp only [Rati.Condensation.CommonRecovery.learns_iff, ← supports_iff_choice]
  rw [learnablePart_jump S l m f hS hf hβ]
  by_cases h : 1 / 4 < β ∨ 1 / 4 = β ∧ ∀ r ∈ S, l r < m r
  · simp only [h, ite_true, true_and]
    have he (x y : Θ) : {e | f x = f e} = {e | f y = f e} ↔ f x = f y := by
      constructor
      · intro he
        have hm : y ∈ {e | f x = f e} := by rw [he]; exact rfl
        exact hm
      · intro he
        simp only [he]
    constructor
    · exact fun hg => .inr (hg.refine fun _ _ hxy => (he _ _).mpr hxy)
    · rintro (⟨a, ha⟩ | hg)
      · exact fun _ => ⟨a, fun y _ => ha y⟩
      · exact hg.refine fun _ _ hxy => (he _ _).mp hxy
  · simp only [h, ite_false, false_and, or_false, supports_iff_rule]
    exact ⟨fun ⟨g, hg⟩ => ⟨g univ, hg⟩, fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩⟩

end Observables

/-! ## A counterexample to selection from expected loss alone

The two basins charge opposite penalties on the observed signs.
Both reference losses are `log 2 + 3/2` and the RLCTs are unchanged.
The log odds favor the smaller RLCT in expectation but have fluctuations
of order `√n`, which dominate any fixed power of `n` in the odds.
-/

def bias (i b : Bool) : ℝ := if i = b then 1 else 2

theorem bias_pos (i b : Bool) : 0 < bias i b := by unfold bias; split <;> norm_num

def conflicting (i : Bool) : Basin q := (models d e i).biased (bias_pos i)

theorem conflicting_loss (i : Bool) :
    (conflicting d e i).loss = log 2 + 3 / 2 := by
  rw [conflicting, Model.biased_loss]
  cases i <;> norm_num [bias]

theorem conflicting_not_coherent :
    ¬ (conflicting d e false).reference =ᵐ[q] (conflicting d e true).reference := by
  exact (models d e false).biased_distinct (bias_pos false) (models d e true) (bias_pos true)
    (by intro h; have he := congrFun h true; norm_num [bias] at he)

/-- A strict separation between selection in expectation and selection
in probability for two normalized, misspecified, genuinely singular
models. A polynomial change in target odds, with arbitrary exponent
`a`, has no effect on the limiting exceedance probability. -/
theorem mean_vs_sample {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    let F := Basin.energies (conflicting d e) β sample
    let O := fun n ω => posterior (F (n, ω)) false / posterior (F (n, ω)) true
    Tendsto (fun n => ∫ ω, log (O n ω) ∂P) atTop atTop ∧
    Tendsto (fun n : ℕ => P.real {ω | (n : ℝ) ^ a < O n ω}) atTop (𝓝 (1 / 2)) ∧
    ¬ TendstoInMeasure P (fun n ω => posterior (F (n, ω)) false) atTop (fun _ => 1) := by
  let D := conflicting d e
  have hi (i) : Integrable (D i).reference q := Integrable.of_finite
  have h₄ (i) : StandingAssumptions 4 q (D i).p (D i).W (D i).w₀ :=
    (models d e i).geometry.conditional_standing (bias_pos i) 4 (by norm_num)
  have hl : (D false).loss = (D true).loss := (conflicting_loss d e false).trans
    (conflicting_loss d e true).symm
  have hn := conflicting_not_coherent d e
  refine ⟨(Basin.mean_log_odds_iff D h₄ hi hβ iid false true).mpr ?_, ?_, ?_⟩
  · rw [Basin.profile, Basin.profile, Profile.basin_ahead_iff hβ]
    refine .inr ⟨hl, .inl ?_⟩
    change (models d e false).lam < (models d e true).lam
    rw [base_lam, target_lam]
    norm_num
  · have hr : Tendsto (fun n : ℕ => log n * a / √n) atTop (𝓝 0) := by
      simpa only [div_mul_eq_mul_div, zero_mul] using log_div_sqrt.mul_const a
    have ht := Basin.odds_half D false true hβ iid (hi false) (hi true) (Signal.memLp _ _)
      hl hn (r := fun n => log n * a) hr
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n)]
  · intro h
    have hw := (Basin.selection_iff D false hβ iid hi (fun _ _ => Signal.memLp _ _)).mp h
      true (Ne.symm Bool.false_ne_true)
    exact hn ((hw.resolve_left hl.not_lt).2.1)

/-! ## A pairwise winner in expectation that disappears in the field

Add a third normal crossing with a cubic product signal. Its reference
is the midpoint of the other two on the observed log scale. The three
RLCTs in increasing order are `1/6`, `1/4`, `1/2`.
-/

def middle (d : ℕ) : Basin q :=
  (Shape.mk d 2 0).model.biased (δ := fun _ => 3 / 2) (fun _ => by norm_num)

def triple : Option Bool → Basin q
  | none => middle d
  | some b => conflicting d e b

theorem middle_loss :
    (middle d).loss = log 2 + 3 / 2 := by
  rw [middle, Model.biased_loss]
  ring

theorem middle_rival (b : Bool) : some b ∈ Basin.rivals (triple d e) none := by
  apply (Basin.mem_rivals _ _).mpr
  refine ⟨(conflicting_loss d e b).trans (middle_loss d).symm, ?_⟩
  change ¬ (middle d).reference =ᵐ[q] (conflicting d e b).reference
  unfold middle conflicting
  apply Model.biased_distinct
  intro h
  have := congrFun h b
  norm_num [bias] at this

theorem middle_not_vertex : ¬ Basin.Vertex (triple d e) none := by
  refine Basin.not_vertex_of_segment (middle_rival d e false) (middle_rival d e true)
    (t := 1 / 2) (by constructor <;> norm_num) ?_
  filter_upwards [ae_first] with x hx
  obtain ⟨a, b⟩ := x
  change a = true at hx
  subst a
  simp only [triple, middle, conflicting, Model.biased_reference]
  cases b <;> norm_num [bias] <;> ring

/-- Three genuine singularities with identical optimal loss. Every
pairwise *expected* log odds comparison favors the cubic signal, and
it wins against either rival with limiting probability `1/2`. Yet its
posterior mass in the joint experiment vanishes in probability. -/
theorem midpoint_vanishes {β : ℝ} (hβ : 0 < β) :
    let F := Basin.energies (triple d e) β sample
    let O := fun b n ω => posterior (F (n, ω)) none / posterior (F (n, ω)) (some b)
    (∀ b, Tendsto (fun n => ∫ ω, log (O b n ω) ∂P) atTop atTop ∧
      Tendsto (fun n => P.real {ω | 1 < O b n ω}) atTop (𝓝 (1 / 2))) ∧
    TendstoInMeasure P (fun n ω => posterior (F (n, ω)) none) atTop (fun _ => 0) := by
  let D := triple d e
  have hi (i) : Integrable (D i).reference q := Integrable.of_finite
  have h₄ (i) : StandingAssumptions 4 q (D i).p (D i).W (D i).w₀ := by
    cases i with
    | none =>
      exact (Shape.mk d 2 0).model.geometry.conditional_standing
        (δ := fun _ => 3 / 2) (fun _ => by norm_num) 4 (by norm_num)
    | some b => exact (models d e b).geometry.conditional_standing (bias_pos b) 4 (by norm_num)
  refine ⟨fun b => ?_, (Basin.vanishes_iff D none hβ iid hi
    (fun _ => Signal.memLp _ _) none).mpr fun h => middle_not_vertex d e h.2⟩
  obtain ⟨hl, hn⟩ := (Basin.mem_rivals _ _).mp (middle_rival d e b)
  refine ⟨(Basin.mean_log_odds_iff D h₄ hi hβ iid none (some b)).mpr ?_, ?_⟩
  · rw [Basin.profile, Basin.profile, Profile.basin_ahead_iff hβ]
    refine .inr ⟨hl.symm, .inl ?_⟩
    change (Shape.mk d 2 0).lam < (models d e b).lam
    cases b <;> norm_num [Shape.lam, base_lam, target_lam]
  · simpa only [Real.exp_zero] using Basin.odds_half D none (some b) hβ iid (hi _)
      (hi _) (Signal.memLp _ _) hl.symm hn (r := fun _ => 0) (by simp)

end Rati.SLT.NormalCrossing
