/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Risk
import RatiSLT.Phase.Stages
import RatiSLTExamples.PhaseTransition
import RatiSLTExamples.ValueBias

/-!
# Decisions under singular value-bias confounding

The same value coordinate can have a polynomial, inverse-logarithmic
or constant second-moment scale. Every monomial moment has an exact
contraction test. A mixture of two misspecified references can have
vanishing squared risk and no common deterministic two-sided rate.
For any finite list of target values a family of fixed misspecified
models traces the list along a single stream, with risk spikes at the
crossings of unequal values.
-/

noncomputable section

namespace Rati.SLT.NormalCrossing

open Phase Signal Filter MeasureTheory Real Set SingularLearningTheory Topology

namespace Monomial

variable {d : ℕ} (k r t : Fin (d + 2) → ℕ) (c : ℝ) {β : ℝ}

/-- Full empirical moment spectrum. Each prior order and each observed
power can vary independently across coordinates. -/
theorem moment_rate (hβ : 0 < β) :
    HasRateInProbability P
      (temperedCost (p (signal k) c) (cube d) (density r) (density t) β sample)
      (powerLog (lam k r - lam k (t + r))
        (((critical k (t + r)).card : ℝ) - (critical k r).card)) := by
  let B := (model k r).basin c
  let T := tilt k r t c
  exact temperedCost_rate (g := density t) (φ := density r)
    B.standing B.prior T.prior B.zeroSet T.zeroSet B.exponents T.exponents hβ iid

/-- Exact consistency criterion. A noncritical value coordinate can stay
uncertain even though the optimal prediction is being learned. -/
theorem moment_zero_iff (hβ : 0 < β) :
    TendstoInMeasure P
      (temperedCost (p (signal k) c) (cube d) (density r) (density t) β sample)
      atTop (fun _ => 0) ↔ ∃ i ∈ critical k r, 0 < t i := by
  have hn (a b : ℝ) : ∀ᶠ n in atTop, 0 ≤ powerLog a b n :=
    (powerLog_eq a b).mono fun _ he => he.symm ▸ (exp_pos _).le
  rw [(moment_rate k r t c hβ).tendstoInMeasure_zero_iff (hn _ _), powerLog_zero_iff,
    ← strict_iff]
  simp [sub_eq_zero]

/-- When at least one leading coordinate remains untouched, each one
touched by the cost removes exactly one factor of log n. -/
theorem partial_rate (S : Finset (Fin (d + 2))) {a : ℕ} (ha : 0 < a)
    (h : ¬ critical k r ⊆ S) (hβ : 0 < β) :
    HasRateInProbability P
      (temperedCost (p (signal k) c) (cube d) (density r)
        (fun w => ((∏ i ∈ S, w i) ^ 2) ^ a) β sample)
      (fun n => log n ^ (-((S ∩ critical k r).card : ℝ))) := by
  obtain ⟨hl, hm⟩ := partial_cost k r S ha h
  have he : (((critical k (onSet S a + r)).card : ℝ) - (critical k r).card) =
      -((S ∩ critical k r).card : ℝ) := by
    rw [hm, Finset.card_sdiff, Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)]
    ring
  have ht := moment_rate k r (onSet S a) c hβ
  rw [hl, he, sub_self, show density (onSet S a) = _ from funext (onSet_density S a)] at ht
  unfold powerLog at ht
  simpa only [Real.rpow_zero, one_mul] using ht

/-- Squared error of the zero decision for a value coordinate. Under
the symmetry in `squared_risk` this is the minimum posterior risk. -/
def variance (i : Fin (d + 2)) (β : ℝ) :=
  temperedCost (p (signal k) c) (cube d) (density r) (fun w => w i ^ 2) β sample

private theorem variance_eq (i : Fin (d + 2)) (β : ℝ) :
    variance k r c i β = temperedCost (p (signal k) c) (cube d) (density r)
      (density (onSet {i} 1)) β sample := by
  rw [show density (onSet {i} 1) = fun w => w i ^ 2 from
    funext fun w => by simp [onSet_density]]
  rfl

theorem variance_zero_iff (i : Fin (d + 2)) (hβ : 0 < β) :
    TendstoInMeasure P (variance k r c i β) atTop (fun _ => 0) ↔ i ∈ critical k r := by
  rw [variance_eq, moment_zero_iff _ _ _ _ hβ]
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases he : j = i
    · exact he ▸ hj
    · simp [onSet, he] at h
  · exact fun hi => ⟨i, hi, by simp [onSet]⟩

/-- The entire trichotomy, with no identifiability assumptions. -/
theorem variance_rates (i : Fin (d + 2)) (hβ : 0 < β) :
    (i ∉ critical k r → HasRateInProbability P (variance k r c i β) (fun _ => 1)) ∧
    (i ∈ critical k r → 1 < (critical k r).card →
      HasRateInProbability P (variance k r c i β) (fun n => (log n)⁻¹)) ∧
    (critical k r = {i} → ∃ a b : ℝ, 0 < a ∧
      HasRateInProbability P (variance k r c i β) (powerLog (-a) b)) := by
  have hp (h : ¬ critical k r ⊆ {i}) := partial_rate k r c {i} one_pos h hβ
  refine ⟨fun hn => ?_, fun hm hc => ?_, fun he => ?_⟩
  · have h : ¬ critical k r ⊆ {i} := by
      obtain ⟨j, hj⟩ := critical_nonempty k r
      intro he
      exact hn ((Finset.mem_singleton.mp (he hj)) ▸ hj)
    simpa [variance, hn] using hp h
  · have h : ¬ critical k r ⊆ {i} := fun hs => hc.not_ge (by
      simpa using Finset.card_le_card hs)
    simpa [variance, hm, Real.rpow_neg_one] using hp h
  · let t := onSet {i} 1
    have hl : lam k r < lam k (t + r) := by
      rw [lam_lt_iff, he]
      simp [t, onSet]
    rw [variance_eq]
    refine ⟨lam k (t + r) - lam k r,
      ((critical k (t + r)).card : ℝ) - (critical k r).card, sub_pos.mpr hl, ?_⟩
    rw [neg_sub]
    exact moment_rate k r t c hβ

/-- Under uniform powers, sign regret stays at chance for *every*
randomized action, while minimum squared risk goes to zero at an
inverse-logarithmic rate. This works in every dimension at least two. -/
theorem sign_vs_magnitude (a b : ℕ) (i : Fin (d + 2)) (hβ : 0 < β) :
    let k := fun _ : Fin (d + 2) => a
    let r := fun _ : Fin (d + 2) => b
    (∀ n ω u, u ∈ Icc (0 : ℝ) 1 →
      temperedCost (p (signal k) c) (cube d) (density r) (signError i u) β sample n ω = 1 / 2) ∧
    (∀ n ω x, temperedCost (p (signal k) c) (cube d) (density r) (fun w => (w i - x) ^ 2)
      β sample n ω = variance k r c i β n ω + x ^ 2) ∧
    HasRateInProbability P (variance k r c i β) (fun n => (log n)⁻¹) ∧
    TendstoInMeasure P (variance k r c i β) atTop (fun _ => 0) := by
  intro k r
  have hm : critical k r = Finset.univ := (const_exponents a b).2
  have hi : i ∈ critical k r := hm.symm ▸ Finset.mem_univ _
  have hc : Confounded k i := confounded_const a i
  exact ⟨fun n ω => sign_error_half k r c β n ω hc,
    fun n ω => squared_risk k r c β n ω hc,
    (variance_rates k r c i hβ).2.1 hi (by rw [hm]; simp),
    (variance_zero_iff k r c i hβ).mpr hi⟩

end Monomial


/-! ## Incompatible rates despite consistency -/

namespace Conflict

open Basin Monomial

/-- Both members of a binary conflict are visible. There is no other
reference in their respective classes to select between on a log scale. -/
private theorem both {X : Type*} [MeasurableSpace X] {q : Measure X}
    (D : Bool → Basin q) (hl : (D false).loss = (D true).loss)
    (hd : ¬ (D false).reference =ᵐ[q] (D true).reference) (i : Bool) : Visible D i := by
  have he (i j : Bool) : (D i).reference =ᵐ[q] (D j).reference → i = j := by
    intro h
    cases i <;> cases j
    · rfl
    · exact (hd h).elim
    · exact (hd h.symm).elim
    · rfl
  rw [visible_iff]
  refine ⟨fun j => by cases i <;> cases j <;> simp [hl], ?_, ?_⟩
  · rintro ⟨w, _, hs, href⟩
    have ha (j : ↥(rivals D i)) : j.val = !i := by
      have hn : i ≠ j.val := fun h => ((mem_rivals _ _).mp j.property).2 (h ▸ EventuallyEq.rfl)
      cases i <;> cases hx : j.val <;> simp_all
    have hi : i ≠ !i := by cases i <;> decide
    apply hi
    apply he
    filter_upwards [href] with x hx
    simpa only [ha, ← Finset.sum_mul, hs, one_mul] using hx
  · intro j _ hr
    rw [he _ _ hr]
    exact .inr ⟨rfl, le_rfl⟩

variable {d : ℕ} (k r t : Bool → Fin (d + 2) → ℕ)

/-- The same sign-dependent offsets as the misspecified model of
`PhaseTransition`, now with arbitrary weighted monomials. -/
def family (b : Bool) : Basin q := (model (k b) (r b)).biased (bias_pos b)

def costs (b : Bool) : (family k r b).Tilt := biasedTilt (k b) (r b) (t b) (bias_pos b)

theorem matched_iff (i j : Bool) : Matched (family k r) (costs k r t) i j ↔ i = j := by
  let D := family k r
  let T := costs k r t
  have hl : (D false).loss = (D true).loss := by
    simp only [D, family, Model.biased_loss]
    norm_num [NormalCrossing.bias]
  have hd : ¬ (D false).reference =ᵐ[q] (D true).reference :=
    (model (k false) (r false)).biased_distinct (bias_pos false) _ (bias_pos true)
      (by intro h; have h' := congrFun h true; norm_num [NormalCrossing.bias] at h')
  constructor
  · intro h
    cases i <;> cases j
    · rfl
    · exact (hd h.2.2).elim
    · exact (hd h.2.2.symm).elim
    · rfl
  · rintro rfl
    exact ⟨both D hl hd i, both (tilted D T) hl hd i, EventuallyEq.rfl⟩

variable {β : ℝ} {v : Bool → ℝ}

/-- With incompatible references, a moment must probe a critical
coordinate on *each* side for the global risk to contract. -/
theorem contracts_iff (hβ : 0 < β) (hv : ∀ b, 0 < v b) :
    TendstoInMeasure P (pooledCost (family k r) (costs k r t) v β sample)
      atTop (fun _ => 0) ↔ ∀ b, ∃ i ∈ critical (k b) (r b), 0 < t b i := by
  rw [pooledCost_zero_iff _ _ false hβ hv iid (fun _ => Integrable.of_finite)
    (fun _ => Signal.memLp _ _)]
  simp_rw [matched_iff, ← strict_iff]
  simp only [forall_eq']
  rfl

/-- Two product signals in dimension `d+2`. One has a flat prior,
the other suppresses small nuisance coordinates. The cost in both
models is the square of exactly the same value coordinate. -/
def flat (d : ℕ) (_ : Bool) (_ : Fin (d + 2)) : ℕ := 0

def orders (i : Fin (d + 2)) (b : Bool) (j : Fin (d + 2)) :=
  if b then if j = i then 0 else 1 else 0

def square (i : Fin (d + 2)) (_ : Bool) := onSet {i} 1

theorem square_eq (i : Fin (d + 2)) (b : Bool) (w : Fin (d + 2) → ℝ) :
    (costs (flat d) (orders i) (square i) b).cost w = w i ^ 2 := by
  change density (onSet {i} 1) w = _
  simp [onSet_density]

theorem unique_critical (i : Fin (d + 2)) (a : ℕ) :
    lam (fun _ => a) (orders i true) = (1 / 2) / (a + 1 : ℝ) ∧
      critical (fun _ => a) (orders i true) = {i} := by
  have hp : 0 < (a : ℝ) + 1 := by positivity
  have hm : lam (fun _ => a) (orders i true) = exponent (fun _ => a) (orders i true) i := by
    refine le_antisymm (lam_le _ _ _) ?_
    obtain ⟨j, hj⟩ := critical_nonempty (fun _ => a) (orders i true)
    rw [← (mem_critical _ _).mp hj]
    by_cases h : j = i <;>
      norm_num [exponent, orders, h, div_le_div_iff_of_pos_right hp]
  refine ⟨by simp [hm, exponent, orders], ?_⟩
  ext j
  rw [mem_critical, hm]
  by_cases h : j = i <;> norm_num [exponent, orders, h, div_left_inj₀ hp.ne']

/-- A vanishing squared error with no deterministic two-sided rate.
The false reference predicts pure inverse-log decay, while the true
reference predicts a strictly negative power of the sample size.
Neither prediction can be discarded at high confidence. -/
theorem no_common_rate (i : Fin (d + 2)) (hβ : 0 < β) (hv : ∀ b, 0 < v b) :
    let R := pooledCost (family (flat d) (orders i))
      (costs (flat d) (orders i) (square i)) v β sample
    TendstoInMeasure P R atTop (fun _ => 0) ∧ ¬ ∃ u, HasRateInProbability P R u := by
  intro R
  let k := flat d
  let r := orders i
  let t := square i
  have hf : critical (k false) (r false) = Finset.univ := (const_exponents 0 0).2
  have ht : critical (k true) (r true) = {i} := (unique_critical i 0).2
  refine ⟨(contracts_iff k r t hβ hv).mpr (fun b => ⟨i, ?_, by simp [t, square, onSet]⟩), ?_⟩
  · cases b <;> simp [hf, ht]
  intro hr
  obtain ⟨a, _, he⟩ := (exists_pooledCost_rate_iff (family k r) (costs k r t)
    false hβ hv iid (fun _ => Integrable.of_finite) (fun _ => Signal.memLp _ _)).mp hr
  have hu (b : Bool) : lam (k b) (r b) - lam (k b) (t b + r b) = a :=
    (he b b ((matched_iff k r t _ _).mpr rfl)).1
  have hpos : lam (k true) (r true) < lam (k true) (t true + r true) := by
    rw [lam_lt_iff, ht]
    simp [t, square, onSet]
  have hz : lam (k false) (t false + r false) = lam (k false) (r false) := by
    refine (partial_cost _ _ {i} one_pos ?_).1
    rw [hf]
    intro h
    have hc := Finset.card_le_card h
    simp at hc
  linarith [hu false, hu true]

end Conflict

/-! ## Posterior selection and the source of harm switch separately -/

namespace Harm

open Monomial

variable {d : ℕ} (i : Fin (d + 2))

/-- The false component incurs unit loss, the true component incurs
squared error on one latent value. The prior suppresses its nuisance
coordinates near zero. Both likelihoods have crossing singularities. -/
def components (b : Bool) : Model :=
  model (fun _ => if b then 0 else 1) (Conflict.orders i true)

def harm : ∀ b, ((components i b).basin 0).Tilt
  | false => ((components i false).basin 0).unitTilt
  | true => tilt (fun _ => 0) (Conflict.orders i true) (onSet {i} 1) 0

theorem harm_eq (w : Fin (d + 2) → ℝ) :
    (harm i false).cost w = 1 ∧ (harm i true).cost w = w i ^ 2 := by
  refine ⟨rfl, ?_⟩
  change density (onSet {i} 1) w = _
  simp [onSet_density]

private theorem exponents :
    (components i false).lam = 1 / 4 ∧ (components i false).m = 1 ∧
    (components i true).lam = 1 / 2 ∧ (components i true).m = 1 ∧
    (harm i false).lam = 1 / 4 ∧ (harm i false).m = 1 ∧
    (harm i true).lam = 3 / 2 ∧ (harm i true).m = d + 2 := by
  have he : onSet {i} 1 + Conflict.orders i true = fun _ => 1 := by
    funext j
    by_cases hj : j = i <;> simp [onSet, Conflict.orders, hj]
  obtain ⟨hl, hm⟩ := const_exponents (d := d) 0 1
  obtain ⟨hf, hf'⟩ := Conflict.unique_critical i 1
  obtain ⟨ht, ht'⟩ := Conflict.unique_critical i 0
  norm_num [harm, components, Basin.unitTilt, Model.basin, tilt, model, he,
    hl, hm, hf, hf', ht, ht']

/-- The common offset can make *both* components misspecified. The
additional cost on the false component is log n / n. -/
def offset (a : ℝ) (b : Bool) : Profile := ⟨a, if b then 0 else 1, 0⟩

variable {a β : ℝ}

theorem admissible (ha : 0 ≤ a) (n : ℕ) (b : Bool) : 0 ≤ schedule (offset a) n b := by
  have hl := Real.log_natCast_nonneg n
  cases b <;> simp only [schedule, Profile.score, offset, ite_true, Bool.false_eq_true,
    ite_false, zero_mul, sub_zero] <;> positivity

def fit (a β : ℝ) (b : Bool) :=
  (Model.profiles (components i) β b).shift β (offset a b)

def weighted (a β : ℝ) (b : Bool) :=
  (Model.costProfiles (components i) (harm i) β b).shift β (offset a b)

private theorem gaps (a β : ℝ) :
    ((fit i a β true).Ahead (fit i a β false) ↔ 1 / 4 < β) ∧
    ((fit i a β false).Ahead (fit i a β true) ↔ β < 1 / 4) ∧
    ((weighted i a β true).Ahead (weighted i a β false) ↔ 5 / 4 ≤ β) ∧
    ((weighted i a β false).Ahead (weighted i a β true) ↔ β < 5 / 4) := by
  obtain ⟨h₀, m₀, h₁, m₁, h₂, m₂, h₃, m₃⟩ := exponents i
  simp only [fit, weighted, Model.profiles, Model.costProfiles, Profile.shift,
    Profile.Ahead, Profile.basin, offset, h₀, h₁, h₂, h₃, m₀, m₁, m₂, m₃,
    ite_true, Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  have hd : 0 ≤ (d : ℝ) := by positivity
  constructor
  · constructor <;> intro h <;> grind
  constructor
  · constructor <;> intro h <;> grind
  constructor <;> constructor <;> intro h <;> grind

/-- Posterior concentration has its threshold at 1/4. Multiplicity
makes the numerator switch already at equality at 5/4. -/
theorem switches (ha : 0 ≤ a) (hβ : 0 < β) :
    let F := fun x : ℕ × (ℕ → Bool) =>
      Model.energies (components i) β (schedule (offset a) x.1) x
    let G := fun x : ℕ × (ℕ → Bool) =>
      Model.costEnergies (components i) (harm i) β (schedule (offset a) x.1) x
    (TendstoInMeasure P (fun n ω => posterior (F (n, ω)) true) atTop (fun _ => 1) ↔
      1 / 4 < β) ∧
    (TendstoInMeasure P (fun n ω => posterior (G (n, ω)) true) atTop (fun _ => 1) ↔
      5 / 4 ≤ β) := by
  intro F G
  have hs := Eventually.of_forall (f := atTop) (admissible ha)
  have hf := ((Model.offsetLaw (components i) β).expansion
    (Model.expansion (components i) hβ) (offset a) hs).phaseLaw.concentration_iff true
  have hg := (Model.costExpansion (components i) (harm i) hβ
    (offset a) hs).phaseLaw.concentration_iff true
  rw [hf, hg]
  simpa [fit, weighted] using And.intro (gaps i a β).1 (gaps i a β).2.2.1

/-- A vanishing fraction of posterior mass incurs asymptotically
*all* the cost precisely in the open interval between the crossings.
The harmful component incurs cost one, so its share of total risk is
its posterior probability divided by that risk. -/
theorem rare_harm_iff (ha : 0 ≤ a) (hβ : 0 < β) :
    let badMass := fun n ω => posterior
      (Model.energies (components i) β (schedule (offset a) n) (n, ω)) false
    let R := Model.risk (components i) (harm i) 1 β (schedule (offset a))
    (TendstoInMeasure P badMass atTop (fun _ => 0) ∧
      TendstoInMeasure P (fun n ω => badMass n ω / R n ω) atTop (fun _ => 1)) ↔
      1 / 4 < β ∧ β < 5 / 4 := by
  intro badMass R
  let D := components i
  let T := harm i
  let δ := schedule (offset a)
  let F := fun x : ℕ × (ℕ → Bool) => Model.energies D β (δ x.1) x
  let G := fun x : ℕ × (ℕ → Bool) => Model.costEnergies D T β (δ x.1) x
  have hs := Eventually.of_forall (f := atTop) (admissible ha)
  have hf : PhaseLaw P F (fit i a β) :=
    ((Model.offsetLaw D β).expansion (Model.expansion D hβ) _ hs).phaseLaw
  have hg : PhaseLaw P G (weighted i a β) := (Model.costExpansion D T hβ _ hs).phaseLaw
  have he : (fun x : ℕ × (ℕ → Bool) => badMass x.1 x.2 / R x.1 x.2) =ᶠ[inProbability P]
      fun x => posterior (G x) false := by
    refine eventually_of_ae ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [Model.risk_ratio D T 1 β δ hn, (D false).shift n hn] with ω hw hshift
    have hm : F (n, ω) false = G (n, ω) false := by
      change ((D false).basin (δ n false)).energy β sample (n, ω) = _
      rw [hshift β (δ n false)]
      simp [G, Model.costEnergies, T, harm, Basin.Tilt.basin, Basin.energy, Basin.unitTilt, D]
    have hp : Basin.priorCorrection (1 : Bool → ℝ) = 0 := by
      funext j
      simp [Basin.priorCorrection]
    rw [hp, add_zero, add_zero] at hw
    change posterior (F (n, ω)) false / Model.risk D T 1 β δ n ω = _
    rw [hw]
    simpa only [hm, sub_self, exp_zero, mul_one] using
      evidenceRatio_contribution (F (n, ω)) (G (n, ω)) false
  have hv : TendstoInMeasure P badMass atTop (fun _ => 0) ↔ 1 / 4 < β := by
    refine (hf.vanishes_iff false).trans ?_
    simp [Optimal, Bool.forall_bool, Profile.not_ahead_self, (gaps i a β).1]
  rw [hv, ← tendsto_inProbability_iff (f := fun x => badMass x.1 x.2 / R x.1 x.2),
    tendsto_congr' he, tendsto_inProbability_iff, hg.concentration_iff]
  simp [(gaps i a β).2.2.2]

private theorem optimal_false {s : Bool → Profile} (h : ¬(s true).Ahead (s false)) :
    Optimal s false := by
  rintro (_ | _)
  · exact Profile.not_ahead_self _
  · exact h

private theorem optimal_true {s : Bool → Profile} (h : ¬(s false).Ahead (s true)) :
    Optimal s true := by
  rintro (_ | _)
  · exact h
  · exact Profile.not_ahead_self _

/-- Between the two thresholds the rare harmful basin sets the entire
risk scale. After the second switch the latent-value moment within
the leading posterior component sets the rate. -/
theorem risk_regions (ha : 0 ≤ a) (hβ : 0 < β) (v : Bool → ℝ) :
    let R := Model.risk (components i) (harm i) v β (schedule (offset a))
    (β ≤ 1 / 4 → HasRateInProbability P R (fun _ => 1)) ∧
    (1 / 4 < β → β < 5 / 4 → HasRateInProbability P R (powerLog (1 / 4 - β) 0)) ∧
    (5 / 4 ≤ β → HasRateInProbability P R (powerLog (-1) (d + 1 : ℝ))) := by
  intro R
  obtain ⟨hf, hf', hg, hg'⟩ := gaps i a β
  obtain ⟨h₀, m₀, h₁, m₁, h₂, m₂, h₃, m₃⟩ := exponents i
  have hr {j l : Bool} (h : Optimal (fit i a β) j) (h' : Optimal (weighted i a β) l) :=
    Model.risk_powerLog (components i) (harm i) hβ (offset a) v
      (Eventually.of_forall (admissible ha)) h h' rfl
  refine ⟨fun hl => ?_, fun hl hu => ?_, fun hl => ?_⟩
  · have hh := hr (optimal_false ((not_congr hf).mpr hl.not_gt))
      (optimal_false ((not_congr hg).mpr (by linarith)))
    rw [h₀, h₂, m₀, m₂] at hh
    unfold powerLog at hh
    simpa using hh
  · have hh := hr (optimal_true ((not_congr hf').mpr hl.not_gt))
      (optimal_false ((not_congr hg).mpr hu.not_ge))
    rw [h₁, h₂, m₁, m₂] at hh
    convert hh using 2 <;> norm_num [offset]
    ring
  · have hh := hr (optimal_true ((not_congr hf').mpr (by linarith)))
      (optimal_true ((not_congr hg').mpr hl.not_gt))
    rw [h₁, h₃, m₁, m₃] at hh
    convert hh using 2 <;> norm_num [offset]
    ring

end Harm


/-! ## A prescribed finite succession of value decisions -/

namespace Series

open Monomial SampleSize Rati.Learning

variable {m : ℕ}

/-- Increasing learning coefficients, with a fixed number of crossing
coordinate hyperplanes. Even the final basin is singular. -/
def order (j : Fin (m + 1)) := m - j.val

def components (d : ℕ) (j : Fin (m + 1)) : Model :=
  model (d := d) (fun _ => order j) (fun _ => 0)

def profile (d m : ℕ) (β : ℝ) (j : Fin (m + 1)) : Profile :=
  Profile.basin β (log 2) ((1/2) / (order j + 1 : ℝ)) (d + 2)

variable (d : ℕ) {β c : ℝ}

theorem exponents (m : ℕ) (β : ℝ) :
    Model.profiles (components d) β = profile d m β := by
  funext j
  obtain ⟨hl, hm⟩ := const_exponents (d := d) (order j) 0
  simp [profile, Model.profiles, components, model, hl, hm]

theorem expansion (m : ℕ) (hβ : 0 < β) :
    Expansion P (Model.energies (components d) β 0) (profile d m β) 0 := by
  rw [← exponents]
  exact Model.expansion _ hβ

theorem monotone (m : ℕ) (β : ℝ) :
    StrictMono (fun j => (profile d m β j).logCoeff) := by
  intro i j hij
  have he : (order j : ℝ) < order i := by
    exact_mod_cast (show order j < order i by unfold order; omega)
  simp only [profile, Profile.basin]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

theorem bound (m : ℕ) (β : ℝ) (j : Fin (m + 1)) : (profile d m β j).logCoeff < 1 := by
  change (1 / 2 : ℝ) / (order j + 1 : ℝ) < 1
  rw [div_lt_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (order j) : (0 : ℝ) ≤ _)]

/-- In each experiment the offsets stay fixed across the entire stream.
They can all be strictly positive. -/
def gap (m : ℕ) (β c t : ℝ) : Fin (m + 1) → ℝ :=
  SampleSize.offsets (fun _ => c) (SampleSize.slope (profile d m β) 1) t

theorem gap_pos (β : ℝ) (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) (j : Fin (m + 1)) :
    0 < gap d m β c t j :=
  add_pos_of_nonneg_of_pos hc (div_pos (sq_pos_of_pos (sub_pos.mpr (bound d m β j))) ht)

theorem misspecified (β : ℝ) (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) (j : Fin (m + 1))
    (w : Fin (d + 2) → ℝ) :
    ¬ ∀ x, ENNReal.ofReal (p (signal (fun _ => order j)) (gap d m β c t j) w x) = q {x} :=
  Signal.misspecified (gap_pos d β hc ht j) _ w

/-- Negative log prior masses `w` are arbitrary finite numbers. Each
component has the same uniform parameter prior up to that factor. -/
def scores (β c : ℝ) (w : Fin (m + 1) → ℝ) (t : ℝ) (n : ℕ) (ω : ℕ → Bool) :=
  Model.energies (components d) β (gap d m β c t) (n, ω) + w

/-- A scalar decision with an arbitrary basin center. -/
def act (β c : ℝ) (w z : Fin (m + 1) → ℝ) (t : ℝ) (n : ℕ) (ω : ℕ → Bool) :=
  (posterior (scores d β c w t n ω)).expect z

def horizonAt (β t : ℝ) (j : Fin (m + 1)) :=
  SampleSize.index (SampleSize.scale (profile d m β) β 1 j) 0 0 t

theorem ordered (m : ℕ) (hβ : 0 < β) :
    ∀ᶠ t in atTop, StrictMono (horizonAt d (m := m) β t) := by
  have hp := SampleSize.scale_pos (s := profile d m β) (H := 1) hβ (bound d m β)
  have he (i j : Fin (m + 1)) :
      ∀ᶠ t in atTop, i < j → horizonAt d β t i < horizonAt d β t j := by
    by_cases hij : i < j
    · exact (SampleSize.index_lt (a := SampleSize.scale (profile d m β) β 1 i)
        (a' := SampleSize.scale (profile d m β) β 1 j)
        (b := 0) (b' := 0) (x := 0) (x' := 0) (.inl (hp i)) (.inl (hp j))
        (.inl (SampleSize.scale_lt (s := profile d m β) (H := 1) (i := i) (j := j)
          hβ (bound d m β) (monotone d m β hij)))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with t ht i j hij
  exact ht i j hij

theorem winner (hβ : 0 < β) (c b : ℝ) (i j : Fin (m + 1)) :
    Optimal (stage (profile d m β) β (fun _ => c) (SampleSize.slope (profile d m β) 1)
      (SampleSize.scale (profile d m β) β 1 i) b) j → j = i := by
  intro hj
  by_contra hn
  exact hj i (design (s := profile d m β) (H := 1) hβ (bound d m β)
    (fun _ _ => by simp only [profile, Profile.basin]) (monotone d m β).injective c b i j hn)

/-- Any finite real sequence can be traced by a single Bayesian
decision, with high probability on a single stream. The model and
the horizons are independent of the values and of the prior odds. -/
theorem trajectory (hβ : 0 < β) (hc : 0 ≤ c) (w z : Fin (m + 1) → ℝ)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ t in atTop, StrictMono (horizonAt d (m := m) β t) ∧
      P.real {ω | ∃ j, η ≤ |act d β c w z t (horizonAt d β t j) ω - z j|} ≤ ε := by
  let D : Fin (m + 1) → Model := components d
  exact (ordered d m hβ).and (stages ((Model.offsetLaw D β).prior w)
    ((expansion d m hβ).prior w) (c := fun _ => c) (fun _ => hc)
    (u := SampleSize.slope (profile d m β) 1) (fun _ => sq_nonneg _)
    (a := SampleSize.scale (profile d m β) β 1) (b := fun _ => 0)
    (fun j => Or.inl (SampleSize.scale_pos hβ (bound d m β) j))
    (fun _ => 0) (g := fun _ => z) (y := z)
    (fun i j hj => congrArg z (winner d hβ c 0 i j hj)) hη hε)

variable {d : ℕ} (i : Fin (d + 2))

/-- Within each basin the latent value is `z j + θ` and the other
coordinates supply the bias. Every observation and decision uses
the same value coordinate. -/
def risk (β c : ℝ) (w z : Fin (m + 1) → ℝ) (t : ℝ) (n : ℕ) (ω : ℕ → Bool) (x : ℝ) :=
  (posterior (scores d β c w t n ω)).expect fun j =>
    temperedCost (p (signal (fun _ => order j)) (gap d m β c t j)) (cube d)
      (density (fun _ => 0)) (fun v => (z j + v i - x) ^ 2) β sample n ω

def residual (β : ℝ) (j : Fin (m + 1)) :=
  variance (fun _ => order j) (fun _ => 0) 0 i β

theorem residual_nonneg (β : ℝ) (j : Fin (m + 1)) (n : ℕ) (ω : ℕ → Bool) :
    0 ≤ residual i β j n ω := by
  have h := (regular_prefix (components d j) 0 β n ω).2.1
  refine div_nonneg (integral_nonneg fun v => ?_) h.le
  exact mul_nonneg (exp_pos _).le (mul_nonneg (sq_nonneg _) (density_nonneg _ _))

theorem residual_zero (hβ : 0 < β) (j : Fin (m + 1)) :
    TendstoInMeasure P (residual i β j) atTop (fun _ => 0) := by
  apply (variance_zero_iff _ _ _ _ hβ).mpr
  rw [(const_exponents (order j) 0).2]
  exact Finset.mem_univ _

theorem risk_eq (β c : ℝ) (w z : Fin (m + 1) → ℝ) (t : ℝ) (n : ℕ)
    (ω : ℕ → Bool) (x : ℝ) :
    risk i β c w z t n ω x =
      (posterior (scores d β c w t n ω)).expect
        (fun j => (x - z j) ^ 2 + residual i β j n ω) := by
  refine ProbDist.expect_congr _ fun j => ?_
  have he : (fun v : Fin (d + 2) → ℝ => (z j + v i - x) ^ 2) =
      (fun v => (v i - (x - z j)) ^ 2) := by funext v; ring
  rw [he, squared_risk _ _ _ _ _ _ (confounded_const (order j) i), add_comm]
  cases n with
  | zero => simp [residual, Monomial.variance, temperedCost, evidence]
  | succ n =>
    exact congrArg ((x - z j) ^ 2 + ·) (Model.cost_offset (components d j)
      (fun v => v i ^ 2) β (gap d m β c t j) (Nat.succ_pos n) ω)

/-- The decision tracked in `trajectory` is the unique exact minimizer
of the actual posterior squared error, on every stream and prefix. -/
theorem regret (β c : ℝ) (w z : Fin (m + 1) → ℝ) (t : ℝ) (n : ℕ) (ω : ℕ → Bool) (x : ℝ) :
    risk i β c w z t n ω x = risk i β c w z t n ω (act d β c w z t n ω) +
      (x - act d β c w z t n ω) ^ 2 := by
  rw [risk_eq, risk_eq]
  exact ProfileBounds.square_regret _ z (fun j => residual i β j n ω) x

def bayesRisk (β c : ℝ) (w z : Fin (m + 1) → ℝ) (t : ℝ) (n : ℕ) (ω : ℕ → Bool) :=
  risk i β c w z t n ω (act d β c w z t n ω)

private theorem stage_bounds (d : ℕ) (hβ : 0 < β) (hc : 0 ≤ c) (w : Fin (m + 1) → ℝ)
    {a b : ℝ} (ha : 0 < a ∨ a = 0 ∧ 0 < b) (x : ℝ) :
    ProfileBounds P atTop (fun t => scores d β c w t (SampleSize.index a b x t))
      (stage (profile d m β) β (fun _ => c) (SampleSize.slope (profile d m β) 1) a b)
      (SampleSize.index a b x) :=
  SampleSize.bounds ((Model.offsetLaw (components d (m := m)) β).prior w)
    ((expansion d m hβ).prior w) (fun _ => hc) (fun _ => sq_nonneg _) ha x

private theorem minimum (β c : ℝ) (w z : Fin (m + 1) → ℝ) (n : ℝ → ℕ) :
    (fun t => bayesRisk i β c w z t (n t)) =
      ProfileBounds.risk (fun t => scores d β c w t (n t))
        (fun j y => (y - z j) ^ 2) (fun j t => residual i β j (n t)) := by
  funext t ω
  rw [ProfileBounds.square_risk]
  exact risk_eq i _ _ _ _ _ _ _ _

/-- An exact risk test at every asymptotic stage, including stages
with no unique posterior winner. -/
theorem risk_zero_iff (hβ : 0 < β) (hc : 0 ≤ c) (w z : Fin (m + 1) → ℝ)
    {a b : ℝ} (ha : 0 < a ∨ a = 0 ∧ 0 < b) (x : ℝ) :
    let S := stage (profile d m β) β (fun _ => c) (SampleSize.slope (profile d m β) 1) a b
    TendstoInMeasure P (fun t => bayesRisk i β c w z t (SampleSize.index a b x t)) atTop
        (fun _ => 0) ↔ ∀ j k, Optimal S j → Optimal S k → z j = z k := by
  rw [minimum i β c w z (SampleSize.index a b x)]
  exact (stage_bounds d hβ hc w ha x).square_zero_iff z
    (R := fun j t => residual i β j (SampleSize.index a b x t))
    (fun j t => residual_nonneg i β j _) (fun j => (residual_zero i hβ j).comp (index_top ha x))

/-- At every prescribed visit the Bayes action has vanishing risk. -/
theorem risk_at_visit (hβ : 0 < β) (hc : 0 ≤ c) (w z : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    TendstoInMeasure P (fun t => bayesRisk i β c w z t (horizonAt d β t j)) atTop
      (fun _ => 0) := by
  refine (risk_zero_iff i hβ hc w z (a := SampleSize.scale (profile d m β) β 1 j)
    (b := 0) (.inl (SampleSize.scale_pos hβ (bound d m β) j)) 0).mpr ?_
  intro k l hk hl
  rw [winner d hβ c 0 j k hk, winner d hβ c 0 j l hl]

/-- Between each pair of visits lies a stage where the optimal risk
fails to vanish exactly when the two adjacent target values differ.
Even for an arbitrary bounded displacement `x`, moving to either
side on the log-log scale restores consistency. -/
theorem risk_at_crossing (hβ : 0 < β) (hc : 0 ≤ c) (w z : Fin (m + 1) → ℝ)
    (k : Fin m) (b x : ℝ) :
    let a := crossing (profile d m β) β 1 k.castSucc k.succ
    TendstoInMeasure P (fun t => bayesRisk i β c w z t (SampleSize.index a b x t)) atTop
        (fun _ => 0) ↔ b ≠ 0 ∨ z k.castSucc = z k.succ := by
  let s := profile d m β
  let a := crossing s β 1 k.castSucc k.succ
  have hlt : (s k.castSucc).logCoeff < (s k.succ).logCoeff :=
    monotone d m β (show k.castSucc < k.succ from Nat.lt_succ_self _)
  have adj (j : Fin (m + 1)) :
      (s j).logCoeff ≤ (s k.castSucc).logCoeff ∨ (s k.succ).logCoeff ≤ (s j).logCoeff := by
    rcases show j.val ≤ k.val ∨ k.val + 1 ≤ j.val by omega with h | h
    · exact .inl ((monotone d m β).monotone h)
    · exact .inr ((monotone d m β).monotone h)
  have ha : 0 < a := (scale_pos hβ (bound d m β) k.castSucc).trans
    (scale_crossing (s := s) hβ (bound d m β) (i := k.castSucc) (j := k.succ) hlt).1
  have he (j : Fin (m + 1)) :
      Optimal (stage s β (fun _ => c) (SampleSize.slope s 1) a b) j ↔
      j = k.castSucc ∧ b ≤ 0 ∨ j = k.succ ∧ 0 ≤ b := by
    have hh := SampleSize.edge (s := s) hβ (bound d m β)
      (fun _ _ => by simp only [s, profile, Profile.basin]) (monotone d m β).injective
      (i := k.castSucc) (j := k.succ) hlt adj c b j
    have hm : (s k.castSucc).logLogCoeff = (s k.succ).logLogCoeff := by
      simp only [s, profile, Profile.basin]
    simpa only [a, hm, sub_self, zero_div] using hh
  refine (risk_zero_iff i hβ hc w z (a := a) (b := b) (.inl ha) x).trans ?_
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hb => ?_
    have hz := not_not.mp hb
    exact h _ _ ((he _).mpr (.inl ⟨rfl, hz.le⟩)) ((he _).mpr (.inr ⟨rfl, hz.ge⟩))
  · intro h j l hj hl
    rcases (he j).mp hj with ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ <;>
      rcases (he l).mp hl with ⟨rfl, hl'⟩ | ⟨rfl, hl'⟩ <;> try rfl
    · exact h.resolve_left (not_not.mpr (hj'.antisymm hl'))
    · exact (h.resolve_left (not_not.mpr (hl'.antisymm hj'))).symm

def between (d : ℕ) (β t : ℝ) (k : Fin m) :=
  SampleSize.index (crossing (profile d m β) β 1 k.castSucc k.succ) 0 0 t

private theorem edge_location (d : ℕ) (hβ : 0 < β) (k : Fin m) :
    let s := profile d m β
    let a := crossing s β 1 k.castSucc k.succ
    0 < a ∧ ∀ᶠ t in atTop,
      horizonAt d β t k.castSucc < between d β t k ∧ between d β t k < horizonAt d β t k.succ := by
  have hp := scale_pos (s := profile d m β) hβ (bound d m β)
  have he := scale_crossing (s := profile d m β) hβ (bound d m β)
    (i := k.castSucc) (j := k.succ) (monotone d m β (show k.castSucc < k.succ
      from Nat.lt_succ_self _))
  have hm := (hp _).trans he.1
  exact ⟨hm, (index_lt (b := 0) (b' := 0) (x := 0) (x' := 0) (.inl (hp _)) (.inl hm)
    (.inl he.1)).and (index_lt (.inl hm) (.inl (hp _)) (.inl he.2))⟩

/-- All adjacent changes produce risk spikes on the *same* stream.
The lower bound `r` is independent of the requested accuracy `η` at
the visits. Repeated values require no spike between them. -/
theorem spikes (hβ : 0 < β) (hc : 0 ≤ c) (w z : Fin (m + 1) → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop,
      (∀ k : Fin m, horizonAt d β t k.castSucc < between d β t k ∧
        between d β t k < horizonAt d β t k.succ) ∧
      P.real {ω | (∃ j : Fin (m + 1), η ≤ bayesRisk i β c w z t (horizonAt d β t j) ω) ∨
        ∃ k : Fin m, z k.castSucc ≠ z k.succ ∧ bayesRisk i β c w z t (between d β t k) ω < r}
        ≤ ε := by
  let J := {k : Fin m // z k.castSucc ≠ z k.succ}
  let f (k : J) (t : ℝ) := bayesRisk i β c w z t (between d β t k.val)
  have hf (k : J) (δ : ℝ) (hd : 0 < δ) :
      ∃ r > (0 : ℝ), ∀ᶠ t in atTop, P.real {ω | f k t ω < r} ≤ δ := by
    let a := crossing (profile d m β) β 1 k.val.castSucc k.val.succ
    let n := SampleSize.index a 0 0
    have ha : 0 < a ∨ a = 0 ∧ (0 : ℝ) < 0 := .inl (edge_location d hβ k.val).1
    have hn : ¬ TendstoInMeasure P (f k) atTop (fun _ => 0) :=
      fun h => ((risk_at_crossing i hβ hc w z k.val 0 0).mp h).elim
        (fun hne => hne rfl) k.property
    have he : f k = _ := minimum i β c w z n
    rw [he] at hn ⊢
    exact (stage_bounds d hβ hc w ha 0).floor_of_not_zero
      (L := fun j y => (y - z j) ^ 2) (R := fun j t => residual i β j (n t))
      (fun _ _ => sq_nonneg _) (fun j t => residual_nonneg i β j _)
      (fun j => (residual_zero i hβ j).comp (index_top ha 0)) hn hd
  obtain ⟨r, hr, he⟩ := simultaneous_floor f hf (half_pos hε)
  refine ⟨r, hr, fun η hη => ?_⟩
  have hv := (simultaneous_iff (P := P) (l := atTop)
    (fun (j : Fin (m + 1)) t => bayesRisk i β c w z t (horizonAt d β t j)) (fun _ => 0)).mpr
      (risk_at_visit i hβ hc w z) _ hη _ (half_pos hε)
  filter_upwards [eventually_all.mpr fun k : Fin m => (edge_location d hβ k).2,
    hv, he] with t ht ht' ht''
  refine ⟨ht, (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add ht' ht'').trans_eq (add_halves ε)))⟩
  rintro ω (⟨j, hj⟩ | ⟨k, hk, hl⟩)
  · exact .inl ⟨j, by rw [sub_zero]; exact hj.trans (le_abs_self _)⟩
  · exact .inr ⟨⟨k, hk⟩, hl⟩

end Series

end Rati.SLT.NormalCrossing
