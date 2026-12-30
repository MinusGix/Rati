/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Readers
import RatiSLT.Analytic.Pooling
import RatiSLTExamples.ValueLearning

/-!
# Market boundaries for empirical singular posteriors

Three stress tests for the pathwise theory. Distinct misspecified
references can give *no* common rate for vanishing risk. Just one
of them can suffice for almost sure exploitation. With a moving
loss gap and a common reference, posterior selection, settlement
and attribution of risk can switch at three different temperatures.
With a hidden middle reference, risk can decay in probability at
an arbitrarily fast polynomial rate yet return close to one on
arbitrarily long blocks almost surely.

The data are iid signs. The disclosure claims are separate from the
data. First they settle the next day, then we allow arbitrary delays
and portfolios. Only discounts are inferred from the data.
-/

noncomputable section

namespace Rati.SLT.NormalCrossing

open Phase Signal Filter MeasureTheory Real Set SingularLearningTheory Topology Monomial

theorem Monomial.density_le_one {d : ℕ} (t : Fin (d + 2) → ℕ)
    (w : Fin (d + 2) → ℝ) (hw : w ∈ cube d) : density t w ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ => pow_nonneg (sq_nonneg _) _) fun j _ => ?_
  apply pow_le_one₀ (sq_nonneg _)
  simpa using pow_le_one₀ (abs_nonneg (w j)) (abs_le.mpr (hw j trivial)) (n := 2)

namespace Conflict

open Basin

variable {d : ℕ} (k r t : Bool → Fin (d + 2) → ℕ)
  {β : ℝ} {v : Bool → ℝ}

/-- The entire class of conflicting weighted monomial experiments
has valid discounts, even on the initial date. -/
theorem discounts (hv : ∀ b, 0 < v b) (β : ℝ) :
    ∀ᵐ ω ∂P, ∀ n, pooledCost (family k r) (costs k r t) v β sample n ω ∈ Ioc (0 : ℝ) 1 :=
  pooledCost_bounds _ _ hv iid β fun b => density_le_one (t b)

/-- Test each exposed reference separately. At least one must pass.
Only a potentially summable unit gap needs a temperature condition. -/
theorem market (hβ : 0 < β) (hv : ∀ b, 0 < v b)
    (hc : ¬ Pays (family k r) (costs k r t) → ∀ b,
      lam (k b) (t b + r b) - lam (k b) (r b) = 1 → β < 1 / 16) :
    ∀ᵐ ω ∂P, Disclosure.Boundary
      (fun n => pooledCost (family k r) (costs k r t) v β sample n ω)
      (Pays (family k r) (costs k r t)) := by
  refine pooledCost_boundary _ _ iid hβ hv (fun j _ =>
    ((matched_iff k r t j j).mpr rfl).1.2)
    (fun b => (model (k b) (r b)).biased_momentBound (bias_pos b)) ?_
  intro hn i j hij h
  obtain rfl := (matched_iff _ _ _ _ _).mp hij
  rw [Model.sensitivity]
  linarith [hc hn i h]

variable (i : Fin (d + 2))

/-- A fourth moment of the product on one side. On the other side
one of the coordinates enters quadratically. -/
def mixed (b : Bool) (j : Fin (d + 2)) : ℕ := if b then 2 else if j = i then 1 else 2

private theorem spectra :
    lam (flat d false) (flat d false) = 1 / 2 ∧
    critical (flat d false) (flat d false) = Finset.univ ∧
    lam (flat d true) (mixed i true + flat d true) = 5 / 2 ∧
    critical (flat d true) (mixed i true + flat d true) = Finset.univ ∧
    lam (flat d false) (mixed i false + flat d false) = 3 / 2 ∧
    critical (flat d false) (mixed i false + flat d false) = {i} := by
  obtain ⟨h, hm⟩ := const_exponents (d := d) 0 0
  obtain ⟨g, gm⟩ := const_exponents (d := d) 0 2
  norm_num at h g
  refine ⟨h, hm, g, gm, ?_⟩
  have he : lam (flat d false) (mixed i false + flat d false) = 3 / 2 := by
    refine le_antisymm ((lam_le _ _ i).trans ?_) ?_
    · norm_num [exponent, mixed, flat]
    obtain ⟨j, hj⟩ := critical_nonempty (flat d false) (mixed i false + flat d false)
    rw [← (mem_critical _ _).mp hj]
    by_cases hj' : j = i <;> norm_num [exponent, mixed, flat, hj']
  refine ⟨he, ?_⟩
  ext j
  rw [mem_critical, he]
  by_cases hj : j = i <;> norm_num [exponent, mixed, flat, hj]

/-- The fourth-moment reference never pays. The other contributes
the critical series with exponent `-(d+1)` on log n. -/
theorem mixed_pays (b : Bool) :
    Disclosure.Pays 1 (family (flat d) (flat d) b).lam (family (flat d) (flat d) b).m
      (costs (flat d) (flat d) (mixed i) b).lam (costs (flat d) (flat d) (mixed i) b).m ↔
        b = false ∧ d = 0 := by
  change Disclosure.Pays 1 (lam (flat d b) (flat d b)) ((critical (flat d b) (flat d b)).card)
    (lam (flat d b) (mixed i b + flat d b)) ((critical (flat d b) (mixed i b + flat d b)).card) ↔ _
  obtain ⟨h, hm, g, gm, f, fm⟩ := spectra i
  have h' : lam (flat d true) (flat d true) = 1 / 2 := h
  cases b <;> norm_num [Disclosure.Pays, h, h', hm, g, gm, f, fm]

/-- Consistency does not supply a deterministic scale. Despite this,
the almost sure settlement criterion has a sharp dimension boundary.
In dimension two it is driven by just one of the two winners. -/
theorem mixed_market (hβ : 0 < β) (hv : ∀ b, 0 < v b)
    (hc : 0 < d → β < 1 / 16) :
    let R := pooledCost (family (flat d) (flat d))
      (costs (flat d) (flat d) (mixed i)) v β sample
    TendstoInMeasure P R atTop (fun _ => 0) ∧ (¬ ∃ u, HasRateInProbability P R u) ∧
      ∀ᵐ ω ∂P, Disclosure.Boundary (fun n => R n ω) (d = 0) := by
  intro R
  let k := flat d
  let t := mixed i
  have hp : Pays (family k k) (costs k k t) ↔ d = 0 := by
    unfold Pays
    simp only [matched_iff, exists_eq_left', t, k, mixed_pays]
    simp
  refine ⟨(contracts_iff k k t hβ hv).mpr ?_, ?_, ?_⟩
  · intro b
    have h : critical (k b) (k b) = Finset.univ := (const_exponents 0 0).2
    exact ⟨i, by simp [h], by cases b <;> simp [t, mixed]⟩
  · rintro ⟨u, hu⟩
    obtain ⟨a, _, he⟩ := (exists_pooledCost_rate_iff (family k k) (costs k k t)
      false hβ hv iid (fun _ => Integrable.of_finite) (fun _ => Signal.memLp _ _)).mp ⟨u, hu⟩
    have ha (b : Bool) : lam (k b) (k b) - lam (k b) (t b + k b) = a :=
      (he b b ((matched_iff k k t _ _).mpr rfl)).1
    obtain ⟨h, _, g, _, f, _⟩ := spectra i
    have h' : lam (k true) (k true) = 1 / 2 := h
    change lam (k true) (t true + k true) = _ at g
    change lam (k false) (t false + k false) = _ at f
    change lam (k false) (k false) = _ at h
    linarith [ha true, ha false]
  · rw [← hp]
    exact market k k t hβ hv fun hn _ _ => hc (Nat.pos_of_ne_zero (mt hp.mpr hn))

/-- Two arbitrary signal models with the same exponents but opposite
misspecification. Below the critical scale the
posterior has a deterministic limit. At criticality every nonconstant
basin payoff has long departures from *each* proposed limit, even
under arbitrary bounded adaptive rescaling. -/
theorem critical_conflict (M : Bool → Model)
    (hlam : (M false).lam = (M true).lam) (hmul : (M false).m = (M true).m) :
    let D := fun i => (M i).biased (bias_pos i)
    ∀ᵐ ω ∂P, ∀ v : Bool → ℝ, ∀ b : ℕ → ℝ,
      (∀ r < (1 / 2 : ℝ), PowerCalendar b r →
        Tendsto (trajectory D sample ω b v) atTop (𝓝 (criticalMass D v 0))) ∧
      (PowerCalendar b (1 / 2) → ∀ g : Bool → ℝ, g false ≠ g true → ∀ L,
        Departures (fun n => Gibbs.mean (trajectory D sample ω b v n) g) L) := by
  intro D
  have hD (i : Bool) : (D i).profile 1 =
      Profile.basin 1 (log 2 + 3 / 2) (M true).lam (M true).m := by
    change Profile.basin 1 ((M i).biased (bias_pos i)).loss (M i).lam (M i).m = _
    rw [Model.biased_loss]
    cases i <;> norm_num [NormalCrossing.bias,hlam,hmul]
  have hc (i : Bool) : i ∈ champions D := fun j => by
    simp only [profiles,hD,Profile.not_ahead_self,not_false_eq_true]
  have hd : ¬(D false).reference =ᵐ[q] (D true).reference :=
    (M false).biased_distinct (bias_pos false) (M true) (bias_pos true)
      (by intro h; have h' := congrFun h true; norm_num [NormalCrossing.bias] at h')
  have he (i j : Bool) (h : j ∈ referenceClass D i) : j = i := by
    cases i <;> cases j
    · rfl
    · exact (hd h.2.symm).elim
    · exact (hd h.2).elim
    · rfl
  filter_upwards [Frequencies.typical iid] with ω hw v b
  refine ⟨fun _ hr h => subcritical D hw h hr v,fun hb g hg L => ?_⟩
  have hm (i : Bool) : Gibbs.mean (classMass D v i) g = g i := by
    have hu : ∑ j, classMass D v i j = 1 :=
      Gibbs.total ⟨i,show i ∈ referenceClass D i from ⟨hc i,EventuallyEq.rfl⟩⟩ _
    calc
      _ = ∑ j, classMass D v i j * g i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j ∈ referenceClass D i
        · rw [he i j h]
        simp only [classMass,Gibbs.zero h,zero_mul]
      _ = g i := by rw [← Finset.sum_mul,hu,one_mul]
  by_contra hn
  have ht (i) := class_necessary D hw hb v g L hn i (hc i)
  exact hg (((hm _).symm.trans (ht false)).trans ((ht true).symm.trans (hm _)))

end Conflict


/-! ## The leading hypothesis, cumulative gains and the source of risk -/

namespace DisclosurePhases

variable {d : ℕ} (i : Fin (d + 2)) (r t : ℕ)

/-- Both models have the same product likelihood at zero offset.
The prior kills all but one critical direction on the false side
and raises *all* exponents on the true side. -/
def components : Bool → Model
  | false => model (fun _ => 0) (Conflict.orders i true)
  | true => model (d := d) (fun _ => 0) (fun _ => r + 1)

/-- Unit harm on one side versus any even moment of order at least
four on the other. -/
def harm : ∀ b, ((components i r b).basin 0).Tilt
  | false => ((components i r false).basin 0).unitTilt
  | true => tilt (d := d) (fun _ => 0) (fun _ => r + 1) (fun _ => t + 2) 0

theorem bounded (b : Bool) (w : Fin (components i r b).d → ℝ) (hw : w ∈ (components i r b).W) :
    (harm i r t b).cost w ≤ 1 := by
  cases b
  · exact le_rfl
  · exact density_le_one (d := d) (fun _ => t + 2) w hw

/-- The gap between the minima is γ log n / n. The shared offset a
can make the whole experiment misspecified. -/
def offset (a γ : ℝ) (b : Bool) : Profile := ⟨a, if b then 0 else γ, 0⟩

variable {a γ β : ℝ}

theorem admissible (ha : 0 ≤ a) (hγ : 0 ≤ γ) (n : ℕ) (b : Bool) :
    0 ≤ schedule (offset a γ) n b := by
  have hl := Real.log_natCast_nonneg n
  cases b <;> simp only [schedule, Profile.score, offset, ite_true, Bool.false_eq_true,
    ite_false, zero_mul, sub_zero] <;> positivity

def fit (a γ β : ℝ) (b : Bool) :=
  (Model.profiles (components i r) β b).shift β (offset a γ b)

def weighted (a γ β : ℝ) (b : Bool) :=
  (Model.costProfiles (components i r) (harm i r t) β b).shift β (offset a γ b)

private theorem profiles (a γ β : ℝ) :
    let x := β * log 2 + β * a
    fit i r a γ β false = ⟨x, 1 / 2 + β * γ, 0⟩ ∧
    weighted i r t a γ β false = ⟨x, 1 / 2 + β * γ, 0⟩ ∧
    fit i r a γ β true = ⟨x, 3 / 2 + r, d + 1⟩ ∧
    weighted i r t a γ β true = ⟨x, 7 / 2 + r + t, d + 1⟩ := by
  obtain ⟨hf, mf⟩ := Conflict.unique_critical i 0
  obtain ⟨hu, mu⟩ := const_exponents (d := d) 0 (r + 1)
  obtain ⟨hv, mv⟩ := const_exponents (d := d) 0 (t + 2 + (r + 1))
  have he : (fun _ : Fin (d + 2) => t + 2) + (fun _ => r + 1) =
      fun _ => t + 2 + (r + 1) := rfl
  norm_num [fit, weighted, Model.profiles, Model.costProfiles, Profile.shift,
    Profile.basin, offset, components, harm, Basin.unitTilt, Model.basin, model, tilt,
    he, hf, mf, hu, mu, hv, mv]
  ring_nf
  simp

private theorem gaps (a γ β : ℝ) :
    ((fit i r a γ β true).Ahead (fit i r a γ β false) ↔ r + 1 ≤ β * γ) ∧
    ((fit i r a γ β false).Ahead (fit i r a γ β true) ↔ β * γ < r + 1) ∧
    ((weighted i r t a γ β true).Ahead (weighted i r t a γ β false) ↔
      (r : ℝ) + t + 3 ≤ β * γ) ∧
    ((weighted i r t a γ β false).Ahead (weighted i r t a γ β true) ↔
      β * γ < (r : ℝ) + t + 3) := by
  obtain ⟨hf, hw, hg, hv⟩ := profiles i r t a γ β
  have hd : 0 ≤ (d : ℝ) := by positivity
  simp only [hf, hw, hg, hv, Profile.Ahead]
  grind

/-- Exact concentration tests in the actual posterior and the
normalized cost-weighted posterior, including arbitrary fixed
prior masses. Both equalities go to the larger multiplicity. -/
theorem switches (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hβ : 0 < β) (v : Bool → ℝ) :
    let F := fun x : ℕ × (ℕ → Bool) =>
      Model.energies (components i r) β (schedule (offset a γ) x.1) x + Basin.priorCorrection v
    (TendstoInMeasure P (fun n ω => posterior (F (n, ω)) true) atTop (fun _ => 1) ↔
      r + 1 ≤ β * γ) ∧
    (TendstoInMeasure P (Model.riskShare (components i r) (harm i r t) v β
      (schedule (offset a γ)) true) atTop (fun _ => 1) ↔
      (r : ℝ) + t + 3 ≤ β * γ) := by
  intro F
  have hs := Eventually.of_forall (f := atTop) (admissible ha hγ)
  have hf := (((Model.offsetLaw (components i r) β).expansion
    (Model.expansion (components i r) hβ) (offset a γ) hs).prior
      (Basin.priorCorrection v)).phaseLaw.concentration_iff true
  have hg := Model.riskShare_iff (components i r) (harm i r t) hβ (offset a γ) v hs true
  rw [hf, hg]
  simpa [fit, weighted] using And.intro (gaps i r t a γ β).1 (gaps i r t a γ β).2.2.1



private theorem leaders (a γ β : ℝ) :
    (Optimal (fit i r a γ β) false ↔ β * γ < r + 1) ∧
    (Optimal (fit i r a γ β) true ↔ r + 1 ≤ β * γ) ∧
    (Optimal (weighted i r t a γ β) false ↔ β * γ < (r : ℝ) + t + 3) ∧
    (Optimal (weighted i r t a γ β) true ↔ (r : ℝ) + t + 3 ≤ β * γ) := by
  obtain ⟨h, h', g, g'⟩ := gaps i r t a γ β
  simp [Optimal, Bool.forall_bool, Profile.not_ahead_self, h, h', g, g']

/-- Before the first crossing risk is of constant order. In the middle
it is governed by the decreasing probability of the harmful basin and
finally by the local moment within the selected basin. -/
theorem risk_regions (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hβ : 0 < β) (v : Bool → ℝ) :
    let R := Model.risk (components i r) (harm i r t) v β (schedule (offset a γ))
    (β * γ < r + 1 → HasRateInProbability P R (fun _ => 1)) ∧
    (r + 1 ≤ β * γ → β * γ < (r : ℝ) + t + 3 →
      HasRateInProbability P R (powerLog (r + 1 - β * γ) (-(d + 1 : ℝ)))) ∧
    ((r : ℝ) + t + 3 ≤ β * γ → HasRateInProbability P R (powerLog (-(t + 2 : ℝ)) 0)) := by
  intro R
  obtain ⟨hf, hw, hg, hv⟩ := profiles i r t a γ β
  obtain ⟨h, h', g, g'⟩ := leaders i r t a γ β
  have hr {b c : Bool} (hb : Optimal (fit i r a γ β) b)
      (hc : Optimal (weighted i r t a γ β) c) :
      HasRateInProbability P R (fun n =>
        exp ((fit i r a γ β b).score n - (weighted i r t a γ β c).score n)) :=
    Model.risk_rate _ _ hβ (offset a γ) v (Eventually.of_forall (admissible ha hγ)) hb hc
  have ht : 0 ≤ (t : ℝ) := by positivity
  refine ⟨fun hl => ?_, fun hl hu => ?_, fun hl => ?_⟩
  · simpa only [hf, hw, sub_self, exp_zero] using hr (h.mpr hl) (g.mpr (by linarith))
  · rw [rate_powerLog_iff]
    convert hr (h'.mpr hl) (g.mpr hu) using 2
    simp only [hg, hw, Profile.score]
    ring_nf
  · rw [rate_powerLog_iff]
    convert hr (h'.mpr (by linarith)) (g'.mpr hl) using 2
    simp only [hg, hv, Profile.score]
    ring_nf

/-- The middle crossing is included in the profitable regime exactly
in dimension two. -/
def pays (d r : ℕ) (z : ℝ) : Prop :=
  z < r + 2 ∨ z = r + 2 ∧ d = 0

private theorem settlement {b c : Bool} (hb : Optimal (fit i r a γ β) b)
    (hc : Optimal (weighted i r t a γ β) c) :
    ((fit i r a γ β b).Pays (weighted i r t a γ β c) ↔ pays d r (β * γ)) ∧
    ((fit i r a γ β b).Critical (weighted i r t a γ β c) → β * γ = r + 2) := by
  obtain ⟨hf, hw, hg, hv⟩ := profiles i r t a γ β
  obtain ⟨h, h', g, g'⟩ := leaders i r t a γ β
  have ht : 0 ≤ (t : ℝ) := by positivity
  have hd : 0 ≤ (d : ℝ) := by positivity
  have he : d = 0 ↔ (d : ℝ) = 0 := by simp
  cases b <;> cases c <;> simp only [h, h', g, g'] at hb hc <;>
    simp only [hf, hw, hg, hv, Profile.Critical, Profile.Pays, Disclosure.Pays,
      one_mul, pays, he] <;>
    grind

/-- A pathwise settlement test. It applies at every temperature away
from the middle crossing, and there too when the loss scale is large
enough or the logarithmic correction leaves the series divergent. -/
theorem market (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hβ : 0 < β) (v : Bool → ℝ)
    (hc : β * γ = r + 2 → 0 < d → β < 1 / 16) :
    ∀ᵐ ω ∂P, Disclosure.Boundary
      (fun n => Model.risk (components i r) (harm i r t) v β (schedule (offset a γ)) n ω)
      (pays d r (β * γ)) := by
  obtain ⟨h, h', g, g'⟩ := leaders i r t a γ β
  obtain ⟨b, hb⟩ : ∃ b, Optimal (fit i r a γ β) b := by
    rcases lt_or_ge (β * γ) (r + 1) with hl | hl
    · exact ⟨false, h.mpr hl⟩
    · exact ⟨true, h'.mpr hl⟩
  obtain ⟨c, hc'⟩ : ∃ c, Optimal (weighted i r t a γ β) c := by
    rcases lt_or_ge (β * γ) ((r : ℝ) + t + 3) with hl | hl
    · exact ⟨false, g.mpr hl⟩
    · exact ⟨true, g'.mpr hl⟩
  obtain ⟨hp, he⟩ := settlement i r t hb hc'
  rw [← hp]
  refine Model.risk_boundary _ _ hβ _ _ (Eventually.of_forall (admissible ha hγ)) hb hc' ?_
  intro hn hu
  exact hc (he hu) (Nat.pos_of_ne_zero fun hd => hn (hp.mpr (.inr ⟨he hu, hd⟩)))

open Disclosure LogicalInduction

/-- Data adaptation holds path by path, including the quotes of
outstanding claims. -/
theorem adapted (a γ β : ℝ) (v : Bool → ℝ) {n : ℕ} {ω ω' : ℕ → Bool}
    (he : ∀ j < n, ω j = ω' j) :
    let R := Model.risk (components i r) (harm i r t) v β (schedule (offset a γ))
    quotes (fun k => R k ω) n = quotes (fun k => R k ω') n :=
  quotes_prefix (Model.risk_symmetric _ _ _ _ _) he

/-- For sufficiently large γ the criterion holds for **all** fixed
positive temperatures. The order of the local safe moment controls
the last crossing, but has no effect on this middle crossing. -/
theorem criterion (ha : 0 ≤ a) (hγ : 16 * ((r : ℝ) + 2) < γ) (hβ : 0 < β) (v : Bool → ℝ) :
    let R := Model.risk (components i r) (harm i r t) v β (schedule (offset a γ))
    ∀ᵐ ω ∂P, (∀ n, R n ω ∈ Icc (0 : ℝ) 1) ∧
      (IsLogicalInductorStream worlds reward desks (quotes (fun n => R n ω)) ↔
        ¬pays d r (β * γ)) := by
  intro R
  have hγ' : 0 < γ := lt_trans (by positivity) hγ
  have hc : β * γ = r + 2 → 0 < d → β < 1 / 16 := by
    intro he _
    exact (mul_lt_mul_iff_left₀ hγ').mp (by linarith)
  have hn (n ω) : 0 ≤ R n ω := Model.risk_nonneg _ _ _ _ _ _ _
  filter_upwards [market i r t ha hγ'.le hβ v hc, Model.risk_le (components i r) (harm i r t)
    v β (schedule (offset a γ)) (bounded i r t)] with ω hw hu
  exact ⟨fun n => ⟨hn n ω, hu n⟩, hw.criterion fun n => hn n ω⟩

end DisclosurePhases

/-- Multiply a normal-crossing prior by a squared product moment.
This preserves its multiplicity and increases its RLCT by r/(k+1). -/
def Shape.biasedTilt (s : Shape) (r : ℕ) {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b) :
    (s.model.biased hδ).Tilt where
  cost := weight (product s.d) r
  nonneg _ _ := pow_nonneg (sq_nonneg _) _
  lam := (Shape.mk s.d s.k (r + s.r)).lam
  m := s.d + 2
  prior := by
    change FundamentalConditionII (weight (product s.d) r * weight (product s.d) s.r) _
    rw [weight_mul]
    exact ((Shape.mk s.d s.k (r + s.r)).model.biased hδ).prior
  zeroSet := by
    change ZeroSetConditions _ (weight (product s.d) r * weight (product s.d) s.r) _
    rw [weight_mul]
    exact ((Shape.mk s.d s.k (r + s.r)).model.biased hδ).zeroSet
  exponents := by
    change HasLLCExponentsOn
      (priorMeasure (weight (product s.d) r * weight (product s.d) s.r) univ) _ _ _ _
    rw [weight_mul]
    exact ((Shape.mk s.d s.k (r + s.r)).model.biased hδ).exponents

namespace Excursion

open Basin

variable (d e : ℕ)

def slope : Option Bool → ℝ
  | none => 0
  | some false => -(1 / 2)
  | some true => 1 / 2

def direction := (conflicting d e true).contrast (conflicting d e false)

theorem onLine : OnLine (triple d e) slope (direction d e) where
  centered := by
    rw [direction, contrast_mean _ _ Integrable.of_finite Integrable.of_finite,
      conflicting_loss, conflicting_loss, sub_self]
  variance := contrast_variance _ _ Integrable.of_finite Integrable.of_finite
    (Signal.memLp _ _) ((conflicting_loss _ _ _).trans (conflicting_loss _ _ _).symm)
    fun h => conflicting_not_coherent d e h.symm
  parallel i j _ _ := by
    filter_upwards [ae_first] with x hx
    obtain ⟨a, b⟩ := x
    change a = true at hx
    subst a
    rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;>
      simp only [direction, contrast, Pi.sub_apply, slope, triple, middle, conflicting,
        Model.biased_reference] <;> cases b <;> norm_num [bias]

theorem loss (i : Option Bool) : (triple d e i).loss = log 2 + 3 / 2 := by
  cases i
  · exact middle_loss d
  · exact conflicting_loss _ _ _

theorem lam (i : Option Bool) :
    (triple d e i).lam = (match i with
      | none => 1 / 6
      | some false => 1 / 4
      | some true => 1 / 2) := by
  rcases i with _ | (_|_)
  · change (Shape.mk d 2 0).lam = 1 / 6
    norm_num [Shape.lam]
  · exact base_lam d e
  · exact target_lam d e

/-- The middle signal has the lightest penalty. Each of the others
can overcome the penalty gap on its own side of the walk. -/
theorem exposed_with (m : Option Bool → ℝ) (i : Option Bool) :
    Line.Exposed (fun j => ⟨(triple d e j).loss, (triple d e j).lam, m j⟩) slope i := by
  refine ⟨toLex (4 * slope i, 0), fun j hj => .inr ⟨?_, .inl ?_⟩⟩
  · simp only [Line.adjust, loss]
  simp only [Line.adjust, lam, ofLex_toLex]
  rcases i with _ | (_|_) <;> rcases j with _ | (_|_) <;>
    first | exact (hj rfl).elim | norm_num [slope]

theorem exposed (i : Option Bool) : Line.Exposed (fixedProfile (triple d e)) slope i :=
  exposed_with d e (fun j => (fixedProfile (triple d e) j).logLogCoeff) i

/-- The middle basin vanishes in probability at every fixed β
by `midpoint_vanishes`. On one probability-one event all three
basins can be visited in any order and held for any finite durations. -/
theorem itinerary :
    ∀ᵐ ω ∂P, ∀ β : ℝ, 0 < β → ∀ v : Option Bool → ℝ, ∀ z : ℕ → Option Bool,
    ∀ m : ℕ → ℕ, ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) →
    ∃ t : ℕ → ℕ, (∀ k, t k + m k < t (k + 1)) ∧ ∀ k r, r ≤ m k →
      1 - ε k < posterior (energies (triple d e) β sample (t k + r, ω) + v) (z k) := by
  filter_upwards [(onLine d e).repeated iid] with ω hw β hβ v z m ε hε
  exact (hw β hβ v).itinerary z (fun _ => exposed _ _ _) m ε hε


variable (k : ℕ)

/-- The middle always incurs the full cost. On both ends the
power is adjusted to shift the RLCT by the same k. -/
def costs : ∀ i, (triple d e i).Tilt
  | none => (middle d).unitTilt
  | some false => (Shape.mk d 1 0).biasedTilt (2 * k) (bias_pos false)
  | some true => (Shape.mk e 0 0).biasedTilt k (bias_pos true)

theorem bounded (i : Option Bool) (w) (hw : w ∈ (triple d e i).W) :
    (costs d e k i).cost w ≤ 1 := by
  have hu (a r : ℕ) (v) (hv : v ∈ cube a) : weight (product a) r v ≤ 1 := by
    apply pow_le_one₀ (sq_nonneg _)
    simpa using pow_le_one₀ (abs_nonneg _) ((geometry a).bounded _ hv) (n := 2)
  rcases i with _ | (_|_)
  · exact le_rfl
  · exact hu d (2*k) w hw
  · exact hu e k w hw

/-- The recurrence of the middle is invisible in the fixed-date
classification. No matched pair involves it. -/
theorem shift {i j : Option Bool} (h : Matched (triple d e) (costs d e k) i j) :
    (costs d e k j).lam - (triple d e i).lam = k ∧
      (costs d e k j).m = (triple d e i).m := by
  obtain ⟨hi, _, hij⟩ := h
  obtain ⟨b, rfl⟩ : ∃ b, i = some b := by
    cases i with
    | none => exact (middle_not_vertex _ _ hi.2).elim
    | some b => exact ⟨b, rfl⟩
  have hj : j = some b := by
    cases j with
    | none => exact (((mem_rivals _ _).mp (middle_rival d e b)).2 hij.symm).elim
    | some c =>
      cases b <;> cases c
      · rfl
      · exact (conflicting_not_coherent d e hij).elim
      · exact (conflicting_not_coherent d e hij.symm).elim
      · rfl
  subst j
  rw [lam]
  cases b
  · refine ⟨?_, rfl⟩
    change (Shape.mk d 1 (2*k + 0)).lam - 1 / 4 = k
    norm_num [Shape.lam]
    ring
  · refine ⟨?_, rfl⟩
    change (Shape.mk e 0 (k + 0)).lam - 1 / 2 = k
    norm_num [Shape.lam]

variable {k} {β : ℝ} {v : Option Bool → ℝ}

/-- An actual cost tilt with a summable, arbitrarily fast polynomial
rate in probability. No visible pair meets the settlement threshold.
Yet the risk returns to one on longer and longer stretches almost surely
and the corresponding disclosure market fails the inductor criterion.
The vertex condition on `pooledCost_boundary` cannot just be dropped. -/
theorem hidden_market (hk : 1 < k) (hβ : 0 < β) (hv : ∀ i, 0 < v i) :
    let Y := pooledCost (triple d e) (costs d e k) v β sample
    Summable (powerLog (-(k : ℝ)) 0) ∧
    HasRateInProbability P Y (powerLog (-(k : ℝ)) 0) ∧
    TendstoInMeasure P Y atTop (fun _ => 0) ∧
    ¬ Pays (triple d e) (costs d e k) ∧
    ∀ᵐ ω ∂P, (∀ n, Y n ω ∈ Ioc (0 : ℝ) 1) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℕ, Tendsto (fun l => Y (φ l + r) ω) atTop (𝓝 1)) ∧
      Disclosure.Settled (fun n => Y n ω) (fun _ => 1) ∧
      ¬ LogicalInduction.IsLogicalInductorStream Disclosure.worlds Disclosure.reward
        Disclosure.desks (Disclosure.quotes (fun n => Y n ω)) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  refine ⟨?_, (pooledCost_rate_iff _ _ none hβ hv iid (fun _ => Integrable.of_finite)
    (fun _ => Signal.memLp _ _) _ _).mpr ?_, (pooledCost_zero_iff _ _ none hβ hv iid
    (fun _ => Integrable.of_finite) (fun _ => Signal.memLp _ _)).mpr ?_, ?_, ?_⟩
  · unfold powerLog
    simp only [Real.rpow_zero, mul_one]
    exact Real.summable_nat_rpow.mpr (neg_lt_neg hk')
  · intro i j h
    obtain ⟨hl, hm⟩ := shift d e k h
    exact ⟨by linarith, by rw [hm, sub_self]⟩
  · intro i j h
    exact .inl (by linarith [(shift d e k h).1])
  · rintro ⟨i, j, h, hp⟩
    rw [Disclosure.Pays, (shift d e k h).1, one_mul] at hp
    exact hp.elim hk'.asymm (fun he => hk'.ne' he.1)
  filter_upwards [(onLine d e).spikes iid (costs d e k) (exposed d e none) rfl
    (bounded d e k) hv hβ] with ω hw
  have hn := fun n => (hw.1 n).1.le
  exact ⟨hw.1, hw.2.1, hw.2.2, fun h => (Disclosure.settled_iff hn).mp
    ⟨_, hw.2.2⟩ ((Disclosure.criterion_iff hn).mp h)⟩

private theorem adjacent_iff (p : Option Bool → ℝ) : Line.Adjacent slope p ↔
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (p (some false) = 0 ∨ p (some true) = 0) := by
    constructor
    · rintro ⟨hn, ht, ha⟩
      refine ⟨hn, ht, or_iff_not_imp_left.mpr fun h => ?_⟩
      exact le_antisymm (le_of_not_gt fun hh => ha (some false) _
        ((hn _).lt_of_ne (Ne.symm h))
        hh none (by norm_num [slope]) (by norm_num [slope])) (hn _)
    rintro ⟨hn, ht, hz⟩
    refine ⟨hn, ht, fun i j hi hj l => ?_⟩
    rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rcases l with _|(_|_) <;>
      norm_num [slope]
    exact hz.elim (fun h => hi.ne' h) (fun h => hj.ne' h)

/-- The closed two-edge path through the middle phase. Every
mixture on either edge is recurrent, while any positive simultaneous
mass on both end phases is impossible as a limit. -/
theorem curve :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c → ∀ v : Option Bool → ℝ,
      Line.ClusterLaw (path (triple d e) sample ω (fun n => c / log n) v)
        (fun p => (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
          (p (some false) = 0 ∨ p (some true) = 0)) := by
  have he (i) : Line.Exposed (logProfile (triple d e)) slope i :=
    exposed_with d e (fun j => (logProfile (triple d e) j).logLogCoeff) i
  filter_upwards [(onLine d e).invLog_clusters iid] with ω hw c hc v
  have hh := hw c hc v
  simp_rw [funext (fun p => propext ((Line.mixture_iff_adjacent he
    (logOffset (triple d e) c v) p).trans (adjacent_iff p)))] at hh
  exact hh

/-- On the two end phases alone the ordinary inverse-log posterior
visits the full interval. A log-log over log relative perturbation,
with sign selected from the empirical contrast, skips its interior
eventually and keeps alternating between the extremes. -/
theorem adaptive :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c →
      let D := conflicting d e
      let H := fun n => (logProfile D true).score n - (logProfile D false).score n
      let W := fun n => Walk.sum (direction d e) sample n ω
      let b := deflect c (fun n => log (log n) / log n) H W
      Cooling b c ∧ ∀ v : Bool → ℝ,
        Line.ClusterLaw (path D sample ω (fun n => c / log n) v)
          (fun p => (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) ∧ Abrupt (path D sample ω b v) := by
  have ht : Tendsto (fun n : ℕ => log (log n) / log n * log n) atTop atTop := by
    refine (tendsto_log_atTop.comp Profile.log_top).congr' ?_
    filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
    exact (div_mul_cancel₀ _ hn.ne').symm
  have hl := (conflicting_loss d e true).trans (conflicting_loss d e false).symm
  have hp : (conflicting d e false).lam < (conflicting d e true).lam := by
    change (models d e false).lam < (models d e true).lam
    rw [base_lam, target_lam]
    norm_num
  filter_upwards [Basin.binary (conflicting d e) iid hl
    (conflicting_not_coherent d e) hp] with ω hw c hc
  have hu := (hw c hc).2 _ Profile.logLog_div_log ht
  exact ⟨hu.1, fun v => ⟨(hw c hc).1 v, hu.2 v⟩⟩

open Disclosure Disclosure.Dated LogicalInduction.Imprecise

theorem middle_optimal : Optimal (profiles (triple d e) 1) none := by
  intro i
  rw [profiles, profiles, Basin.profile, Basin.profile, Profile.basin_ahead_iff one_pos,
    loss, loss, lam, lam]
  rcases i with _ | (_|_) <;> norm_num

theorem multiplicity (i : Option Bool) :
    (triple d e i).m = (if i = some true then e else d) + 2 := by
  rcases i with _ | (_|_) <;> rfl

/-- The *same* three competing singular references produce two
different review thresholds. The logarithmic endpoint at the second
threshold can be shifted by any integer by varying the dimensions.
At fixed positive temperature no delay can protect even a buy-only
book, including for the basin invisible in probability. -/
theorem review_boundaries :
    ∀ᵐ ω ∂P, ∀ v : Option Bool → ℝ, (∀ i, 0 < v i) →
      (∀ (r x y : ℝ) (u R : Pay) (τ : ℕ → ℕ), r ≤ 1 / 2 → PowerCalendar u r →
        Schedule τ r x y → PositiveReserve R →
        let safe := fun b => IsBidAskLogicalInductor (live τ) payoff Set.univ
          (book τ (share (triple d e) (some b) v sample ω u) R)
        (safe false ↔ x < 1/12 ∨ x = 1/12 ∧ 1 < y) ∧
        (safe true ↔ x < 1/3 ∨ x = 1/3 ∧ 1 + (e : ℝ) - d < y)) ∧
      ∀ i β, 0 < β → ∀ τ : ℕ → ℕ, (∀ n, n ≤ τ n) → ∀ R : Pay,
        ¬ IsBidAskLogicalInductor (live τ) payoff (buyers ℕ)
          (book τ (share (triple d e) i v sample ω (fun _ => β)) R) := by
  filter_upwards [share_review_ae (triple d e) none iid (middle_optimal d e),
    recurrent (triple d e) (onLine d e) iid] with ω hw hf v hv
  constructor
  · intro r x y u R τ hr hu hτ hR
    have he := hw v hv u r hu (.inl hr) τ x y hτ R hR
    dsimp only
    rw [he, he]
    norm_num [loss, lam, multiplicity]
    constructor <;> constructor <;> intro h <;> rcases h with h|⟨h,h'⟩
    all_goals first | exact .inl (by linarith) | exact .inr ⟨by linarith, by linarith⟩
  intro i
  obtain ⟨w, he⟩ := exposed d e i
  exact hf i ⟨w, Line.Exposed.optimal he⟩ v hv

/-- The two extreme references are visible even at the larger poles
in this misspecified family. -/
theorem end_visible (b : Bool) : Visible (triple d e) (some b) := by
  have hl (k) : (triple d e (some b)).loss ≤ (triple d e k).loss := by rw [loss, loss]
  refine (visible_iff _ _).mpr ⟨hl, ((onLine d e).vertex_iff_extreme hl).mpr ?_, ?_⟩
  · cases b
    · left
      rintro (_|(_|_)) _ <;> norm_num [slope]
    right
    rintro (_|(_|_)) _ <;> norm_num [slope]
  intro j he href
  have hx := ((onLine d e).reference_iff hl he.symm).mp href
  have hj : j = some b := by
    rcases j with _|(_|_) <;> cases b <;> first | rfl | norm_num [slope] at hx
  subst j
  exact .inr ⟨rfl, le_rfl⟩

/-- One fixed family and one data stream. At r = 1/2 even a
positive review density exponent can be safe for both end phases.
Above it no delay works for either phase, even for long-only desks. -/
theorem review_transition :
    ∀ᵐ ω ∂P, ∀ v : Option Bool → ℝ, (∀ i, 0 < v i) →
      ∀ (r : ℝ) (u : Pay), PowerCalendar u r →
      (∀ (τ : ℕ → ℕ) (x y : ℝ), Schedule τ r x y → ∀ R : Pay, PositiveReserve R →
        let safe := fun b => IsBidAskLogicalInductor (live τ) payoff Set.univ
          (book τ (share (triple d e) (some b) v sample ω u) R)
        (safe false ↔ r ≤ 1 / 2 ∧ (x < 1/12 ∨ x = 1/12 ∧ 1 < y)) ∧
        (safe true ↔ r ≤ 1 / 2 ∧ (x < 1/3 ∨ x = 1/3 ∧ 1 + (e : ℝ) - d < y))) ∧
      (1 / 2 < r → ∀ b, ∀ τ : ℕ → ℕ, (∀ n, n ≤ τ n) → ∀ R : Pay,
        ¬ IsBidAskLogicalInductor (live τ) payoff (buyers ℕ)
          (book τ (share (triple d e) (some b) v sample ω u) R)) := by
  filter_upwards [review_boundaries d e, vertex_no_delay (triple d e) iid]
    with ω hw he v hv r u hu
  have hbad (hr : 1 / 2 < r) (b : Bool) := he _ (end_visible d e b) v hv u r hu hr
  refine ⟨fun τ x y ht R hR => ?_, hbad⟩
  rcases le_or_gt r (1 / 2) with hr|hr
  · simpa only [and_iff_right hr] using (hw v hv).1 r x y u R τ hr hu ht hR
  have hn (b : Bool) :
      ¬ IsBidAskLogicalInductor (live τ) payoff Set.univ
        (book τ (share (triple d e) (some b) v sample ω u) R) := by
    intro h
    exact hbad hr b τ ht.late R ((buyers_iff (book_closed ..)).mpr (all_iff.mp h).2.1)
  exact ⟨iff_of_false (hn _) (fun h => hr.not_ge h.1),
    iff_of_false (hn _) (fun h => hr.not_ge h.1)⟩

/-- The endpoints recur throughout long relative intervals. On the
same paths every mixture along either edge recurs for long consecutive
runs, and even the invisible middle phase defeats arbitrary delays. -/
theorem power_curve :
    ∀ᵐ ω ∂P, ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ c : ℝ, 0 < c →
      (∀ v : Option Bool → ℝ,
        Line.ClusterLaw (path (triple d e) sample ω (power r c) v)
          (fun p => (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
            (p (some false) = 0 ∨ p (some true) = 0))) ∧
      ∀ v : Option Bool → ℝ, (∀ i, 0 < v i) → ∀ i, ∀ τ : ℕ → ℕ, (∀ n, n ≤ τ n) →
        ∀ R : Pay, ¬ IsBidAskLogicalInductor (live τ) payoff (buyers ℕ)
          (book τ (share (triple d e) i v sample ω (power r c)) R) := by
  filter_upwards [(onLine d e).edges iid (exposed d e), (onLine d e).survival_iff iid]
    with ω hw hh r hr c hc
  have he := power_effective (r := r) ⟨by linarith [hr.1], hr.2⟩ hc
  have hf := power_fine hr hc
  constructor
  · intro v
    have ht := hw _ _ _ _ he hf v
    rwa [funext fun p => propext (adjacent_iff p)] at ht
  intro v hv i τ hτ
  obtain ⟨w, hi⟩ := exposed d e i
  exact no_delay hτ (fun n => (share_mem (triple d e) hv i sample ω (power r c) n).1)
    ((hh _ _ _ _ he hf v hv i).mpr ⟨w, Line.Exposed.optimal hi⟩)

/-- Same experiment as `power_curve`. Throughout the lower regime,
including the critical endpoint and arbitrary bounded adaptation,
the otherwise hidden middle reference receives all the mass. -/
theorem middle_limit :
    ∀ᵐ ω ∂P, ∀ b r, PowerCalendar b r → r ≤ 1 / 2 → ∀ v : Option Bool → ℝ,
      Tendsto (fun n => trajectory (triple d e) sample ω b v n none) atTop (𝓝 1) := by
  filter_upwards [Frequencies.typical iid] with ω hw b r hb hr v
  rw [show (fun n => trajectory (triple d e) sample ω b v n none) =
    (fun n => posterior (path (triple d e) sample ω b v n) none) from rfl,
    posterior_tendsto_one_iff]
  intro j hj
  have hh : ((triple d e none).profile 1).Ahead ((triple d e j).profile 1) := by
    rw [Basin.profile,Basin.profile,Profile.basin_ahead_iff one_pos,loss,loss,lam,lam]
    rcases j with _ | (_|_) <;> norm_num at *
  have ht := sqrt_gap hw hb hr hh
  exact (ht.atTop_add (tendsto_const_nhds (x := v j - v none))).congr fun n => by
    simp only [path,energies,Pi.add_apply]
    ring

/-! ## Erasures from a shared training stream -/

open Rati.Learning Rati.Condensation.CommonRecovery

/-- A report is the unknown bit unless its designated endpoint
is drawn. With opposed endpoints the erasure phase depends on the
bit. Both erasure phases recur individually in the upper regime. -/
def erase (opposed x : Bool) (i : Option Bool) :=
  if i = some (opposed && x) then none else some x

def sensor (opposed : Bool) (_ : Unit) (x : Bool) : Channel (Option Bool) (Option Bool) ℝ :=
  Channel.ofDet (erase opposed x)

private theorem source (o x : Bool) (i z : Option Bool) :
    0 < sensor o () x i z ↔ erase o x i = z := by
  simp [sensor, Channel.ofDet, ProbDist.dirac_apply]
  split <;> simp_all [eq_comm]

private theorem common_erase {o x y : Bool} {i j z : Option Bool}
    (h : x ≠ y) (hi : 0 < sensor o () x i z) (hj : 0 < sensor o () y j z) :
    i = some (o && x) ∧ j = some (o && y) := by
  have hh := ((source ..).mp hi).trans ((source ..).mp hj).symm
  unfold erase at hh
  split at hh <;> split at hh <;> simp_all

/-- Both states fit the same family. Only the latent readout changes. -/
def models (_ : Unit) (_ : Bool) := triple d e

def observed (o : Bool) (N : ℕ → ℕ) (ω : ℕ → Bool) (b : ℕ → ℝ) (v : Option Bool → ℝ) :=
  Readers.experiment (models d e) (sensor o) (fun _ _ => v) (fun _ => N)
    sample ω (fun _ => b)

/-- At most square-root effective size the reader recovers either
encoding. Above it, separate erasures recur in both states. The bit
is recoverable exactly when the erasures use *opposite* endpoints,
because no window can make both endpoints plausible at once. -/
theorem erasure_transition :
    ∀ᵐ ω ∂P, ∀ N : ℕ → ℕ, (∃ M, ∀ᶠ n in atTop, 0 < N n ∧ N n ≤ M) →
      ∀ (o : Bool) (v : Option Bool → ℝ) (b : ℕ → ℝ),
      (∀ r, PowerCalendar b r → r ≤ 1 / 2 →
        Learns Finset.univ (observed d e o N ω b v) id) ∧
      (∀ r d' c, Effective b r d' c → Walk.FineScale b →
        (Learns Finset.univ (observed d e o N ω b v) id ↔ o = true)) := by
  filter_upwards [Frequencies.typical iid] with ω hw N hN o v b
  have hn : ∀ k ∈ (Finset.univ : Finset Unit), ∃ M, ∀ᶠ n in atTop, 0 < N n ∧ N n ≤ M :=
    fun _ _ => hN
  unfold observed
  constructor
  · intro r hb hr
    rw [Rati.Condensation.CommonRecovery.learns_iff,
      Readers.small _ _ _ hw hn (fun _ _ => ⟨r,hb,hr⟩), factors]
    rintro _ _ x y ⟨i,j,z,hi,hj,hx,_⟩
    change x = y
    by_contra h
    obtain ⟨rfl',_⟩ := common_erase h hi hj
    have he := (Optimal.eq_of_optimal (s := profiles (triple d e) 1) hx (middle_optimal d e))
    have hl := congrArg Profile.logCoeff he
    change (triple d e i).lam = (triple d e none).lam at hl
    rw [rfl', lam, lam] at hl
    cases o <;> cases x <;> norm_num at hl
  intro r d' c hb hs
  have hl : ∀ k ∈ (Finset.univ : Finset Unit), ∀ x,
      OnLine (models d e k x) slope (direction d e) := fun _ _ _ => onLine d e
  rw [Rati.Condensation.CommonRecovery.learns_iff,
    Readers.large _ _ _ (fun _ _ => slope) hw hn
    (f := fun _ => direction d e) hl (fun _ _ => ⟨⟨r,d',c,hb⟩,hs⟩), factors]
  constructor
  · intro h
    cases o
    · obtain ⟨w,hw'⟩ := exposed d e (some false)
      have ht := Line.Exposed.optimal hw'
      exact (Bool.false_ne_true (h () (Finset.mem_univ _) false true
        ⟨some false, some false, none, (source ..).mpr (by simp [erase]),
          (source ..).mpr (by simp [erase]),w,ht,ht⟩)).elim
    rfl
  rintro rfl _ _ x y ⟨i,j,z,hi,hj,w,hx,hy⟩
  change x = y
  by_contra h
  obtain ⟨rfl,rfl⟩ := common_erase h hi hj
  have h₁ : slope (some false) < slope none := by norm_num [slope]
  have h₂ : slope none < slope (some true) := by norm_num [slope]
  cases x <;> cases y
  · exact h rfl
  · exact (exposed d e none).between hx hy h₁ h₂
  · exact (exposed d e none).between hy hx h₁ h₂
  · exact h rfl

/-! ## An unobserved sample and a growing panel -/

open Panel

/-- A fresh draw from the right endpoint reveals a noisy signal,
otherwise the draw reports background noise. One empirical posterior
is used for the entire panel. Its right share has order
t^(-1/3) (log t)^(e-d) at subcritical effective size t. -/
theorem hidden_panel {b : ℕ × (ℕ → Bool) → ℝ} {t : ℕ → ℝ} (ht : PanelClock P b t)
    (hb : Tendsto (fun x => b x * √x.1) (inProbability P) (𝓝 0))
    {v : Option Bool → ℝ} (hv : ∀ i, 0 < v i) {x y : ℝ} {N : ℕ → ℕ}
    (hN : Width t N ⟨0, x, -y⟩) {Y : Type*} [Fintype Y] (ν p p' : ProbDist Y ℝ) :
    let G := gate (triple d e) (fun _ : Unit => triple d e (some true))
      v (fun _ => v (some true)) iid ht
    (∀ z, G.prob z = Basin.share (triple d e) (some true) v sample z.2
      (fun n => b (n, z.2)) z.1) ∧
    (Separates (G.report ν p) (G.report ν p') N ↔
      (Novel ν p p' ∧ (1/3 < x ∨ x = 1/3 ∧ (d:ℝ)-e < y)) ∨
      (p ≠ p' ∧ (2/3 < x ∨ x = 2/3 ∧ 2*((d:ℝ)-e) < y))) := by
  refine ⟨gate_component _ _ hv iid ht,?_⟩
  have hD : Anchor (triple d e) v none P sample b t :=
    .of_small iid hb (fun i => (hv i).le) (hv _) (fun j _ => middle_optimal d e j)
      (fun _ _ => Integrable.of_finite) (fun _ _ _ => Signal.memLp _ _)
  have hc : Calibrated (triple d e none) (triple d e (some true)) P sample b t :=
    .of_small iid Integrable.of_finite Integrable.of_finite (Signal.memLp _ _) hb
      (.inl ((loss d e none).trans (loss d e (some true)).symm))
  have ha : ((triple d e none).profile 1).Ahead ((triple d e (some true)).profile 1) := by
    rw [Basin.profile,Basin.profile,Profile.basin_ahead_iff one_pos,loss,loss,lam,lam]
    norm_num
  have he := hD.separates_iff (Anchor.singleton _ (hv (some true))) hc ht iid ha hN ν p p'
  refine he.trans ?_
  have hd : difficulty (triple d e none) (triple d e (some true)) =
      ⟨0,1/3,(e:ℝ)-d⟩ := by
    ext <;> norm_num [difficulty,loss,lam,multiplicity]
  simp only [hd,Profile.Ahead,multiple]
  norm_num
  have hx : (1:ℝ)/3 = x ↔ x = 1/3 := eq_comm
  have hx' : (2:ℝ)/3 = x ↔ x = 2/3 := eq_comm
  have hy : (d:ℝ) < y + e ↔ (d:ℝ)-e < y := sub_lt_iff_lt_add.symm
  have hy' : -y < 2*((e:ℝ)-d) ↔ 2*((d:ℝ)-e) < y := by constructor <;> intro h <;> linarith
  simp only [hx,hx',hy,hy']

/-- Above the logarithmic crossover, the same experiment needs
log panel width growing faster than the noise scale for *each*
component. In particular, at fixed positive temperature every
polynomial panel fails, even with a perfectly novel signal. -/
theorem hidden_above_log (i : Option Bool) {b : ℕ → ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : AboveLog b)
    {v : Option Bool → ℝ} (hv : ∀ j, 0 < v j) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {Y : Type*} [Fintype Y] (ν p : ProbDist Y ℝ) :
    let G := shareGate (triple d e) i iid hv b
    Separates (G.report ν p) (G.report ν ν) N ↔
      p ≠ ν ∧ Tendsto (fun n : ℕ => log (N n) / (b n * √n)) atTop atTop := by
  refine detect_above_log (triple d e) iid i (fun _ => Integrable.of_finite)
    (fun _ => Signal.memLp _ _) hb ht (fun j => by rw [loss,loss]) ?_ hv hN ν p
  obtain ⟨j,hj⟩ : ∃ j, ¬ (triple d e j).reference =ᵐ[q] (triple d e i).reference := by
    by_contra! he
    exact conflicting_not_coherent d e ((he (some false)).trans (he (some true)).symm)
  have he := (loss d e j).trans (loss d e i).symm
  exact ⟨j,he,(contrast_variance _ _ Integrable.of_finite Integrable.of_finite
    (Signal.memLp _ _) he hj).ne'⟩

private theorem midpoint_cancels :
    Pool.Cancels q (Basin.centered (triple d e none) (triple d e ∘ some)) := by
  refine ⟨ProbDist.uniform,fun j h => ?_,?_⟩
  · apply False.elim
    apply ((Basin.mem_rivals _ _).mp (middle_rival d e j)).2
    filter_upwards [h] with x hx
    symm
    simpa only [Basin.centered,Function.comp_apply,loss,sub_self,sub_zero,contrast,Pi.sub_apply,
      Pi.zero_apply,sub_eq_zero] using hx
  have hh (j : Bool) := (onLine d e).parallel none (some j)
    (fun _ => by rw [loss,loss]) (by rw [loss,loss])
  filter_upwards [hh false,hh true] with x h₀ h₁
  simp only [Fintype.sum_bool,ProbDist.uniform_apply,Basin.centered,Function.comp_apply,loss,
    sub_self,sub_zero,h₀,h₁,slope]
  ring

/-- Pooling the endpoints reveals the signal at *every* growing
width, while either endpoint alone may be undetectable even with
exponentially many reports on the fluctuation scale. Both queries
refer to the same three competing posterior components. -/
theorem endpoint_pool {b : ℕ → ℝ} (hb : IsBoundedUnder (· ≤ ·) atTop b) (ht : AboveLog b)
    {v : Option Bool → ℝ} (hv : ∀ j, 0 < v j) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {Y : Type*} [Fintype Y] (ν p : ProbDist Y ℝ) (hp : p ≠ ν) :
    let D := triple d e
    let G := poolGate (D ∘ some) D v (v ∘ some) iid b
    (∀ x, G.prob x = ∑ j, share D (some j) v sample x.2 b x.1) ∧
    Separates (G.report ν p) (G.report ν ν) N ∧
    (∀ i, let H := shareGate D i iid hv b
      Separates (H.report ν p) (H.report ν ν) N ↔
        Tendsto (fun n : ℕ => log (N n) / (b n * √n)) atTop atTop) := by
  refine ⟨poolGate_event _ hv iid (Option.some_injective Bool) b,?_,fun i =>
    (hidden_above_log d e i hb ht hv hN ν p).trans (and_iff_right hp)⟩
  apply (pool_detection _ _ iid (fun _ => Integrable.of_finite)
    (fun _ => Integrable.of_finite) (fun _ _ => Signal.memLp _ _) hb ht.scale
    (fun j => hv (some j)) hv hN ν p).mpr
  have hd := (tendsto_log_atTop.comp (tendsto_natCast_atTop_iff (R := ℝ) |>.mpr hN))
    |>.atTop_div_const (Nat.cast_pos.mpr (Gate.order_pos ν p ν))
  refine ⟨hp,?_⟩
  rintro (_|j)
  · exact (ht.cover_iff _ _ (fun j => by simp only [Function.comp_apply,loss])
      (hd.eventually_ge_atTop 0)).mpr (.inl (midpoint_cancels d e))
  exact Covers.member _ _ (j := j) rfl b hd

end Excursion

end Rati.SLT.NormalCrossing
