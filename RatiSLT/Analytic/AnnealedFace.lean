/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MomentExpansion
import RatiSLT.Analytic.EmpiricalFace
import RatiSLT.Analytic.Margins

/-!
# Posterior transitions at every radial order

The extensive fit, prior weight and exact population integral set
the reference weights. They may have a deterministic drift at the
observation scale. Basins outside the leading face can contribute to
this drift. No independence of the basins is assumed.

For a finite family, tightness of an empirical readout at scale
β^(k/2) is equivalent to the cancellation of all lower orders.
At that scale its limit is the sum of the drift and a homogeneous
polynomial of the joint Gaussian field. We give the exact criterion
for convergence to a constant and a cutoff law in the other case.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Coexistence

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {I X Ω : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  {b H : ℕ × Ω → ℝ} {d : ℕ × Ω → I → ℝ}
  {c a δ u : I → ℝ} {k : ℕ} {r : ℝ}

section Signed

/-- Numerator with the exact local population integrals removed. -/
def signed (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (c : I → ℝ) (x : ℕ × Ω) :=
  ∑ i, c i * (D i).factor Xs b x

/-- Natural scale of a homogeneous degree-k response. -/
def scale (b : ℕ × Ω → ℝ) (k : ℕ) (x : ℕ × Ω) := (√(b x))^k

theorem scale_pos (hb : MomentWindow (inProbability P) b k) (j : ℕ) :
    ∀ᶠ x in inProbability P, 0 < scale b j x :=
  hb.pos.mono fun _ hx => pow_pos (sqrt_pos.mpr hx) j

theorem scale_small (hb : MomentWindow (inProbability P) b k) {j : ℕ} (hj : 0 < j) :
    Tendsto (scale b j) (inProbability P) (𝓝 0) := by
  have ht := hb.root.pow j
  rw [zero_pow hj.ne'] at ht
  exact ht

theorem polynomial_sum (A : ∀ i, (D i).Atlas) (c : I → ℝ) (k : ℕ) (s : ℝ) (z : ChartSpace A)
    (hz : ∀ j < k, moment A c j z = 0) :
    (∑ i, c i * (A i).polynomial k s (z i)) = s^k * (moment A c k z / k.factorial) := by
  simp only [Atlas.polynomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (j) : (∑ i, c i * (s^j / j.factorial * (A i).radialMoment (z i) j)) =
      s^j / j.factorial * moment A c j z := by
    rw [moment, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [he]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
    rw [hz j (Finset.mem_range.mp hj), mul_zero]]
  ring

variable (hiid : IsIIDSample q Xs P) (hb : MomentWindow (inProbability P) b k)

include hiid hb

theorem signed_expansion (hc : ∀ j < k, Vanishes A c j) :
    Tendsto (fun x => signed D Xs b c x / scale b k x -
      moment A c k (fields A Xs x.1 x.2) / k.factorial) (inProbability P) (𝓝 0) := by
  have he : ∀ᵐ ω ∂P, ∀ j < k, ∀ n, moment A c j (fields A Xs n ω) = 0 :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => (hc j hj).sample hiid
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    ((A i).empirical_expansion hiid hb).const_mul (c i)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [scale_pos hb k, eventually_of_ae (p := fun x =>
    ∀ j < k, moment A c j (fields A Xs x.1 x.2) = 0)
    (.of_forall fun n => he.mono fun _ h j hj => h j hj n)] with x hx hh
  have hu := polynomial_sum A c k (√(b x)) (fields A Xs x.1 x.2) hh
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib]
  rw [signed, sub_div]
  congr 1
  unfold scale at hx
  rw [div_eq_iff hx.ne', mul_comm _ ((√(b x))^k)]
  exact hu

omit hb in
theorem vanish_empirical (h : ChartLaw A Xs P μ) :
    Tendsto (fun x : ℕ × Ω => moment A c k (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0) ↔ Vanishes A c k := by
  have ht := h.limit.continuous_comp (continuous_moment A c k)
  exact (Blocks.deterministic ht 0).trans (vanishes_iff h hiid).symm

omit hiid hb in
theorem moment_tight (h : ChartLaw A Xs P μ) (c : I → ℝ) (k : ℕ) :
    Tight P (fun x => moment A c k (fields A Xs x.1 x.2)) :=
  Tight.of_law (Z := moment A c k)
    (h.limit.continuous_comp (g := moment A c k) (continuous_moment A c k))

/-- Testing at one scale is enough to detect every cancellation below
it. In particular an assumed rate cannot conceal a lower-order signal. -/
theorem signed_tight_iff (h : ChartLaw A Xs P μ) :
    Tight P (fun x => signed D Xs b c x / scale b k x) ↔ ∀ j < k, Vanishes A c j := by
  constructor
  · intro ht j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hh := signed_expansion (A := A) (c := c) hiid (hb.down hj.le)
        (fun i hi => ih i hi (hi.trans hj))
      have hf : Tendsto (fun x => signed D Xs b c x / scale b j x)
          (inProbability P) (𝓝 0) := by
        refine (ht.mul_vanishing (scale_small hb (Nat.sub_pos_of_lt hj))).congr' ?_
        filter_upwards [hb.pos] with x hx
        simp only [scale, pow_sub₀ _ (sqrt_pos.mpr hx).ne' hj.le]
        field_simp
      rw [← vanish_empirical hiid h]
      simpa only [sub_sub_cancel, sub_zero, zero_mul,
        div_mul_cancel₀ _ (by positivity : (j.factorial : ℝ) ≠ 0)] using
          (hf.sub hh).mul_const (j.factorial : ℝ)
  intro hc
  have ht := Tight.of_tendsto_zero (signed_expansion hiid hb hc)
  exact (ht.add ((moment_tight h c k).div_const
    (by positivity : 0 < (k.factorial : ℝ)))).congr (.of_forall fun _ => sub_add_cancel _ _)

end Signed

/-- A population weight including the empirical reference fit.
The common log scale H is arbitrary and cancels exactly. -/
def referenceWeight (D : I → Basin q) (Xs : ℕ → Ω → X) (b H : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (x : ℕ × Ω) (i : I) :=
  exp (H x - b x * (x.1 * (D i).fit Xs x) - d x i) * (D i).population (x.1 * b x)

/-- Reference weights at the target scale. A zero base weight can
still have a nonzero first-order contribution. -/
structure Balance (D : I → Basin q) (Xs : ℕ → Ω → X) (P : Measure Ω) [IsProbabilityMeasure P]
    (b H : ℕ × Ω → ℝ) (d : ℕ × Ω → I → ℝ) (k : ℕ) (a δ : I → ℝ) : Prop where
  mass : 0 < ∑ i, a i
  rate : ∀ i, Tendsto (fun x => (referenceWeight D Xs b H d x i - a i) / scale b k x)
    (inProbability P) (𝓝 (δ i))

def weight (D : I → Basin q) (Xs : ℕ → Ω → X) (b H : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (x : ℕ × Ω) (i : I) :=
  referenceWeight D Xs b H d x i * (D i).factor Xs b x

def total (D : I → Basin q) (Xs : ℕ → Ω → X) (b H : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (x : ℕ × Ω) := ∑ i, weight D Xs b H d x i

/-- The centering r is allowed to be arbitrary. A wrong center
is detected by the order-zero test. -/
def contrast (a u : I → ℝ) (r : ℝ) (i : I) := (u i - r) * a i

def adjustment (D : I → Basin q) (Xs : ℕ → Ω → X) (b H : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (k : ℕ) (a u : I → ℝ) (r : ℝ) (x : ℕ × Ω) :=
  ∑ i, (u i - r) * ((referenceWeight D Xs b H d x i - a i) / scale b k x) *
    (D i).factor Xs b x

def drift (δ u : I → ℝ) (r : ℝ) := ∑ i, contrast δ u r i

omit [Fintype I] [MeasurableSpace Ω] in
theorem weight_eq {x : ℕ × Ω} (hv : ∀ i, (D i).Valid Xs x)
    (b H : ℕ × Ω → ℝ) (d : ℕ × Ω → I → ℝ) (i : I) :
    weight D Xs b H d x i = exp (H x) *
      exp (-((energies D (b x) Xs x + d x) i)) := by
  rw [weight, referenceWeight, factor, mul_assoc,
    mul_div_cancel₀ _ ((D i).population_pos _).ne', Pi.add_apply, energies, (hv i).energy_identity,
    ← exp_add, show H x - b x * (x.1 * (D i).fit Xs x) - d x i =
      H x + -(b x * (x.1 * (D i).fit Xs x) + d x i) by ring]
  rw [← exp_log ((hv i).positive (b x)), ← exp_add]
  congr 1
  rw [log_exp]
  ring

variable [Nonempty I]

omit [MeasurableSpace Ω] in
theorem total_pos {x : ℕ × Ω} (hv : ∀ i, (D i).Valid Xs x)
    (b H : ℕ × Ω → ℝ) (d : ℕ × Ω → I → ℝ) : 0 < total D Xs b H d x := by
  simp only [total, weight_eq hv, ← Finset.mul_sum]
  exact mul_pos (exp_pos _) (partition_pos _)

omit [MeasurableSpace Ω] in
theorem empirical_eq {x : ℕ × Ω} (hv : ∀ i, (D i).Valid Xs x)
    (b H : ℕ × Ω → ℝ) (d : ℕ × Ω → I → ℝ) (i : I) :
    empirical D Xs b d x.1 x.2 i = weight D Xs b H d x i / total D Xs b H d x := by
  simp only [total, weight_eq hv, ← Finset.mul_sum,
    mul_div_mul_left _ _ (exp_pos (H x)).ne', empirical, posterior_apply]

def scaled (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (k : ℕ) (u : I → ℝ) (r : ℝ) (x : ℕ × Ω) :=
  (read u (empirical D Xs b d x.1 x.2) - r) / scale b k x

omit [MeasurableSpace Ω] in
theorem accounting {x : ℕ × Ω} (hv : ∀ i, (D i).Valid Xs x)
    (b H : ℕ × Ω → ℝ) (d : ℕ × Ω → I → ℝ) (k : ℕ) (a u : I → ℝ) (r : ℝ) :
    scaled D Xs b d k u r x * total D Xs b H d x =
      signed D Xs b (contrast a u r) x / scale b k x + adjustment D Xs b H d k a u r x := by
  rw [scaled, div_mul_eq_mul_div, sub_mul, read, Finset.sum_mul]
  simp only [empirical_eq hv b H d, mul_assoc, div_mul_cancel₀ _ (total_pos hv b H d).ne']
  rw [total, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, signed, Finset.sum_div,
    adjustment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold weight contrast
  ring

namespace Balance

variable (h : Balance D Xs P b H d k a δ) (hiid : IsIIDSample q Xs P)
  (hb : MomentWindow (inProbability P) b k) (hk : 0 < k)

include h hb

include hk in
omit [Nonempty I] [IsProbabilityMeasure q] in
theorem reference_limit (i : I) :
    Tendsto (fun x => referenceWeight D Xs b H d x i) (inProbability P) (𝓝 (a i)) := by
  have ht := ((h.rate i).mul (scale_small hb hk)).add_const (a i)
  rw [mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [scale_pos hb k] with x hx
  rw [div_mul_cancel₀ _ hx.ne', sub_add_cancel]

include hiid

omit [Nonempty I] in
theorem adjustment_limit (A : ∀ i, (D i).Atlas) (u : I → ℝ) (r : ℝ) :
    Tendsto (adjustment D Xs b H d k a u r) (inProbability P) (𝓝 (drift δ u r)) := by
  unfold adjustment drift
  refine tendsto_finsetSum _ fun i _ => ?_
  simpa only [mul_one, contrast] using (((h.rate i).const_mul (u i - r)).mul
    ((A i).factor_limit hiid hb.zero hb.scale))

include hk

omit [Nonempty I] in
theorem total_limit (A : ∀ i, (D i).Atlas) :
    Tendsto (total D Xs b H d) (inProbability P) (𝓝 (∑ i, a i)) := by
  unfold total weight
  refine tendsto_finsetSum _ fun i _ => ?_
  simpa only [mul_one] using (h.reference_limit hb hk i).mul
    ((A i).factor_limit hiid hb.zero hb.scale)

omit h hb hk [Nonempty I] [Fintype I] [IsProbabilityMeasure q] in
theorem valid [Finite I] (D : I → Basin q) : ∀ᶠ x in inProbability P, ∀ i, (D i).Valid Xs x :=
  eventually_of_ae (.of_forall fun n => ae_all_iff.mpr fun i =>
    ((D i).ae_valid hiid).mono fun _ ht => ht n)

omit h hiid hb hk [Nonempty I] in
private theorem bounded {f : ℕ × Ω → ℝ} {y : ℝ} (ht : Tendsto f (inProbability P) (𝓝 y)) :
    Tight P f := Tight.bounded (ht.abs.eventually_le_const (lt_add_one _))

variable (g : ChartLaw A Xs P μ)
include g

/-- All lower moments are necessary, even when some reference
weights vanish and the prior changes with the data. -/
theorem tight_iff :
    Tight P (scaled D Xs b d k u r) ↔ ∀ j < k, Vanishes A (contrast a u r) j := by
  have hz := h.total_limit hiid hb hk A
  have ha := bounded (h.adjustment_limit hiid hb A u r)
  rw [← signed_tight_iff hiid hb g]
  constructor
  · intro ht
    refine ((ht.mul (bounded hz)).sub ha).congr ?_
    filter_upwards [valid hiid D] with x hv
    rw [accounting hv b H d k a u r, add_sub_cancel_right]
  intro ht
  refine ((ht.add ha).mul (bounded (hz.inv₀ h.mass.ne'))).congr ?_
  filter_upwards [valid hiid D] with x hv
  rw [← accounting hv, mul_inv_cancel_right₀ (total_pos hv b H d).ne']

/-- The centered Gaussian polynomial plus the finite weight drift,
both divided by the total leading mass. -/
def limit (A : ∀ i, (D i).Atlas) (a δ u : I → ℝ) (r : ℝ) (k : ℕ) (z : ChartSpace A) :=
  (moment A (contrast a u r) k z / k.factorial + drift δ u r) / ∑ i, a i

omit h hiid hb hk g [Nonempty I] in
theorem continuous_limit (A : ∀ i, (D i).Atlas) (a δ u : I → ℝ) (r : ℝ) (k : ℕ) :
    Continuous (limit A a δ u r k) :=
  (((continuous_moment _ _ _).div_const _).add continuous_const).div_const _

omit h hiid hb hk g [Nonempty I] in
theorem arc_limit (A : ∀ i, (D i).Atlas) (a δ u : I → ℝ) (r : ℝ) (k : ℕ) :
    Rotation.AlongArcs (limit A a δ u r k) := by
  intro x y t ht
  exact (((arc_moment A (contrast a u r) k x y t ht).div_const).add analyticAt_const).div_const

theorem track (hc : ∀ j < k, Vanishes A (contrast a u r) j) :
    Tendsto (fun x => scaled D Xs b d k u r x - limit A a δ u r k (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0) := by
  have hz := (h.total_limit hiid hb hk A).sub_const (∑ i, a i)
  have ha := (h.adjustment_limit hiid hb A u r).sub_const (drift δ u r)
  rw [sub_self] at hz ha
  have ht := (h.tight_iff hiid hb hk g).mpr hc
  have he := (((signed_expansion hiid hb hc).add ha).sub (ht.mul_vanishing hz)).div_const
    (∑ i, a i)
  rw [add_zero, sub_zero, zero_div] at he
  refine he.congr' ?_
  filter_upwards [valid hiid D] with x hv
  rw [sub_add_sub_comm, ← accounting hv, limit]
  have := h.mass
  field_simp
  ring

omit h hiid hb hk g [Nonempty I] in
theorem at_zero (A : ∀ i, (D i).Atlas) (a δ u : I → ℝ) (r : ℝ) (hk : 0 < k) :
    limit A a δ u r k 0 = drift δ u r / ∑ i, a i := by
  have he : moment A (contrast a u r) k 0 = 0 := by
    simpa only [zero_smul, zero_pow hk.ne', zero_mul] using
      moment_smul A (contrast a u r) k 0 0
  rw [limit, he, zero_div, zero_add]

omit hb [Nonempty I] in
theorem limit_iff :
    (∀ᵐ z ∂μ, limit A a δ u r k z = limit A a δ u r k 0) ↔
      Vanishes A (contrast a u r) k := by
  rw [at_zero _ _ _ _ _ hk, vanishes_iff g hiid]
  have hp : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [limit, div_left_inj₀ h.mass.ne', add_eq_right, div_eq_zero_iff, or_iff_left hp]

omit hb [Nonempty I] in
theorem density :
    μ.map (limit A a δ u r k) ≪ volume ↔ ¬ Vanishes A (contrast a u r) k := by
  rw [g.density_iff_nonconstant (continuous_limit _ _ _ _ _ _) (arc_limit _ _ _ _ _ _),
    h.limit_iff hiid hk g]

omit g in
/-- Full converse through the kth moment. The condition is independent
of the particular joint Gaussian realization. -/
theorem deterministic_iff (A : ∀ i, (D i).Atlas) (y : ℝ) :
    Tendsto (scaled D Xs b d k u r) (inProbability P) (𝓝 y) ↔
      (∀ j ≤ k, Vanishes A (contrast a u r) j) ∧ y = drift δ u r / ∑ i, a i := by
  obtain ⟨μ, hμ, g⟩ := chart_law A hiid
  have hc := continuous_limit A a δ u r k
  have he := Blocks.deterministic (g.limit.continuous_comp (g := limit A a δ u r k) hc) y
  change Tendsto (fun x : ℕ × Ω => limit A a δ u r k (fields A Xs x.1 x.2))
    (inProbability P) (𝓝 y) ↔ ∀ᵐ z ∂μ, limit A a δ u r k z = y at he
  rw [g.deterministic_iff hc, h.limit_iff hiid hk g, at_zero _ _ _ _ _ hk] at he
  constructor
  · intro ht
    have hl := (h.tight_iff hiid hb hk g).mp (bounded ht)
    have hz := ht.sub (h.track hiid hb hk g hl)
    simp only [sub_zero, sub_sub_cancel] at hz
    obtain ⟨hv, hy⟩ := he.mp hz
    exact ⟨fun j hj => hj.eq_or_lt.elim (fun hh => hh.symm ▸ hv) (hl j), hy⟩
  rintro ⟨hv, hy⟩
  have ht := (h.track hiid hb hk g (fun j hj => hv j hj.le)).add (he.mpr ⟨hv k le_rfl, hy⟩)
  simpa only [sub_add_cancel, zero_add] using ht

variable (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
  (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)

include hm hd

omit h hb hk g [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable (k : ℕ) (u : I → ℝ) (r : ℝ) (n : ℕ) :
    AEMeasurable (fun ω => scaled D Xs b d k u r (n, ω)) P :=
  (((continuous_read u).measurable.comp_aemeasurable
    (Window.measurable hiid hm hd n)).sub_const _).div ((hm n).sqrt.pow_const _)

theorem law (hc : ∀ j < k, Vanishes A (contrast a u r) j) :
    TendstoInDistribution (fun n ω => scaled D Xs b d k u r (n, ω)) atTop
      (limit A a δ u r k) (fun _ => P) μ := by
  have ht := g.limit.continuous_comp (continuous_limit A a δ u r k)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    (tendsto_inProbability_iff.mp (h.track hiid hb hk g hc)) (measurable hiid hm hd k u r)

theorem uniform (hc : First A (contrast a u r) k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, |P.real {ω | scaled D Xs b d k u r (n, ω) ≤ t} -
      cdf (μ.map (limit A a δ u r k)) t| < ε :=
  uniform_cdf (h.law hiid hb hk g hm hd hc.lower)
    (fun t => (h.density hiid hk g).mpr hc.visible (measure_singleton t)) hε

end Balance

namespace Balance

/-- Normalize at the population integral. The supplied target weights
are unnormalized and may be on arbitrarily different pole types. -/
def exactCharge (D : I → Basin q) (b : ℕ × Ω → ℝ) (a : I → ℝ) (x : ℕ × Ω) (i : I) :=
  log ((D i).population (x.1 * b x)) - log (a i)

/-- A correction involving only the leading pole types. -/
def poleCharge (D : I → Basin q) (b : ℕ × Ω → ℝ) (v : I → ℝ) (x : ℕ × Ω) (i : I) :=
  v i + log (laplaceScale (D i).lam (D i).m (x.1 * b x))

def fitCost (B : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  b x * (x.1 * B.fit Xs x)

omit [MeasurableSpace Ω] [Nonempty I] [Fintype I] in
theorem price (D : I → Basin q) (v : I → ℝ) (i : I) :
    base D univ 1 v i = exp (-v i) * (D i).amplitude := by
  rw [base, Gibbs.weight, ite_eq_left (mem_univ i), log_one, mul_zero, zero_sub,
    sub_neg_eq_add, exp_add, exp_log (D i).amplitude_pos]

omit [Nonempty I] [Fintype I] [IsProbabilityMeasure P] in
theorem exactCharge_measurable (D : I → Basin q) (a : I → ℝ)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (i : I) (n : ℕ) :
    AEMeasurable (fun ω => exactCharge D b a (n, ω) i) P := by
  have hc : Measurable (D i).population := (D i).population_antitone.measurable
  exact (hc.comp_aemeasurable ((hm n).const_mul n)).log.sub_const _

omit [Nonempty I] [Fintype I] [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem poleCharge_measurable (D : I → Basin q) (v : I → ℝ)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (i : I) (n : ℕ) :
    AEMeasurable (fun ω => poleCharge D b v (n, ω) i) P := by
  have hc : Measurable (laplaceScale (D i).lam (D i).m) := by
    unfold laplaceScale
    fun_prop
  exact (hc.comp_aemeasurable ((hm n).const_mul n)).log.const_add _

variable (hiid : IsIIDSample q Xs P)
  (hr : ∀ i j, (D i).reference =ᵐ[q] (D j).reference)

include hiid hr

/-- Exact population normalization works at all orders, including
when the true law is outside each model. -/
theorem exact_weights (b : ℕ × Ω → ℝ) (j : I) (k : ℕ) (ha : ∀ i, 0 < a i) :
    Balance D Xs P b (fitCost (D j) Xs b) (exactCharge D b a) k a 0 where
  mass := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  rate i := by
    refine tendsto_const_nhds.congr' ?_
    refine eventually_of_ae (.of_forall fun n => ?_)
    filter_upwards [Window.fit_agrees hiid (hr j i)] with ω hω
    rw [referenceWeight, fitCost, hω n, sub_self, exactCharge, zero_sub, neg_sub,
      exp_sub, exp_log (ha i), exp_log ((D i).population_pos _),
      div_mul_cancel₀ _ ((D i).population_pos _).ne', sub_self, zero_div, Pi.zero_apply]

/-- Pole normalization costs one extra order of precision.
There is no dependence on the unknown amplitude in the charges. -/
theorem pole_weights (hb : MomentWindow (inProbability P) b (k + 1)) (j : I) (v : I → ℝ) :
    Balance D Xs P b (fitCost (D j) Xs b) (poleCharge D b v) k (base D univ 1 v) 0 where
  mass := base_pos D univ_nonempty _ _
  rate i := by
    obtain ⟨E⟩ := (D i).has_atlas
    obtain ⟨C, _, he⟩ := E.unit_rate
    let t (x : ℕ × Ω) := x.1 * b x
    let L (x : ℕ × Ω) := laplaceScale (D i).lam (D i).m (t x)
    let e (x : ℕ × Ω) := (D i).population (t x) / L x - (D i).amplitude
    have ht : Tight P (fun x => e x * log (t x)) := by
      apply Tight.bounded (K := C)
      filter_upwards [hb.scale.eventually he, hb.scale.eventually_gt_atTop 1] with x hx hl
      rw [← E.amplitude_eq] at hx
      rw [abs_mul, abs_of_pos (log_pos hl)]
      exact (le_div_iff₀ (log_pos hl)).mp hx
    have hp := hb.precision
    rw [Nat.add_sub_cancel] at hp
    have hv := (ht.mul_vanishing hp.inv_tendsto_atTop).const_mul (exp (-v i))
    rw [mul_zero] at hv
    refine hv.congr' ?_
    filter_upwards [hb.pos, hb.scale.eventually_gt_atTop 1,
      eventually_of_ae (p := fun x => (D j).fit Xs x = (D i).fit Xs x)
        (.of_forall fun n => (Window.fit_agrees hiid (hr j i)).mono fun _ hh => hh n)]
      with x hx hl hf
    have hL : 0 < L x := laplaceScale_pos hl
    have hlog : 0 < log (t x) := log_pos hl
    rw [referenceWeight, fitCost, hf, sub_self, poleCharge, zero_sub, neg_add,
      exp_add, exp_neg (log _), exp_log hL, price]
    change exp (-v i) * (e x * log (t x) * ((√(b x))^k * log (t x))⁻¹) = _
    unfold e scale
    field_simp
    ring

omit hiid hr [IsProbabilityMeasure q] [Nonempty I] in
/-- Common rescalings of every basin prior disappear exactly. -/
theorem common_shift (h : Balance D Xs P b H d k a δ) (z : ℕ × Ω → ℝ) :
    Balance D Xs P b (H + z) (fun x i => d x i + z x) k a δ where
  mass := h.mass
  rate i := (h.rate i).congr fun x => by
    rw [referenceWeight, referenceWeight, Pi.add_apply]
    congr 4
    ring

/-- When all pole types match, ordinary fixed prior weights already
give the same limit. -/
theorem fixed (hb : MomentWindow (inProbability P) b (k + 1))
    (j : I) (v : I → ℝ)
    (hl : ∀ i, (D i).lam = (D j).lam) (hm : ∀ i, (D i).m = (D j).m) :
    ∃ H, Balance D Xs P b H (fun _ => v) k (base D univ 1 v) 0 := by
  have h := (pole_weights hiid hr hb j v).common_shift
    (fun x => -log (laplaceScale (D j).lam (D j).m (x.1 * b x)))
  refine ⟨fitCost (D j) Xs b + (fun x =>
    -log (laplaceScale (D j).lam (D j).m (x.1 * b x))), ?_⟩
  simpa only [poleCharge, hl, hm, add_neg_cancel_right] using h

end Balance
end Rati.SLT.Phase.Basin.Coexistence
