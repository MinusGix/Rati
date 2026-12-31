/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Settlement
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Trading from one visible pair on an iid stream

Which reference wins may fluctuate on a square-root scale. A local
singularity can contribute at its characteristic rate with probability
bounded away from zero without furnishing an unconditional two-sided
rate. Nevertheless a *single* visible pair can force almost sure
unbounded settled gains.

We prove the Hewitt–Savage zero-one argument for outer probability.
A measurable hull of a permutation-invariant event is approximated
in measure by a finite cylinder. Swapping in a disjoint block yields
an independent copy, and the original event lies inside both cylinders
up to two small errors. This needs no completion hypothesis. We apply
it to convergence of the discount series, invariant because any finite
permutation preserves every sufficiently late empirical integral.

No assumption on how disjoint sample sizes are coupled is hidden in
the argument. In particular, each date may use the entire observed
prefix. The conclusion transfers from the canonical product back to
any realization of the iid sample.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Real Set ProbabilityTheory SingularLearningTheory
open scoped ENNReal symmDiff

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]

namespace Stream

/-- Law of a whole iid sample. -/
abbrev law (q : Measure X) := Measure.infinitePi fun _ : ℕ => q

def obs (i : ℕ) (ω : ℕ → X) := ω i

theorem iid (q : Measure X) [IsProbabilityMeasure q] : IsIIDSample q obs (law q) where
  measurePreserving i := measurePreserving_eval_infinitePi (fun _ => q) i
  indep := iIndepFun_infinitePi (X := fun _ => id) (P := fun _ => q)
    (fun _ => measurable_id)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem preserving {Xs : ℕ → Ω → X} (hiid : IsIIDSample q Xs P) :
    MeasurePreserving (fun ω i => Xs i ω) P (law q) where
  measurable := Measurable.of_eval fun i => (hiid.measurePreserving i).measurable
  map_eq := by
    rw [hiid.indep.map_fun_eq_infinitePi_map fun i => (hiid.measurePreserving i).measurable]
    simp only [(hiid.measurePreserving _).map_eq, law]

/-- A permutation fixing all coordinates from date `k` on. -/
def FixesTail (e : Equiv.Perm ℕ) (k : ℕ) := ∀ i, k ≤ i → e i = i

private theorem move_off (I : Finset ℕ) :
    ∃ e : Equiv.Perm ℕ, (∃ k, FixesTail e k) ∧ Disjoint I (I.image e) := by
  let k := I.sup id + 1
  have hi (i) (h : i ∈ I) : i < k := Nat.lt_succ_of_le (Finset.le_sup (f := id) h)
  let f (i : ℕ) := if i < k then i + k else if i < 2*k then i - k else i
  have hinv : Function.Involutive f := by
    intro i
    dsimp only [f]
    split_ifs <;> omega
  let e := hinv.toPerm
  refine ⟨e, ⟨2*k, fun i h => ?_⟩, Finset.disjoint_left.mpr ?_⟩
  · change f i = i
    dsimp only [f]
    split_ifs <;> omega
  · intro i h₁ h₂
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h₂
    have h : f j < k := hi _ h₁
    simp only [f, ite_eq_left (hi _ hj)] at h
    omega

private theorem perm_preserving (e : Equiv.Perm ℕ) :
    MeasurePreserving (fun ω : ℕ → X => ω ∘ e) (law q) (law q) :=
  preserving (Xs := fun i => obs (e i)) ⟨fun i => (iid q).measurePreserving (e i),
    (iid q).indep.precomp e.injective⟩

private theorem copy (C : Set (ℕ → X)) (hc : C ∈ measurableCylinders (fun _ => X)) :
    ∃ e : Equiv.Perm ℕ, (∃ k, FixesTail e k) ∧
      (law q).real (C ∩ (fun ω => ω ∘ e) ⁻¹' C) = (law q).real C * (law q).real C := by
  obtain ⟨I, S, hs, rfl⟩ := (mem_measurableCylinders _).mp hc
  obtain ⟨e, he, hd⟩ := move_off I
  refine ⟨e, he, ?_⟩
  let T (y : I.image e → X) (i : I) := y ⟨e i, Finset.mem_image_of_mem _ i.property⟩
  have hm : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  have hi := (iid q).indep.indepFun_finset I _ hd
    (fun i => ((iid q).measurePreserving i).measurable)
  have h : law q (cylinder I S ∩ (fun ω => ω ∘ e) ⁻¹' cylinder I S) =
      law q (cylinder I S) * law q ((fun ω => ω ∘ e) ⁻¹' cylinder I S) :=
    hi.measure_inter_preimage_eq_mul S (T ⁻¹' S) hs (hm hs)
  rw [(perm_preserving e).measure_preimage (hs.cylinder I).nullMeasurableSet] at h
  simp only [measureReal_def, h, ENNReal.toReal_mul]

/-- Hewitt–Savage for outer probability. We need only forward closure
under finitely supported coordinate permutations, with no measurability
hypothesis even on the invariant event. -/
theorem zero_one (q : Measure X) [IsProbabilityMeasure q] (S : Set (ℕ → X))
    (hinv : ∀ (e : Equiv.Perm ℕ) (k : ℕ), FixesTail e k → ∀ ω ∈ S, ω ∘ e ∈ S) :
    law q S = 0 ∨ law q S = 1 := by
  let μ := law q
  let A := toMeasurable μ S
  have ha : MeasurableSet A := measurableSet_toMeasurable _ _
  have hsa : S ⊆ A := subset_toMeasurable _ _
  have hμ : μ.real A = μ.real S := by rw [measureReal_def, measureReal_def, measure_toMeasurable]
  have hle : μ.real S ≤ μ.real S * μ.real S := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hC : ∃ D : Set (Set (ℕ → X)), D.Countable ∧
        D ⊆ measurableCylinders (fun _ => X) ∧ μ (⋃₀ D)ᶜ = 0 :=
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
        (univ_mem_measurableCylinders _), by simp⟩
    obtain ⟨C, hc, he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      isSetRing_measurableCylinders hC generateFrom_measurableCylinders.symm ha
      (ENNReal.ofReal_pos.mpr (show 0 < ε / 4 by positivity))
    have hm : MeasurableSet C := by
      obtain ⟨I, T, ht, rfl⟩ := (mem_measurableCylinders _).mp hc
      exact ht.cylinder I
    have hd : μ.real (C ∆ A) ≤ ε / 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) he.le
    have h₁ : μ.real C ≤ μ.real S + ε / 4 := by
      rw [← hμ]
      refine (measureReal_mono ?_).trans
        ((measureReal_union_le _ _).trans (add_le_add le_rfl hd))
      exact fun ω h => or_iff_not_imp_left.mpr fun e => mem_symmDiff.mpr (.inl ⟨h, e⟩)
    obtain ⟨e, ⟨k, hk⟩, hi⟩ := copy (q := q) C hc
    let f := fun ω : ℕ → X => ω ∘ e
    have h₂ : μ.real S ≤ μ.real C * μ.real C + (ε / 4 + ε / 4) := by
      have hd' : μ.real (f ⁻¹' (C ∆ A)) ≤ ε / 4 :=
        ((perm_preserving e).measureReal_preimage (hm.symmDiff ha).nullMeasurableSet).le.trans hd
      refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
        (add_le_add hi.le ((measureReal_union_le _ _).trans (add_le_add hd hd'))))
      intro ω hω
      by_cases h : ω ∈ C
      · by_cases h' : f ω ∈ C
        · exact .inl ⟨h,h'⟩
        · exact .inr (.inr (mem_symmDiff.mpr (.inr ⟨hsa (hinv e k hk ω hω), h'⟩)))
      · exact .inr (.inl (mem_symmDiff.mpr (.inr ⟨hsa hω, h⟩)))
    have h₃ : μ.real C * μ.real C - μ.real S * μ.real S ≤ ε / 4 * 2 := by
      rw [← sq, ← sq, sq_sub_sq, mul_comm]
      refine mul_le_mul (by linarith) ?_
        (add_nonneg measureReal_nonneg measureReal_nonneg) (by positivity)
      rw [← one_add_one_eq_two]
      exact add_le_add measureReal_le_one measureReal_le_one
    linarith
  rcases eq_or_ne (μ.real S) 0 with h | h
  · exact .inl ((measureReal_eq_zero_iff).mp h)
  have hh := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  have h₁ : 1 ≤ μ.real S := (mul_le_mul_iff_right₀ hh).mp (by simpa only [mul_one] using hle)
  right
  rw [← ofReal_measureReal (μ := law q), le_antisymm measureReal_le_one h₁,
    ENNReal.ofReal_one]

/-- A statistic of the unordered first `n` observations. The condition
allows arbitrary continuations of both prefixes. -/
def Symmetric {V : Type*} (Y : ℕ × (ℕ → X) → V) : Prop :=
  ∀ n (e : Equiv.Perm ℕ), FixesTail e n → ∀ ω ω' : ℕ → X,
    (∀ i < n, ω i = ω' (e i)) → Y (n, ω) = Y (n, ω')

omit [MeasurableSpace X] in
theorem Symmetric.prefix {V : Type*} {Y : ℕ × (ℕ → X) → V} (h : Symmetric Y)
    {n : ℕ} {ω ω' : ℕ → X} (he : ∀ i < n, ω i = ω' i) : Y (n, ω) = Y (n, ω') :=
  h n (Equiv.refl _) (fun _ _ => rfl) ω ω' he

/-- Permuting the data in a finite block leaves all later prices
unchanged, hence preserves summability. -/
theorem Symmetric.summable_null {Y : ℕ × (ℕ → X) → ℝ} (h : Symmetric Y)
    (hp : (law q).real {ω | Summable fun n => Y (n, ω)} < 1) :
    ∀ᵐ ω ∂law q, ¬ Summable (fun n => Y (n, ω)) := by
  rw [ae_iff]
  simp only [not_not]
  refine (zero_one q _ ?_).resolve_right ?_
  · intro e k hk ω hw
    apply (summable_congr_atTop (f₁ := fun n => Y (n, ω ∘ e))
      (g₁ := fun n => Y (n, ω)) ?_).mpr hw
    filter_upwards [eventually_ge_atTop k] with n hn
    exact h n e (fun i hi => hk i (hn.trans hi)) _ _ (fun _ _ => rfl)
  intro he
  rw [measureReal_def, he, ENNReal.toReal_one] at hp
  exact lt_irrefl _ hp

omit [MeasurableSpace X] in
private theorem FixesTail.mem {e : Equiv.Perm ℕ} {n : ℕ} (he : FixesTail e n)
    {i : ℕ} (hi : i ∈ Finset.range n) : e i ∈ Finset.range n := by
  rw [Finset.mem_range] at *
  by_contra! h
  have hid := e.injective (he _ h)
  exact hi.not_ge (hid ▸ h)

omit [MeasurableSpace X] in
theorem sum_symmetric (f : X → ℝ) :
    Symmetric (fun x => ∑ i ∈ Finset.range x.1, f (x.2 i)) := by
  intro n e he ω ω' h
  have hs : FixesTail e.symm n := fun i hi => e.injective (by rw [e.apply_symm_apply, he i hi])
  exact Finset.sum_nbij' e e.symm (fun _ => he.mem) (fun _ => hs.mem)
    (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.apply_symm_apply _)
    (fun i hi => congrArg f (h i (Finset.mem_range.mp hi)))

omit [MeasurableSpace X] in
/-- Evidence only reads the prefix, symmetrically, for arbitrary
likelihoods, dimensions, regions and priors. -/
theorem evidence_eq {d : ℕ} (p : (Fin d → ℝ) → X → ℝ)
    (W : Set (Fin d → ℝ)) (φ : (Fin d → ℝ) → ℝ) (β : ℝ) :
    Symmetric (fun x => evidence p W φ β obs x.1 x.2) := by
  intro n e he ω ω' h
  have hl (w : Fin d → ℝ) : empiricalNegativeLogLikelihood p obs n ω w =
      empiricalNegativeLogLikelihood p obs n ω' w := by
    unfold empiricalNegativeLogLikelihood
    congr 2
    exact sum_symmetric (fun x => log (p w x)) n e he ω ω' h
  simp only [evidence, hl]

omit [IsProbabilityMeasure q] in
/-- In particular the statistic can use different experiments and
temperatures on different dates. -/
theorem energies {I : Type*} (D : ℕ → I → Basin q) (β : ℕ → ℝ) :
    Symmetric (fun x => Basin.energies (D x.1) (β x.1) obs x) := by
  intro n e he ω ω' h
  funext i
  exact congrArg (fun z => -log z) (evidence_eq _ _ _ _ n e he ω ω' h)

/-! ## Sharpness of the one-sided implication

Can a summable order in probability suffice in reverse, at least for
symmetric prefix statistics that converge to zero on *every* path?
For any summable baseline in the unit interval, even demands as small
as one share a day can earn unbounded settled gains. A single rare
observation forces an entire block of discounts above the harmonic
curve. Each given date is affected with probability tending to zero.
-/

section Rare

open scoped Topology

variable (A : ℕ → Set X) (r : ℕ → ℝ)

private def hit (n : ℕ) : Set (ℕ → X) :=
  ⋃ i ∈ Finset.range n, obs i ⁻¹' A n

open Classical in
/-- Raise the discount to at least 1/n when any observation to date
lies in the current exceptional set. -/
def raised (n : ℕ) (ω : ℕ → X) : ℝ :=
  if ω ∈ hit A n then max (r n) (n : ℝ)⁻¹ else r n

omit [MeasurableSpace X] in
theorem raised_symmetric : Symmetric (fun x => raised A r x.1 x.2) := by
  intro n e he ω ω' h
  have hs : FixesTail e.symm n := fun i hi => e.injective (by rw [e.apply_symm_apply, he i hi])
  have heq : ω ∈ hit A n ↔ ω' ∈ hit A n := by
    simp only [hit, mem_iUnion, mem_preimage, obs]
    constructor
    · rintro ⟨i, hi, hm⟩
      exact ⟨e i, he.mem hi, (h i (Finset.mem_range.mp hi)) ▸ hm⟩
    · rintro ⟨i, hi, hm⟩
      refine ⟨e.symm i, hs.mem hi, ?_⟩
      rwa [h _ (Finset.mem_range.mp (hs.mem hi)), e.apply_symm_apply]
  by_cases ht : ω ∈ hit A n
  · simp [raised, ht, heq.mp ht]
  · simp [raised, ht, mt heq.mpr ht]

theorem raised_measurable (hm : ∀ n, MeasurableSet (A n)) (n : ℕ) :
    Measurable (raised A r n) := by
  classical
  refine Measurable.ite (show MeasurableSet (hit A n) from ?_) measurable_const measurable_const
  exact MeasurableSet.biUnion (to_countable _) fun i _ =>
    (hm n).preimage (measurable_pi_apply i)

omit [MeasurableSpace X] in
theorem raised_bounds (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) (n : ℕ) (ω : ℕ → X) :
    raised A r n ω ∈ Icc (0 : ℝ) 1 := by
  unfold raised
  split
  · refine ⟨(hr n).1.trans (le_max_left _ _), max_le (hr n).2 ?_⟩
    cases n with
    | zero => simp
    | succ n => exact inv_le_one_of_one_le₀ (by simp)
  · exact hr n

omit [MeasurableSpace X] in
theorem raised_tendsto (hr : Summable r) (ω : ℕ → X) :
    Tendsto (fun n => raised A r n ω) atTop (𝓝 0) := by
  have hu := hr.tendsto_atTop_zero.max (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [max_self] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hr.tendsto_atTop_zero hu
    (fun n => by simp [raised]; split <;> simp)
    (fun n => by unfold raised; split <;> first | exact le_rfl | exact le_max_left _ _)

theorem raised_rate (hm : ∀ n, MeasurableSet (A n))
    (hp : Tendsto (fun n => n * q.real (A n)) atTop (𝓝 0)) :
    HasRateInProbability (law q) (raised A r) r := by
  intro ε hε
  refine ⟨1, one_pos, 1, one_pos, ?_⟩
  filter_upwards [hp.eventually_le_const hε] with n hn
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
  refine (measureReal_mono (μ := law q) (s₂ := hit A n) ?_).trans ?_
  · intro ω hw
    by_contra h
    exact hw (by simp [raised, h])
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have he (i : ℕ) := ((iid q).measurePreserving i).measureReal_preimage (hm n).nullMeasurableSet
  simpa only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hn

/-- A rare observation at index i keeps the discount up through 2(i+1).
Infinitely many such blocks prevent the series from being Cauchy. -/
theorem raised_diverges (hm : ∀ n, MeasurableSet (A n))
    (ha : ∀ n m, 2 ≤ n → n ≤ m → A m ⊆ A n)
    (hs : ¬ Summable fun n => q.real (A n)) :
    ∀ᵐ ω ∂law q, ¬ Summable fun n => raised A r n ω := by
  let s (i : ℕ) := obs i ⁻¹' A (2 * (i + 1))
  have hm' (i) : MeasurableSet (s i) :=
    (hm _).preimage ((iid q).measurePreserving i).measurable
  have hi : iIndepSet s (law q) :=
    (iIndepSet_iff_meas_biInter hm').mpr fun t =>
      (iid q).indep.measure_inter_preimage_eq_mul t (sets := fun i => A (2 * (i + 1)))
        (fun i _ => hm _)
  have ht : (∑' i, law q (s i)) = ∞ := by
    by_contra h
    have hg : Summable fun i : ℕ => q.real (A (2 * i)) := by
      rw [← summable_nat_add_iff 1]
      refine (ENNReal.summable_toReal h).congr (fun i => ?_)
      exact ((iid q).measurePreserving i).measureReal_preimage (hm _).nullMeasurableSet
    refine hs (hg.even_add_odd (hg.of_norm_bounded_eventually ?_))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 1] with i hi'
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (ha _ _ (by omega) (by omega))
  have hh : ∀ᵐ ω ∂law q, ω ∈ limsup s atTop := by
    rw [ae_iff]
    change law q (limsup s atTop)ᶜ = 0
    rw [prob_compl_eq_one_sub (MeasurableSet.measurableSet_limsup hm'),
      measure_limsup_eq_one hm' hi ht, tsub_self]
  filter_upwards [hh] with ω hw hsum
  obtain ⟨u, hu⟩ := summable_iff_vanishing_norm.mp hsum (1 / 2) (by norm_num)
  obtain ⟨i, hi', hiu⟩ := ((mem_limsup_iff_frequently_mem.mp hw).and_eventually
    (eventually_gt_atTop (u.sup id))).exists
  let k := i + 1
  let v := Finset.Ico k (2 * k)
  have hk : 0 < k := Nat.succ_pos _
  have hd : Disjoint v u := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    have hl : j < i := (Finset.le_sup (f := id) hj').trans_lt hiu
    exact (Finset.mem_Ico.mp hj).1.not_gt (hl.trans (Nat.lt_succ_self _))
  refine (hu v hd).not_ge (le_trans ?_ (le_abs_self _))
  calc
    (1 : ℝ) / 2 = ∑ _j ∈ v, (2 * (k : ℝ))⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*k-k = k by omega]
      field_simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hl, hu'⟩ := Finset.mem_Ico.mp hj
      have hj' : ω ∈ hit A j := mem_iUnion₂.mpr
        ⟨i, Finset.mem_range.mpr hl, ha j (2 * k) (by dsimp [k] at *; omega) hu'.le hi'⟩
      simp only [raised, hj', ↓reduceIte]
      have hjp : 0 < (j : ℝ) := by exact_mod_cast hk.trans_le hl
      exact le_max_of_le_right (inv_anti₀ hjp (by exact_mod_cast hu'.le))

/-- A sharp failure of the converse to `HasRateInProbability.ae_diverges`.
Even a prescribed summable rate, bounded measurable prices, pathwise
convergence and symmetric adaptation to iid data together cannot
rule out an efficient one-share exploit. -/
theorem failure_of_upper_rate (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) (hs : Summable r) :
    let μ := law (volume.restrict (Ioc (0 : ℝ) 1))
    ∃ Y : ℕ → (ℕ → ℝ) → ℝ, Symmetric (fun x => Y x.1 x.2) ∧ (∀ n, Measurable (Y n)) ∧
      (∀ n ω, Y n ω ∈ Icc (0 : ℝ) 1) ∧ (∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 0)) ∧
      HasRateInProbability μ Y r ∧
      ∀ᵐ ω ∂μ, Disclosure.Settled (fun n => Y n ω) (fun _ => 1) := by
  intro μ
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν, volume_Ioc]⟩
  let p := Disclosure.profile (-1) (-1)
  let B (n : ℕ) := Ioc (0 : ℝ) (p n)
  have hm (n) : MeasurableSet (B n) := measurableSet_Ioc
  have hp (n) : p n = (n : ℝ)⁻¹ * (log n)⁻¹ := by
    simp only [p, Disclosure.profile, rpow_neg_one]
  have hb : (fun n => ν.real (B n)) =ᶠ[atTop] p := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hl
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    change 1 ≤ log n at hl
    have hn₀ : 0 ≤ p n := by rw [hp]; have := log_natCast_nonneg n; positivity
    have h₁ : p n ≤ 1 := by
      rw [hp]
      exact (mul_le_of_le_one_left (inv_nonneg.mpr (log_natCast_nonneg n))
        (inv_le_one_of_one_le₀ hn')).trans (inv_le_one_of_one_le₀ hl)
    have hsub : B n ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc le_rfl h₁
    rw [measureReal_restrict_apply (hm n), inter_eq_left.mpr hsub, measureReal_def,
      volume_Ioc, sub_zero, ENNReal.toReal_ofReal hn₀]
  have ht : Tendsto (fun n => n * ν.real (B n)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [hb, eventually_gt_atTop 0] with n hn hn'
    simp only [Function.comp_apply, hn, hp, ← mul_assoc, mul_inv_cancel₀
      (by positivity : (n : ℝ) ≠ 0), one_mul]
  have hd : ¬ Summable fun n => ν.real (B n) := by
    intro h
    have hh := (Disclosure.profile_iff _ _).mp (h.congr_atTop hb)
    norm_num at hh
  have ha (n m : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m) : B m ⊆ B n := by
    refine Ioc_subset_Ioc le_rfl ?_
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hn₀ := one_pos.trans hn'
    rw [hp, hp]
    exact mul_le_mul (inv_anti₀ hn₀ hnm')
      (inv_anti₀ (log_pos hn') (log_le_log hn₀ hnm'))
      (inv_nonneg.mpr (log_natCast_nonneg m)) (by positivity)
  refine ⟨raised B r, raised_symmetric B r, raised_measurable B r hm, raised_bounds B r hr,
    raised_tendsto B r hs, raised_rate B r hm ht, ?_⟩
  exact (raised_diverges B r hm ha hd).mono fun ω hω =>
    Disclosure.buy_settled (fun n => (raised_bounds B r hr n ω).1) hω

end Rare

end Stream

open Rati.SLT.Phase.Stream Disclosure

/-- With symmetric statistics of iid observations, *one* profitable
visible pair suffices for almost sure divergence. Neither other pairs'
profitability nor a deterministic rate for the mixture is needed. -/
theorem Paired.iid_buy {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {F : ℕ × (ℕ → X) → I → ℝ} {G : ℕ × (ℕ → X) → J → ℝ}
    {U : I → Prop} {V : J → Prop} {R : I → J → Prop} {s : I → Profile} {t : J → Profile}
    (h : Paired (law q) F G U V R s t) (hf : Stream.Symmetric F) (hg : Stream.Symmetric G)
    {i : I} {j : J} (hi : U i) (hj : V j) (hr : R i j) (hp : (s i).Pays (t j)) :
    ∀ᵐ ω ∂law q, Settled (fun n => evidenceRatio (F (n, ω)) (G (n, ω))) (fun _ => 1) := by
  have hy : Stream.Symmetric (fun x => evidenceRatio (F x) (G x)) := by
    intro n e he ω ω' he'
    dsimp only
    rw [hf n e he ω ω' he', hg n e he ω ω' he']
  filter_upwards [hy.summable_null (h.summable_lt_one hi hj hr hp)] with ω hw
  exact Disclosure.buy_settled (fun _ => (exp_pos _).le) hw

/-- Same finite mixture weights in numerator and denominator. The
pathwise series test is invariant under arbitrary fixed log weights. -/
theorem summable_shift_iff {I : Type*} [Fintype I] [Nonempty I]
    (F G : ℕ → I → ℝ) (w : I → ℝ) :
    Summable (fun n => evidenceRatio (F n + w) (G n + w)) ↔
      Summable (fun n => evidenceRatio (F n) (G n)) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ
    (fun ij : I × I => |w ij.1 - w ij.2|) Finset.univ_nonempty
  let b := |w p.1 - w p.2|
  have h := evidenceRatio_shift w (b := b) fun i j => hp (i, j) (Finset.mem_univ _)
  exact ⟨fun hs => (hs.mul_left (exp b)).of_nonneg_of_le (fun _ => (exp_pos _).le)
      (fun n => (h (F n) (G n)).2),
    fun hs => (hs.mul_left (exp b)).of_nonneg_of_le (fun _ => (exp_pos _).le)
      (fun n => (h (F n) (G n)).1)⟩

end Rati.SLT.Phase

namespace Rati.SLT.Disclosure

open Rati.LogicalInduction

/-- Current quotes. All outstanding claims are quoted using the current
discount, so no entries of the market require future observations. Only
the claim settling next is traded by the desks tested below. -/
def quotes (d : Pay) : Market ℕ ℝ := fun n i => if i < n then 1 else 1 - d n

/-- All entries of the quote vector are determined by the observed
prefix, even ones that are never traded. -/
theorem quotes_prefix {X : Type*} {Y : ℕ × (ℕ → X) → ℝ}
    (hy : Phase.Stream.Symmetric Y) {n : ℕ} {ω ω' : ℕ → X}
    (he : ∀ i < n, ω i = ω' i) :
    quotes (fun k => Y (k, ω)) n = quotes (fun k => Y (k, ω')) n := by
  funext i
  simp only [quotes, hy.prefix he]

/-- For next-disclosure orders all profits agree with the historical
convention for filling the unused entries in `prices`. -/
theorem quotes_profit (d q : Pay) (w : Forecast.Path) (N : ℕ) :
    worldProfit (quotes d) reward (orders q) w N =
      worldProfit (prices d) reward (orders q) w N := by
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [dayProfit, orders, quotes, prices]

theorem exploits_quotes (d q : Pay) :
    ExploitsStream worlds reward (quotes d) (orders q) ↔ Exploit d q := by
  simp only [Exploit, ExploitsStream, BoundedBelowStream, UnboundedAboveStream, quotes_profit]

/-- Efficient single-claim orders with a uniform short limit. -/
def desks : Set (Trader ℕ ℝ) :=
  {T | ∃ q, Efficient q ∧ (∃ A : ℝ, ∀ n, -A ≤ q n) ∧ T = orders q}

/-- A pathwise characterization of the actual logical-inductor criterion
for these desks. The winning trader never consults the prices. -/
theorem criterion_iff {d : Pay} (hd : ∀ n, 0 ≤ d n) :
    IsLogicalInductorStream worlds reward desks (quotes d) ↔ Summable d := by
  constructor
  · intro h
    by_contra hs
    exact h _ ⟨_, efficient_buy, ⟨0, fun _ => by norm_num⟩, rfl⟩
      ((exploits_quotes _ _).mpr (buy_settled hd hs).exploit)
  · rintro hs _ ⟨q, _, ha, rfl⟩ he
    exact (limited_iff hd).mp ⟨q, ha, (exploits_quotes _ _).mp he⟩ hs

theorem Boundary.criterion {d : Pay} (hd : ∀ n, 0 ≤ d n) {Q : Prop}
    (h : Boundary d Q) : IsLogicalInductorStream worlds reward desks (quotes d) ↔ ¬Q := by
  rw [criterion_iff hd, ← (boundary_iff hd).mp h, not_not]

end Rati.SLT.Disclosure
