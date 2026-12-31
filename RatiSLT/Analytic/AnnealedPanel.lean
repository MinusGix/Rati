/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.AnnealedFace
import RatiSLT.Analytic.PanelExperiment

/-!
# Observing a transition at arbitrary radial order

One hidden training sample determines the posterior. Each of N
reports applies a fixed finite channel to a fresh posterior draw.
A first surviving channel contrast at order k costs β^(-k) reports,
even when the direction is random and coupled to the temperature.
The same result holds for a nonzero drift at an otherwise cancelled
order. We identify the critical experiment, including its limiting
error, as well as the exact criteria for detection and invisibility.

The support condition is essential for this scale. Symbols absent
at baseline but present under selection can give a Poisson experiment
at a smaller panel size, as in the marked panel theory.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Coexistence

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Panel Panel.Local SingularLearningTheory

variable {I X Ω Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Ω] [Fintype Y]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  {b H : ℕ × Ω → ℝ} {d : ℕ × Ω → I → ℝ}
  {a δ : I → ℝ} {k : ℕ} {K : Channel I Y ℝ} {p : ProbDist Y ℝ}

def column (K : Channel I Y ℝ) (y : Y) (i : I) := K i y

/-- A finite list of cancellation tests, plus one surviving
contribution. The latter may be random or a pure drift. -/
structure ChannelOrder (A : ∀ i, (D i).Atlas) (a δ : I → ℝ) (K : Channel I Y ℝ)
    (p : ProbDist Y ℝ) (k : ℕ) : Prop where
  support : ∀ y, p y = 0 ↔ ∀ i, K i y = 0
  lower : ∀ y j, j < k → Vanishes A (contrast a (column K y) (p y)) j
  visible : ∃ y, ¬ Vanishes A (contrast a (column K y) (p y)) k ∨ drift δ (column K y) (p y) ≠ 0

namespace ChannelOrder

def signal (A : ∀ i, (D i).Atlas) (a δ : I → ℝ) (K : Channel I Y ℝ)
    (p : ProbDist Y ℝ) (k : ℕ) (z : ChartSpace A) (y : Y) :=
  Balance.limit A a δ (column K y) (p y) k z

theorem continuous_signal (A : ∀ i, (D i).Atlas) (a δ : I → ℝ) (K : Channel I Y ℝ)
    (p : ProbDist Y ℝ) (k : ℕ) : Continuous (signal A a δ K p k) :=
  continuous_pi fun _ => Balance.continuous_limit _ _ _ _ _ _

variable (o : ChannelOrder A a δ K p k) (h : Balance D Xs P b H d k a δ)
  (hiid : IsIIDSample q Xs P) (hk : 0 < k) (g : ChartLaw A Xs P μ)

include o h hiid hk g in
theorem detected : ∀ᵐ z ∂μ, 0 < information p (signal A a δ K p k z) := by
  obtain ⟨y, hy⟩ := o.visible
  let u := column K y
  have hp : 0 < p y := by
    refine (p.nonneg y).lt_of_ne fun he => ?_
    have hu : ∀ i, column K y i = 0 := (o.support y).mp he.symm
    rcases hy with hy|hy
    · exact hy ⟨univ, univ_mem, fun _ _ _ _ => by simp [moment, contrast, hu, ← he]⟩
    exact hy (by simp [drift, contrast, hu, ← he])
  have hn : ∀ᵐ z ∂μ, Balance.limit A a δ u (p y) k z ≠ 0 := by
    by_cases hv : Vanishes A (contrast a u (p y)) k
    · have hv' := (h.limit_iff hiid hk g).mpr hv
      filter_upwards [hv'] with z hz
      rw [hz, Balance.at_zero _ _ _ _ _ hk]
      exact div_ne_zero (hy.resolve_left (not_not.mpr hv)) h.mass.ne'
    have hd := (h.density hiid hk g).mpr hv (measure_singleton (0 : ℝ))
    rw [Measure.map_apply (Balance.continuous_limit _ _ _ _ _ _).measurable
      (measurableSet_singleton _)] at hd
    simpa [ae_iff, Set.preimage] using hd
  exact hn.mono fun _ hz => information_pos hp hz

variable [Nonempty I] (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
  (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)

/-- Each report draws again from the same posterior. -/
def source (D : I → Basin q) (K : Channel I Y ℝ) (n : ℕ) : Source P Y where
  row ω := (posterior (energies D (b (n, ω)) Xs (n, ω) + d (n, ω))).bind K
  measurable y := by
    simp only [ProbDist.bind_apply]
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      ((Window.measurable hiid hm hd n).eval i).mul_const _

include o in
omit [IsProbabilityMeasure P] in
theorem same (n : ℕ) (ω : Ω) :
    Same p ((source hiid hm hd D K n).row ω) :=
  fun y => (o.support y).trans
    (Balanced.zero_iff (a := energies D (b (n, ω)) Xs (n, ω) + d (n, ω)) K y).symm

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem change_eq (D : I → Basin q) (K : Channel I Y ℝ) (p : ProbDist Y ℝ) (k : ℕ)
    (x : ℕ × Ω) (y : Y) :
    change (source hiid hm hd D K) p (scale b k) x y =
      scaled D Xs b d k (column K y) (p y) x := by
  rw [change, scaled, read, source, ProbDist.bind_apply]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable (hb : MomentWindow (inProbability P) b k)

include o h hiid hk g hm hd hb in
/-- Joint convergence with the training field. Components that vanish
at this order are included in the same vector. -/
theorem coupling :
    Panel.Response (source hiid hm hd D K) p (scale b k) μ (signal A a δ K p k) ∧
    Tendsto (fun x => change (source hiid hm hd D K) p (scale b k) x -
      signal A a δ K p k (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  let U := change (source hiid hm hd D K) p (scale b k)
  let F (x : ℕ × Ω) := signal A a δ K p k (fields A Xs x.1 x.2)
  have hu : Tendsto (fun x => U x - F x) (inProbability P) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun y => ?_
    refine (h.track hiid hb hk g (o.lower y)).congr fun x => ?_
    simp only [U, F, Pi.sub_apply, change_eq, signal]
  refine ⟨⟨scale_pos hb k, scale_small hb hk, fun n => (hm n).sqrt.pow_const _,
    fun y hy => .of_forall fun x => (o.same hiid hm hd _ _ y).mp hy, ?_⟩, hu⟩
  have ht := g.limit.continuous_comp (continuous_signal A a δ K p k)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    ((tendsto_inProbability_iff (f := fun x => U x - F x)).mp hu) ?_
  intro n
  exact AEMeasurable.of_eval fun y =>
    (((source hiid hm hd D K n).measurable y).sub_const (p y)).div
      ((hm n).sqrt.pow_const _)

omit [Nonempty I] [Fintype I] [Fintype Y] in
theorem budget (hb : MomentWindow (inProbability P) b k) (N : ℕ → ℕ) :
    (fun x => (N x.1 : ℝ) * scale b k x ^ 2) =ᶠ[inProbability P]
      (fun x => (N x.1 : ℝ) * b x ^ k) := by
  filter_upwards [hb.pos] with x hx
  rw [scale, ← pow_mul, mul_comm k, pow_mul, sq_sqrt hx.le]

include o h hiid hk hm hd hb

theorem separation_iff (N : ℕ → ℕ) :
    Separates (source hiid hm hd D K) (fixed P (fun _ => p)) N ↔
      Tendsto (fun x => (N x.1 : ℝ) * b x ^ k) (inProbability P) atTop := by
  obtain ⟨μ, hμ, g⟩ := chart_law A hiid
  rw [(o.coupling h hiid hk g hm hd hb).1.separates_iff (o.detected h hiid hk g)]
  exact tendsto_congr' (budget hb N)

theorem invisible_iff (N : ℕ → ℕ) :
    Tendsto (fun n => tvDist (observations (source hiid hm hd D K) N n)
      (observations (fixed P (fun _ => p)) N n)) atTop (𝓝 0) ↔
    Tendsto (fun x => (N x.1 : ℝ) * b x ^ k) (inProbability P) (𝓝 0) := by
  obtain ⟨μ, hμ, g⟩ := chart_law A hiid
  rw [(o.coupling h hiid hk g hm hd hb).1.invisible_iff (o.detected h hiid hk g)]
  exact tendsto_congr' (budget hb N)

include g

/-- The full local experiment for a budget that can depend on the
same field as the posterior. -/
theorem adaptive {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {f : ChartSpace A → ℝ} (hf : Continuous f)
    (he : Tendsto (fun x => (N x.1 : ℝ) * b x ^ k - f (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0)) :
    LocalLaw (source hiid hm hd D K) p N μ (fun z => √(f z) • signal A a δ K p k z) := by
  obtain ⟨hr, hu⟩ := o.coupling h hiid hk g hm hd hb
  refine of_field hN (.of_forall fun n => .of_forall (o.same hiid hm hd n)) g.limit hr
    (continuous_signal _ _ _ _ _ _) hf hu ?_
  exact he.congr' ((budget hb N).mono fun _ hx => congrArg (· - _) hx.symm)

theorem critical {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {w : ℝ}
    (he : Tendsto (fun x => (N x.1 : ℝ) * b x ^ k) (inProbability P) (𝓝 w)) :
    LocalLaw (source hiid hm hd D K) p N μ (fun z => √w • signal A a δ K p k z) := by
  exact of_response (o.coupling h hiid hk g hm hd hb).1 hN
    (.of_forall fun n => .of_forall (o.same hiid hm hd n)) (he.congr' (budget hb N).symm)

variable {α : Type*} [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R]
  {Z : α → Y → ℝ} [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Strictly partial detection at a finite positive budget, with
the exact limiting sum of testing errors. -/
theorem critical_error {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {w : ℝ}
    (he : Tendsto (fun x => (N x.1 : ℝ) * b x ^ k) (inProbability P) (𝓝 w))
    (hw : 0 < w) (hg : Null p R Z) :
    let V := fun z => √w • signal A a δ K p k z
    let e := ∫ x, min (mixture p μ V (Z x)) 1 ∂R
    Tendsto (fun n => 1 - tvDist (observations (source hiid hm hd D K) N n)
      (observations (fixed P (fun _ => p)) N n)) atTop (𝓝 e) ∧ e ∈ Ioo (0 : ℝ) 1 := by
  have hl := o.critical h hiid hk g hm hd hb hN he
  refine ⟨overlap hg hl, hl.interior hg fun hh => ?_⟩
  obtain ⟨z, hz, hu⟩ := ((o.detected h hiid hk g).and hh).exists
  have hn : signal A a δ K p k z ≠ 0 := by
    intro hv
    simp [hv, information] at hz
  exact (smul_ne_zero (sqrt_pos.mpr hw).ne' hn) hu

end ChannelOrder

/-! ## Realizing any bounded readout as a two-symbol experiment -/

def bit (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ProbDist Bool ℝ where
  prob y := if y then r else 1 - r
  nonneg y := by
    cases y
    · exact sub_nonneg.mpr hr.2
    exact hr.1
  sum_eq_one := by simp

def binaryChannel (u : I → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) : Channel I Bool ℝ :=
  ⟨fun i => bit _ (hu i)⟩

variable {r : ℝ} {u : I → ℝ}

omit [Fintype I] in
theorem binary_complement (a : I → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    contrast a (column (binaryChannel u hu) false) (bit r hr false) = -contrast a u r := by
  ext i
  change (1 - u i - (1 - r)) * a i = -((u i - r) * a i)
  ring

theorem Vanishes.neg {c : I → ℝ} (hc : Vanishes A c k) : Vanishes A (-c) k := by
  obtain ⟨V, hV, he⟩ := hc
  refine ⟨V, hV, fun n x hx w => ?_⟩
  simpa only [moment, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] using
    he n x hx w

/-- The complement contributes the opposite contrast at every
order. Two symbols suffice to realize any one bounded readout. -/
theorem First.binary (hc : First A (contrast a u r) k)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hi : ∃ i, r < u i) (hj : ∃ i, u i < r) (δ : I → ℝ) :
    ChannelOrder A a δ (binaryChannel u hu) (bit r (Ioo_subset_Icc_self hr)) k := by
  refine ⟨?_, ?_, ⟨true, Or.inl hc.visible⟩⟩
  · intro y
    cases y
    · obtain ⟨j, hj⟩ := hj
      change 1 - r = 0 ↔ ∀ i, 1 - u i = 0
      exact iff_of_false (sub_pos.mpr hr.2).ne'
        (fun he => (sub_pos.mpr (hj.trans hr.2)).ne' (he j))
    obtain ⟨i, hi⟩ := hi
    change r = 0 ↔ ∀ i, u i = 0
    exact iff_of_false hr.1.ne' (fun he => (hr.1.trans hi).ne' (he i))
  intro y j hj
  cases y
  · rw [binary_complement]
    exact (hc.lower j hj).neg
  exact hc.lower j hj

end Rati.SLT.Phase.Basin.Coexistence
