/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.AnnealedFace
import RatiSLT.Analytic.PanelExperiment
import RatiSLT.Phase.Hierarchy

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
    (hi : ∃ i, 0 < u i) (hj : ∃ i, u i < 1) (δ : I → ℝ) :
    ChannelOrder A a δ (binaryChannel u hu) (bit r (Ioo_subset_Icc_self hr)) k := by
  refine ⟨?_, ?_, ⟨true, Or.inl hc.visible⟩⟩
  · intro y
    cases y
    · obtain ⟨j, hj⟩ := hj
      change 1 - r = 0 ↔ ∀ i, 1 - u i = 0
      exact iff_of_false (sub_pos.mpr hr.2).ne'
        (fun he => (sub_pos.mpr hj).ne' (he j))
    obtain ⟨i, hi⟩ := hi
    change r = 0 ↔ ∀ i, u i = 0
    exact iff_of_false hr.1.ne' (fun he => hi.ne' (he i))
  intro y j hj
  cases y
  · rw [binary_complement]
    exact (hc.lower j hj).neg
  exact hc.lower j hj

section Dimension

variable {J : Type*} [Fintype J] {d : J → ℕ} {c : J → I → ℝ}

/-- Test the contrast against a particular field, linearly in
its coefficients. -/
def functional (A : ∀ i, (D i).Atlas) (k : ℕ) (z : ChartSpace A) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun w := moment A w k z
  map_add' w v := by simp only [moment, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t w := by simp only [moment, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

omit [Fintype J] in
/-- Distinct orders on the same experiment are linearly independent.
At the earliest order in a putative relation, each later contrast
vanishes on a common conull observation set. -/
theorem First.independent [Finite J] (hd : Injective d) (hc : ∀ j, First A (c j) (d j)) :
    LinearIndependent ℝ c := by
  classical
  let _ := Fintype.ofFinite J
  refine Fintype.linearIndependent_iff.mpr fun w hw j => ?_
  by_contra hj
  let S := Finset.univ.filter fun j => w j ≠ 0
  have hs : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S d hs
  have hwi := (Finset.mem_filter.mp hi).2
  have he (l : J) : ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ r, x r ∈ V) →
      ∀ u : Fin n → ℝ, l ≠ i → w l *
        moment A (c l) (d i) (∑ r, u r • innovations A (x r)) = 0 := by
    by_cases hl : l = i
    · exact ⟨univ, univ_mem, fun _ _ _ _ hn => (hn hl).elim⟩
    by_cases hz : w l = 0
    · exact ⟨univ, univ_mem, fun _ _ _ _ _ => mul_eq_zero_of_left hz _⟩
    have ht := hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    obtain ⟨V, hV, hv⟩ := (hc l).lower (d i) (ht.lt_of_ne (hd.ne (Ne.symm hl)))
    exact ⟨V, hV, fun n x hx u _ => mul_eq_zero_of_right _ (hv n x hx u)⟩
  choose V hV hv using he
  refine (hc i).visible ⟨⋂ l, V l, (ae_all_iff.mpr hV).mono fun _ hp => mem_iInter.mpr hp,
    fun n x hx u => ?_⟩
  let z := ∑ r, u r • innovations A (x r)
  have ht := congrArg (functional A (d i) z) hw
  rw [map_sum, map_zero, Finset.sum_eq_single i] at ht
  · rw [map_smul, smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left hwi
  · intro l _ hl
    rw [map_smul, smul_eq_mul]
    exact hv l n x (fun r => mem_iInter.mp (hx r) l) u hl
  simp

/-- A single experiment with m components has at most m−1 different
positive orders across *all* linear readers. The zeroth direction is
reserved for normalization. -/
theorem First.card [Nonempty I] (hd : Injective d) (hp : ∀ j, 0 < d j)
    (hc : ∀ j, First A (c j) (d j)) : Fintype.card J + 1 ≤ Fintype.card I := by
  let d' : Option J → ℕ := fun j => j.elim 0 d
  let c' : Option J → I → ℝ := fun j => j.elim (fun _ => 1) c
  have hi : Injective d' := by
    rintro (_|i) (_|j) he
    · rfl
    · exact ((hp j).ne he).elim
    · exact ((hp i).ne' he).elim
    exact congrArg some (hd he)
  have he : ∀ j, First A (c' j) (d' j) := by
    rintro (_|j)
    · refine ⟨fun l hl => (Nat.not_lt_zero _ hl).elim, ?_⟩
      rintro ⟨V, _, hv⟩
      have ht := hv 0 Fin.elim0 (fun r => r.elim0) 0
      change moment A (fun _ => 1) 0 _ = 0 at ht
      rw [moment_zero] at ht
      exact (Finset.sum_pos (fun _ _ => one_pos) Finset.univ_nonempty).ne ht.symm
    exact hc j
  simpa only [Fintype.card_option, Module.finrank_pi] using
    (First.independent hi he).fintype_card_le_finrank

end Dimension

/-! ## Channels at prescribed orders with the prior held fixed -/

theorem vanishes_smul_iff {c : I → ℝ} {t : ℝ} (ht : t ≠ 0) :
    Vanishes A (t • c) k ↔ Vanishes A c k := by
  have he (z) : moment A (t • c) k z = t * moment A c k z :=
    map_smul (functional A k z) t c
  simp only [Vanishes, he, mul_eq_zero, or_iff_right ht]

theorem First.smul {c : I → ℝ} {t : ℝ} (hc : First A c k) (ht : t ≠ 0) :
    First A (t • c) k :=
  ⟨fun _ hj => (vanishes_smul_iff ht).mpr (hc.lower _ hj),
    fun he => hc.visible ((vanishes_smul_iff ht).mp he)⟩

/-- Any signed contrast becomes the response of a fully noisy
binary reader at any fixed positive weights. The scaling is common
across the basins, so every earlier cancellation is preserved. -/
theorem First.reader {c : I → ℝ} (hc : First A c k)
    (ha : ∀ i, 0 < a i) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ u : I → ℝ, (∀ i, u i ∈ Ioo (0 : ℝ) 1) ∧ First A (contrast a u r) k := by
  let f (t : ℝ) (i : I) := r + t * c i / a i
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, f t i ∈ Ioo (0 : ℝ) 1 := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun t => f t i) (𝓝[>] 0) (𝓝 r) := by
      have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [f, zero_mul, zero_div, add_zero] using
        ((h₀.mul_const (c i)).div_const (a i)).const_add r
    exact ht.eventually (Ioo_mem_nhds hr.1 hr.2)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hu⟩ := (hp.and he).exists
  refine ⟨f t, hu, ?_⟩
  have hs : contrast a (f t) r = t • c := by
    ext i
    dsimp only [contrast, f]
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (ha i).ne']
    rfl
  rw [hs]
  exact hc.smul (show 0 < t from ht).ne'

theorem First.full_channel [Nonempty I] {c : I → ℝ} (hc : First A c k)
    (ha : ∀ i, 0 < a i) (hr : r ∈ Ioo (0 : ℝ) 1) (δ : I → ℝ) :
    ∃ K : Channel I Bool ℝ, (∀ i y, 0 < K i y) ∧
      ChannelOrder A a δ K (bit r (Ioo_subset_Icc_self hr)) k := by
  obtain ⟨u, hu, he⟩ := hc.reader ha hr
  let i := Classical.arbitrary I
  refine ⟨_, ?_, he.binary (fun j => Ioo_subset_Icc_self (hu j)) hr
    ⟨i, (hu i).1⟩ ⟨i, (hu i).2⟩ δ⟩
  intro j y
  cases y
  · exact sub_pos.mpr (hu j).2
  exact (hu j).1

/-! ## Exposure scales for an entire menu of readers -/

variable [Nonempty I]

theorem ChannelOrder.exposure (o : ChannelOrder A a δ K p k)
    (h : Balance D Xs P b H d k a δ) (hiid : IsIIDSample q Xs P) (hk : 0 < k)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)
    (hb : MomentWindow (inProbability P) b k) :
    Exposure (ChannelOrder.source hiid hm hd D K) p (fun x => b x ^ k) :=
  ⟨o.separation_iff h hiid hk hm hd hb, o.invisible_iff h hiid hk hm hd hb⟩

namespace ChannelOrder

variable {Θ : Type*} [DecidableEq Θ]

/-- Several state-dependent channels on the very same posterior.
The null returns the prescribed fixed distribution. -/
def readers (D : I → Basin q) (hiid : IsIIDSample q Xs P)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)
    (e : Θ) (p : ProbDist Y ℝ) (K : Θ → Channel I Y ℝ) (θ : Θ) :=
  if θ = e then fixed P (fun _ => p) else source hiid hm hd D (K θ)

/-- A common deterministic leading log rate suffices. The order-k
precision, finite-sample balance, and signed drift are checked
separately for each alternative. -/
theorem hierarchy {t : ℕ → ℝ} (ht : LogScale P b t 1)
    (hiid : IsIIDSample q Xs P) (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)
    (e : Θ) (p : ProbDist Y ℝ) (K : Θ → Channel I Y ℝ) (j : Θ → ℕ)
    (hj : Injective j) (hl : ∀ θ, θ ≠ e → j θ < j e)
    (hp : ∀ θ, θ ≠ e → 0 < j θ)
    (hb : ∀ θ, θ ≠ e → MomentWindow (inProbability P) b (j θ))
    (h : ∀ θ, θ ≠ e → Balance D Xs P b H d (j θ) a δ)
    (o : ∀ θ, θ ≠ e → ChannelOrder A a δ (K θ) p (j θ)) :
    Panel.Ordered (readers D hiid hm hd e p K) e p (fun θ x => b x ^ j θ) t j where
  baseline := by simp [readers]
  response θ hθ := by
    rw [readers, ite_eq_right hθ]
    exact (o θ hθ).exposure (h θ hθ) hiid (hp θ hθ) hm hd (hb θ hθ)
  scale θ _ := by simpa only [mul_one] using ht.pow (j θ)
  distinct := hj
  last := hl

/-- A slow deterministic choice usable at every order. -/
def axis (n : ℕ) := 2 * log (log (log n))

omit [Nonempty I] [Fintype I] [Fintype Y] [DecidableEq Θ] in
theorem slow_scale (P : Measure Ω) [IsProbabilityMeasure P] :
    LogScale P MomentWindow.slow axis 1 := by
  have ht : Tendsto axis atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop))).const_mul_atTop (by norm_num)
  refine ⟨ht, (MomentWindow.all horizon 1).pos, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [horizon.eventually (ht.eventually_gt_atTop 0)] with x hx
  rw [MomentWindow.slow, log_pow, log_inv, Nat.cast_ofNat]
  rw [eq_div_iff hx.ne', axis]
  ring

end ChannelOrder
end Rati.SLT.Phase.Basin.Coexistence
